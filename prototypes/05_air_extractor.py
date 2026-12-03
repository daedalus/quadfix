
import ast
import json
import hashlib

from dataclasses import dataclass, field, asdict
from typing import Any

# ============================================================
# AIR data structures
# ============================================================

@dataclass
class InputSpec:
    name: str
    kind: str = "unknown"
    constraints: list = field(default_factory=list)

@dataclass
class IterationDomain:
    variable: str
    kind: str
    expression: str
    depth: int

@dataclass
class StateVariable:
    name: str
    initial: str
    updates: list = field(default_factory=list)

@dataclass
class Dependency:
    source: str
    target: str
    relation: str

@dataclass
class Operation:
    kind: str
    expression: str
    loop_depth: int
    reads: list = field(default_factory=list)
    writes: list = field(default_factory=list)

@dataclass
class AIR:
    function: str
    inputs: list = field(default_factory=list)
    loops: list = field(default_factory=list)
    states: list = field(default_factory=list)
    dependencies: list = field(default_factory=list)
    operations: list = field(default_factory=list)
    output: str = "unknown"
    uncertainties: list = field(default_factory=list)

# ============================================================
# AST utilities
# ============================================================

def source_of(node):
    return ast.unparse(node)

def names_read(node):
    return sorted({
        x.id for x in ast.walk(node)
        if isinstance(x, ast.Name)
        and isinstance(x.ctx, ast.Load)
    })

def names_written(node):
    return sorted({
        x.id for x in ast.walk(node)
        if isinstance(x, ast.Name)
        and isinstance(x.ctx, (ast.Store, ast.Del))
    })

def subscript_reads(node):
    return [
        source_of(x)
        for x in ast.walk(node)
        if isinstance(x, ast.Subscript)
    ]

def call_names(node):
    result = []

    for x in ast.walk(node):
        if isinstance(x, ast.Call):
            result.append(source_of(x.func))

    return result

# ============================================================
# AIR extractor
# ============================================================

class AIRExtractor(ast.NodeVisitor):

    def __init__(self, function):
        self.fn = function
        self.air = AIR(function.name)

        self.loop_stack = []
        self.states = {}
        self.operations = []

    def extract(self):

        # Inputs
        for arg in self.fn.args.args:
            kind = "unknown"

            if arg.annotation:
                kind = source_of(arg.annotation)

            self.air.inputs.append(
                InputSpec(arg.arg, kind)
            )

        # Analyze body
        for statement in self.fn.body:
            self.visit(statement)

        self.air.states = list(self.states.values())
        self.air.operations = self.operations

        # Conservative output extraction
        returns = [
            x for x in ast.walk(self.fn)
            if isinstance(x, ast.Return)
        ]

        if returns:
            self.air.output = " ; ".join(
                source_of(x.value)
                if x.value else "None"
                for x in returns
            )

        if any(
            isinstance(x, (ast.Try, ast.With, ast.AsyncWith))
            for x in ast.walk(self.fn)
        ):
            self.air.uncertainties.append(
                "Exception or context-manager semantics"
            )

        if any(
            isinstance(x, ast.Attribute)
            for x in ast.walk(self.fn)
        ):
            self.air.uncertainties.append(
                "Attribute access or possible side effects"
            )

        if any(
            isinstance(x, ast.Call)
            and not isinstance(x.func, ast.Name)
            for x in ast.walk(self.fn)
        ):
            self.air.uncertainties.append(
                "Dynamic or method call semantics"
            )

        return self.air

    # --------------------------------------------------------
    # Loops
    # --------------------------------------------------------

    def visit_For(self, node):

        variable = source_of(node.target)

        domain = IterationDomain(
            variable=variable,
            kind="for",
            expression=source_of(node.iter),
            depth=len(self.loop_stack)
        )

        self.air.loops.append(domain)

        self.loop_stack.append(variable)

        self.operations.append(Operation(
            kind="iteration",
            expression=source_of(node),
            loop_depth=len(self.loop_stack)
        ))

        for statement in node.body:
            self.visit(statement)

        self.loop_stack.pop()

        for statement in node.orelse:
            self.visit(statement)

    def visit_While(self, node):

        self.air.loops.append(
            IterationDomain(
                variable="implicit",
                kind="while",
                expression=source_of(node.test),
                depth=len(self.loop_stack)
            )
        )

        self.loop_stack.append("while")

        self.operations.append(Operation(
            kind="iteration",
            expression=source_of(node.test),
            loop_depth=len(self.loop_stack),
            reads=names_read(node.test)
        ))

        for statement in node.body:
            self.visit(statement)

        self.loop_stack.pop()

        for statement in node.orelse:
            self.visit(statement)

    # --------------------------------------------------------
    # State assignments
    # --------------------------------------------------------

    def visit_Assign(self, node):

        target_names = names_written(node.targets)
        reads = names_read(node.value)

        for target in target_names:

            if target not in self.states:
                self.states[target] = StateVariable(
                    name=target,
                    initial=source_of(node.value)
                )
            else:
                self.states[target].updates.append(
                    source_of(node.value)
                )

            for source in reads:
                self.air.dependencies.append(
                    Dependency(
                        source=source,
                        target=target,
                        relation="assignment"
                    )
                )

        self.operations.append(Operation(
            kind="assignment",
            expression=source_of(node),
            loop_depth=len(self.loop_stack),
            reads=reads,
            writes=target_names
        ))

        self.generic_visit(node.value)

    def visit_AugAssign(self, node):

        target = source_of(node.target)
        value = source_of(node.value)

        if target not in self.states:
            self.states[target] = StateVariable(
                name=target,
                initial="unknown"
            )

        self.states[target].updates.append(
            f"{target} {type(node.op).__name__} {value}"
        )

        self.operations.append(Operation(
            kind="state_update",
            expression=source_of(node),
            loop_depth=len(self.loop_stack),
            reads=names_read(node),
            writes=[target]
        ))

        self.generic_visit(node.value)

    # --------------------------------------------------------
    # Comparisons and branches
    # --------------------------------------------------------

    def visit_Compare(self, node):

        self.operations.append(Operation(
            kind="comparison",
            expression=source_of(node),
            loop_depth=len(self.loop_stack),
            reads=names_read(node)
        ))

        self.generic_visit(node)

    def visit_If(self, node):

        self.operations.append(Operation(
            kind="branch",
            expression=source_of(node.test),
            loop_depth=len(self.loop_stack),
            reads=names_read(node.test)
        ))

        for statement in node.body:
            self.visit(statement)

        for statement in node.orelse:
            self.visit(statement)

    # --------------------------------------------------------
    # Function calls
    # --------------------------------------------------------

    def visit_Call(self, node):

        self.operations.append(Operation(
            kind="call",
            expression=source_of(node),
            loop_depth=len(self.loop_stack),
            reads=names_read(node)
        ))

        self.generic_visit(node)

# ============================================================
# Source to AIR
# ============================================================

def compile_air(source):

    tree = ast.parse(source)
    result = {}

    for node in tree.body:

        if isinstance(node, ast.FunctionDef):
            extractor = AIRExtractor(node)
            result[node.name] = extractor.extract()

    return result

# ============================================================
# AIR serialization
# ============================================================

def serialize_air(air):

    return json.dumps(
        asdict(air),
        indent=2,
        sort_keys=True
    )

def structural_fingerprint(air):

    """
    Preliminary structural fingerprint.

    This is NOT a semantic equivalence proof.
    """

    structure = {
        "input_count": len(air.inputs),
        "loop_kinds": sorted(
            x.kind for x in air.loops
        ),
        "operation_kinds": sorted(
            x.kind for x in air.operations
        ),
        "state_count": len(air.states),
        "dependency_count": len(air.dependencies),
        "output_present": air.output != "unknown"
    }

    encoded = json.dumps(
        structure,
        sort_keys=True
    ).encode()

    return hashlib.sha256(encoded).hexdigest()[:16]

# ============================================================
# Demonstration
# ============================================================

if __name__ == "__main__":

    source = """
def nearest_smaller(a):
    result = []

    for i in range(len(a)):
        j = i - 1

        while j >= 0 and a[j] >= a[i]:
            j -= 1

        result.append(j)

    return result
"""

    compiled = compile_air(source)

    for name, air in compiled.items():

        print("\\nFUNCTION:", name)

        print("\\nAIR:")
        print(serialize_air(air))

        print("\\nSTRUCTURAL FINGERPRINT:")
        print(structural_fingerprint(air))
