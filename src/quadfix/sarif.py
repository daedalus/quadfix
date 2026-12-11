"""SARIF 2.1.0 export of an analysis report (code-scanning alerts)."""

from __future__ import annotations

from .growth import degree

SARIF_SCHEMA = "https://raw.githubusercontent.com/oasis-tcs/sarif-spec/main/sarif-2.1/schema/sarif-schema-2.1.0.json"
SARIF_VERSION = "2.1.0"
INFORMATION_URI = "https://github.com/daedalus/quadfix"
STDIN_URI = "stdin"
QUADRATIC_DEGREE = 2
SUPPRESSION_KIND = "inSource"  # a `# quadfix false positive:` comment

RULE_QUADRATIC = "quadfix.quadratic"
RULE_HIDDEN = "quadfix.hidden-cost"
RULES = [
    dict(
        id=RULE_QUADRATIC,
        name="QuadraticBound",
        shortDescription=dict(text="Function has a quadratic or worse static bound"),
        defaultConfiguration=dict(level="warning"),
    ),
    dict(
        id=RULE_HIDDEN,
        name="HiddenLinearWork",
        shortDescription=dict(text="Hidden linear work inside a loop"),
        defaultConfiguration=dict(level="note"),
    ),
]
RULE_INDEX = {rule["id"]: i for i, rule in enumerate(RULES)}


def _result(rule_id: str, uri: str, line: int, text: str) -> dict:
    return dict(
        ruleId=rule_id,
        ruleIndex=RULE_INDEX[rule_id],
        level=RULES[RULE_INDEX[rule_id]]["defaultConfiguration"]["level"],
        message=dict(text=text),
        locations=[
            dict(
                physicalLocation=dict(
                    artifactLocation=dict(uri=uri),
                    region=dict(startLine=max(line, 1)),
                )
            )
        ],
    )


def _suppressions(reason: str) -> list[dict]:
    suppression = dict(kind=SUPPRESSION_KIND)
    if reason:
        suppression["justification"] = reason
    return [suppression]


def _quadratic_text(fn: dict) -> str:
    # e.g. "`f` is O(n^2) (nested-loop bound O(n^2)). hint; hint"
    parts = [f"`{fn['name']}` is {fn['estimated_bound']}"]
    replacement = (fn.get("dynamic") or {}).get("replacement")
    if replacement:
        parts.append(f"verified replacement: {replacement['origin']}, {replacement['bound']}")
    text = "; ".join(parts) + "."
    return " ".join([text, *fn["hints"]])


def _report_results(report: dict) -> list[dict]:
    path = report["file"].replace("\\", "/")
    uri = STDIN_URI if path == "<stdin>" else path
    results = []
    for fn in report["functions"]:
        if degree(fn["estimated_bound"]) >= QUADRATIC_DEGREE:
            result = _result(RULE_QUADRATIC, uri, fn["line"], _quadratic_text(fn))
            if fn.get("suppression") is not None:
                result["suppressions"] = _suppressions(fn["suppression"])
            results.append(result)
        for hidden in fn["hidden_costs"]:
            text = f"`{hidden['code']}`: {hidden['why']}"
            results.append(_result(RULE_HIDDEN, uri, hidden["line"], text))
    return results


def to_sarif_many(reports: list[dict]) -> dict:
    """One SARIF log, one run, for several `analyze_program` reports: one result per
    quadratic function (at its definition) and one per hidden-cost line, per file."""
    # quadfix false positive: reports O(n^2) for the nested comprehension, but it flattens each
    # report's results once: linear in the results.
    from . import __version__  # deferred: the package defines it after its imports

    results = [result for report in reports for result in _report_results(report)]
    driver = dict(name="quadfix", version=__version__, informationUri=INFORMATION_URI, rules=RULES)
    return {
        "$schema": SARIF_SCHEMA,
        "version": SARIF_VERSION,
        "runs": [dict(tool=dict(driver=driver), results=results)],
    }


def to_sarif(report: dict) -> dict:
    """Map an `analyze_program` report to a SARIF log."""
    return to_sarif_many([report])
