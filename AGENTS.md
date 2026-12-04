# AGENTS.md — quadfix

## Overview

quadfix is a static and dynamic analysis tool that finds quadratic code in Python programs, explains why it is quadratic, and proposes verified linear replacements. It uses tree-sitter for structural parsing, bounded-exhaustive testing with random inputs, and optional Z3-backed equivalence proofs.

## Commands

| Command | Description |
|---------|-------------|
| `pytest` | Run test suite |
| `ruff format` | Format code |
| `mdformat` | Format markdown |
| `prospector --with-tool ruff --with-tool mypy --with-tool pylint src/` | Lint + type check (with blending) |
| `opengrep --config=auto --severity=ERROR src/` | Security and pattern scanning |
| `vulture --min-confidence 90 src/` | Dead/unused code detection |
| `lizard src/ --min-cyclomatic-complexity 10` | Code complexity analysis |
| `impactguard-check-staged` | API impact analysis for staged changes |

## Development

```bash
# Setup
pip install -e ".[test]"

# Test
pytest

# Format
ruff format src/ tests/

# Format markdown
mdformat .

# Lint + type check (prospector runs ruff check + mypy + pylint together)
prospector --with-tool ruff --with-tool mypy --with-tool pylint src/
opengrep --config=auto --severity=ERROR src/

# find unused code
vulture --min-confidence 90 src/

# analyze code complexity
lizard src/ --min-cyclomatic-complexity 10

# track API impact
impactguard-check-staged
```

## Testing

Comprehensive test suite covering all functionality: happy paths, edge cases, error cases, boundary values, type correctness, and property-based tests using hypothesis.

## Code Style

- Format: ruff format
- Lint + Type check: prospector (runs ruff check + mypy + pylint with blending)
- Docstrings: Google style

## Release

Use `tools/release.sh` to automate version bumps, builds, and GitHub releases:

```bash
./tools/release.sh          # bump patch (default)
./tools/release.sh minor
./tools/release.sh major
```

The script:
- Checks working tree is clean; warns if not on `master`/`main`
- Runs `bumpversion <part> --tag --verbose`
- Pushes commit + tags
- Builds the package
- Creates a GitHub release with auto-generated notes

## MCP Server (if `<is_mcp_server>` is true)

```bash
# Install and use
pip install quadfix
```

Add to your `mcp.json`:

```json
{
  "mcpServers": {
    "quadfix": {
      "command": "quadfix"
    }
  }
}
```