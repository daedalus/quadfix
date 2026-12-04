# Changelog

All notable changes to this project will be documented in this file.

The format is based on [Keep a Changelog](https://keepachangelog.com/en/1.1.0/),
and this project adheres to [Semantic Versioning](https://semver.org/spec/v2.0.0.html).

## [Unreleased]

### Added
- `quadfix analyze --sarif OUT`: SARIF 2.1.0 export (`src/quadfix/sarif.py`)

### Fixed
- `--run` no longer crashes when an analyzed function returns a numpy array; it is reported as unidentified (`common.same_behaviour`)

## [0.1.0] - 2026-12-04

### Added
- Initial release of quadfix
- Static analysis of loop structure and complexity bounds
- Optional Z3-backed equivalence proofs
- CEGIS-based linear replacement synthesis
- Built-in demo laboratory
- Full pytest suite
- CI/CD workflows (test, lint, build, publish)

[0.1.0]: https://github.com/daedalus/quadfix/releases/tag/v0.1.0