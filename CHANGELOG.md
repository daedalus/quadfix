# Changelog

All notable changes to this project will be documented in this file.

The format is based on [Keep a Changelog](https://keepachangelog.com/en/1.1.0/),
and this project adheres to [Semantic Versioning](https://semver.org/spec/v2.0.0.html).

## [Unreleased]

### Added
- `quadfix analyze --sarif OUT`: SARIF 2.1.0 export (`src/quadfix/sarif.py`)
- `tri_pairs` / `tri_pairs_incl` problems: the four triangular summation identities
  (e.g. `sum_{k=0}^{n} sum_{j=k}^{n} 1 = (n+1)(n+2)/2`) as specs, with the four
  loop-shape scans, the closed-form replacements and the off-by-one and
  diagonal decoys; `ProofDomain.with_int` lets `--prove` check them over one
  symbolic integer instead of vacuously over lists

### Fixed
- `--run` no longer crashes when an analyzed function returns a numpy array; it is reported as unidentified (`common.same_behaviour`)
- an O(1) replacement (measured slope 0.0) is no longer "not measurably faster": the slope was read as missing and the rewrite skipped (`analysis.analyze_program`)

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
