# Reproduction

All paths below are relative to the repository or extracted archive root.

## Integrity and paper

```sh
sha256sum --check --quiet MANIFEST.sha256
sha256sum --check --quiet evidence/REUSED.sha256
sh build.sh
```

The 29-page article uses AMS article class, Latin Modern, standard AMS
packages, geometry, mathtools, microtype, graphicx, xcolor, TikZ and
hyperref. Both figures are compiled from TeX sources. The recorded
environment used pdfTeX 1.40.28, TeX Live 2025, LaTeX 2025-11-01,
latexmk 4.87 and TikZ 3.1.11a. The build sets UTC and
`SOURCE_DATE_EPOCH=1798416000`. Other TeX versions can change PDF bytes.

## Review the scientific records

```sh
python3 -B scripts/check_document.py
python3 -B scripts/check_table.py
```

The document check requires Python with pypdf and Poppler tools. The
table check uses Python's standard library and compares the saved
enclosures with the paper; it does not recompute the boundary solvers.
The [index](evidence/doubles.tsv) identifies all 33 tests, their integer
frequency data, lower and upper endpoints, and the line of each saved
record.

The five optional original mathematical programs and their recorded
outputs are listed below. Run only if a fresh arithmetic reproduction
is desired; they can be more expensive than the document/table checks.

| Program | Saved output | Role |
| --- | --- | --- |
| `scripts/check_arithmetic.py` | [arithmetic.txt](evidence/arithmetic.txt) | Appendix A finite residue, polynomial and valuation identities |
| `scripts/check_coefficients.py` | [coefficients.txt](evidence/coefficients.txt) | Matrix exponentials and norm coefficients |
| `scripts/check_uniform_gap.py` | [uniform-gap.txt](evidence/uniform-gap.txt) | Two normalized bounds at N=11419 |
| `scripts/check_cycles.py` | [cycles.txt](evidence/cycles.txt) | Spatial-root enclosures |
| `scripts/check_projections.py` | [projections.txt](evidence/projections.txt) | Direct tests, including N=93 and all doubles at N=447811 |

These original Python programmes used Python 3.14.4 and standard-library
interval arithmetic. For a fresh rerun, use an isolated copy and leave
the original saved logs unchanged. The preserved
[ten digests](evidence/REUSED.sha256) authenticate the scripts and records.
The complete analytic arguments appear in the article and the
[proof map](docs/PROOF-MAP.md). The external complex Schanuel result is
identified at its original revision in the [source note](evidence/SOURCES.md);
this package does not separately replay that external proof.
