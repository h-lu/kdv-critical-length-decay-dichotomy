# Lean formalization and validation

This project formalizes 49 independently reviewed statements of Haibo Lu's
29-page paper, *A sharp decay dichotomy for the Korteweg–de Vries equation at
critical lengths*. The exact mathematical source is the
[public paper revision](https://github.com/h-lu/kdv-critical-length-decay-dichotomy/tree/59d85fd7f6fe5fdc0cce71a5ebc0c2f0d336cfde) (PDF SHA-256 `2f05c3e7677de0dfb5f9484ba30baeb8b0116535763053f8f75ff32cee9545a8`).

[![Lean formal verification](https://github.com/h-lu/kdv-critical-length-decay-dichotomy/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/h-lu/kdv-critical-length-decay-dichotomy/actions/workflows/lean.yml)

## Formalization targets

The reference Challenge files contain intentional placeholders; separate
Solution files contain proof-side declarations. See [TARGETS.tsv](TARGETS.tsv)
for exact declaration names, statement-type hashes, paper anchors and explicit
hypotheses. The workflow checks these 49 targets in 23 groups:

| Group | Formalized declarations |
| --- | --- |
| Main | `Kdv.fixed_length`, `Kdv.all_critical` |
| Families | `Kdv.stationary_only`, `Kdv.twelve_lengths`, `Kdv.infinite_families`, `Kdv.stationary_sequence` |
| Energy | `Kdv.noncritical`, `Kdv.forced_linear`, `Kdv.global_energy`, `Kdv.time_map_derivative` |
| Spectrum | `Kdv.undamped_modes` |
| Polynomial | `Kdv.polynomial_model` |
| Step | `Kdv.one_period` |
| Flux | `Kdv.quadratic_rotation`, `Kdv.boundary_harmonics`, `Kdv.quartic_loss` |
| Phases | `Kdv.phase_basis`, `Kdv.laurent_phases`, `Kdv.separated_phases`, `Kdv.response_converse`, `Kdv.all_doubles` |
| Response | `Kdv.simultaneous_splitting`, `Kdv.harmonic_exclusion`, `Kdv.response_unique`, `Kdv.test_equivalence`, `Kdv.split_and_determinant` |
| Loss | `Kdv.two_period_loss`, `Kdv.slow_mean` |
| Factor | `Kdv.rotation_factor` |
| Cubic | `Kdv.cubic_dissipation`, `Kdv.angular_maximum` |
| Envelope | `Kdv.optimal_uniform` |
| LogTime | `Kdv.logarithmic_dynamics` |
| Profiles | `Kdv.rotating_profiles` |
| Stationary | `Kdv.endpoint_law`, `Kdv.stationary_selection` |
| Actions | `Kdv.stationary_cubic`, `Kdv.plane_equations` |
| Limits | `Kdv.attainable_energies`, `Kdv.low_dimensional_limits` |
| Optimization | `Kdv.low_dimensional_optimum` |
| FirstMixed | `Kdv.first_mixed`, `Kdv.first_enclosures`, `Kdv.first_individual` |
| FirstOptimum | `Kdv.first_uniform` |
| Direct | `Kdv.table_bounds`, `Kdv.exceptional_delta` |
| Bases | `Kdv.laurent_cubics`, `Kdv.prime_multiples` |

**Scope:** The all-critical-length theorem and four other declarations are
conditional on the explicit proposition `Kdv.ComplexSchanuel`. The proof
does not claim to establish Schanuel's conjecture. No external proof of this
hypothesis is imported. A successful verification only checks the supplied
Lean theorem types; it is not a new unconditional result or a journal or
registry acceptance.

## Source layout
- `KdvSpec.lean`: shared mathematical definitions.
- `KdvChallenge/`: frozen statement-aligned Challenges, importing Mathlib.
- `KdvSolution/`: proof modules; 23 group entry points, with dependency
  closure selected by Lean.
- `comparators/` and `metadata/`: the 23 group configurations and exact
  per-group metadata; the theorem groups partition all 49 names.
- `lean-toolchain` and `lake-manifest.json`: Lean 4.36.0 and pinned dependencies.
- [SOURCE-SHA256SUMS](SOURCE-SHA256SUMS): hashes of the actual published
  formalization files.

The public copy preserves all mathematical source and comparator configurations
from the checked local proof checkpoint; only the comment in the originally
author-developed `KdvSolution/Brouwer/SectionFixedPoint.lean` was updated
to state its source attribution in this publication. All imported third-party
source retains change notices and Apache-2.0 license text. No compiled objects,
private logs or project archives are included.

## Verification

On a compatible environment, the ordinary protected command is
`lake comparator --paranoid --config comparators/Main.json`. All 23
configurations use the same three permitted axioms: `propext`,
`Quot.sound`, `Classical.choice`. Github Actions calls the official
[PalomarSubmission workflow](https://github.com/PalomarRegistry/PalomarSubmission/tree/e6254aed82dfc3bace3b4a7109c2c29a1cca56e8)
in full mechanical verification mode, with standard resource profile, no
modification of isolation settings, and bounded parallelism. The badge links to current verification results. This workflow is CI verification, not a Palomar registry submission.

The original Lean source is Apache-2.0; see [NOTICE](NOTICE),
[SOURCE-PROVENANCE.tsv](SOURCE-PROVENANCE.tsv) and module-level notices.
The paper and existing reproduction materials retain their previous rights
and terms; see the repository [licensing scope](../LICENSE-SCOPE.md).
