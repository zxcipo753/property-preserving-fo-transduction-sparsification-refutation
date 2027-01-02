# Property-Preserving Sparsification by First-Order Transductions Fails at Half-Graph Height Three

Standalone Lean 4 formalization prepared for Palomar submission.

- **Preprint (Zenodo Concept DOI)**: https://doi.org/10.5281/zenodo.25784901
- **Latest Manuscript Deposit**: https://doi.org/10.5281/zenodo.25858027 (v1.0.4, 30 December 2026)
- **Authors**: Qian Peng ([ORCID: 0009-0009-2486-2485](https://orcid.org/0009-0009-2486-2485)), Peiwei Wu
- **Correspondence**: `qianpeng@student.unimelb.edu.au`
- **Repository**: https://github.com/zxcipo753/property-preserving-fo-transduction-sparsification-refutation

## Mathematical Scope Summary

Self-contained Lean 4 specification and verified proof development showing that property-preserving first-order transduction sparsification fails sharply at semi-induced half-graph height three: there exists a monadically stable class of height three whose graphs are shadows of high-girth hypergraphs and admit no weakly sparse representative under first-order transduction equivalence (and adding all loops refutes existential-positive sparsification), whereas every class of simple graphs of height at most two is equivalent without copying to a $K_{4,4}$-free class (and even $K_{2,2}$-free when given as shadows of girth-above-8 incidences). Full proofs reside in `Sparsification/` and `SparsificationSolution.lean`.

## Structure

- `Sparsification/` and `Sparsification.lean`: Full Lean 4 proof development in this repository (`Lean 4.35.0`, pinned `mathlib4`).
- `SparsificationChallenge.lean`: Standalone theorem/definition interface importing Mathlib only and declaring 32 `Sparsification` targets (`sorry`-stubbed for `lake comparator`).
- `SparsificationSolution.lean`: Solution module re-exporting `Sparsification`.
- `comparator.json`: Machine comparator manifest (`propext`, `Quot.sound`, `Classical.choice` only).
- `formalization.yaml`: Structured metadata, scope boundaries, and known gaps (Palomar schema v0.4 profile preserving author ORCID fields and `background` source relations).

## Exported Challenge Targets (32)

The Challenge interface exports a 32-target subset of the formalization mapped to the manuscript's section-relative numbering (`Sparsification/` retains the remaining results and computable-sequence extraction):

- **Theorem 1.1 (existential separation & diagonalization, without computable-sequence export)**: `Sparsification.strict_separation`, `Sparsification.finite_separation`, `Sparsification.diagonal_of_finite` (`finite_separation` unconditionally supplies `FiniteSeparation` for existential separating graph and incidence sequences; computable-sequence extraction `main_theorem` / `computed` remains in `Sparsification/`).
- **Corollary 1.2 & §1.1 (EP refutation, reflexive shadow & principal property)**: `Sparsification.ep`, `Sparsification.ep_of_witness`, `Sparsification.ep_of_finite`, `Sparsification.reflexive_shadow`, `Sparsification.principal`.
- **Corollary 8.1 (subsequence order modulo finite difference, without computed-sequence identification)**: `Sparsification.subsequences_of_finite`, `Sparsification.subsequences_of_avoidance` (establishes the `I \ J` finite equivalence characterization of transducibility, yielding continuum-sized antichains as a mathematical consequence; computed-sequence specialization `subsequences` remains in `Sparsification/`).
- **Lemma 2.1 (locality)**: `Sparsification.locality`, `Sparsification.formula_local`.
- **Lemma 3.1 (tree ladders)**: `Sparsification.trees`.
- **Proposition 3.2 (stability & nowhere denseness)**: `Sparsification.stable`.
- **Lemmas 4.1–4.2 (uniform forest counts & effective covers)**: `Sparsification.forest_bound`, `Sparsification.effective_cover`, `Sparsification.incidence_output`.
- **Lemma 5.2 (abstract rare-endpoint bound)**: `Sparsification.rare_endpoints` (abstract combinatorial form; incidence-stage specialization `rare_stage` stays in `Sparsification/`).
- **Section 2.4 supporting far-pair table**: `Sparsification.far_table_exists` (unary predictions for far active pairs at distance `> 2r + 1`; outward transport Lemma 5.3 `outward` stays in `Sparsification/`).
- **Lemma 7.1 & Appendix D supporting bounds (conditional sample counting & twin selection)**: `Sparsification.pruned_lower_from_samples` (final fiber-counting step of Lemma 7.1 conditional on `half`, `survive`, and `girth`; full probabilistic, square-root deletion, and logarithmic degree statements `pruned_candidates` / `joint_sample` stay in `Sparsification/`), `Sparsification.monochromatic` (Appendix D twin-selection helper).
- **Section 8 & §1.1 counting and reduction helpers**: `Sparsification.strict_count` (supporting §8 arithmetic separation inequality, distinct from Lemma 6.1 `current_bound` which stays in `Sparsification/`), `Sparsification.no_sparse`, `Sparsification.miss_hereditary`.
- **Sections 3 & 9 (exact half-graph height three)**: `Sparsification.height_three_bound`, `Sparsification.exact_height`.
- **Lemma 9.1 & Theorem 9.2 (sharp height-two `K_{4,4}`-free boundary)**: `Sparsification.nearcomplete`, `Sparsification.two`.
- **Proposition 9.3 (sharp height-two `K_{2,2}`-free incidence-shadow boundary)**: `Sparsification.lower`.
- **Proposition D.1 & Appendix D (label-transduction and round obstructions)**: `Sparsification.label_obstruction`, `Sparsification.no_flat`, `Sparsification.defeats`.

## Alignment & Exclusions

The 32 comparator targets above form a selected research-worthy subset and do **not** claim comparator coverage of all 17 numbered manuscript results or of computable-sequence execution. In particular, computable-sequence search wrappers (`main_theorem`, `subsequences`, `computed`, `arranged`, `locate`, `search`, `stages` in `EndToEnd.lean` using `Nat.find` / `Finset.choose`), Lemma 5.1 (`transport_path`), the incidence-stage specialization of Lemma 5.2 (`rare_stage`), Lemma 5.3 (`outward`), Lemma 6.1 (`current_bound`, `exact_current`), the full probabilistic and logarithmic-degree version of Lemma 7.1 (`pruned_candidates`, `joint_sample`), and `incidence_girth` reside in `Sparsification/` and `SparsificationSolution.lean` outside `comparator.json`. Mechanical Lean checking and comparator verification are performed in the registry/CI environment using pinned `lean-toolchain` (`leanprover/lean4:v4.35.0`). Notice that MIT applies to this code branch while Creative Commons Attribution 4.0 International (https://creativecommons.org/licenses/by/4.0/) covers the companion Zenodo manuscript and bundled `main.tex`.

## AI Assistance

Antigravity and Codex contributed to proof exploration, Lean 4 formalization, verification scripting, and manuscript drafting. Qian Peng and Peiwei Wu conceived the research program, shaped the mathematical framework and proof strategy, reviewed and revised the manuscript and the Lean 4 formalization scope, and take responsibility for the content.

## License

This Lean 4 repository branch is licensed under the [MIT License](LICENSE). The authors Qian Peng and Peiwei Wu grant the MIT License for this code branch; the companion Zenodo manuscript and bundled upstream `main.tex` remain under [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/).
