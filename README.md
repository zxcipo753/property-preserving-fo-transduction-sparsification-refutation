# Refutation of Property-Preserving First-Order Transduction Sparsification

Qian Peng and Peiwei Wu · December 30, 2026

v1.0.3 · [Zenodo concept DOI](https://doi.org/10.5281/zenodo.25784901) · [Archived preprint v1.0.1](https://doi.org/10.5281/zenodo.25785913)

Corresponding author Qian Peng · qianpeng@student.unimelb.edu.au

The preprint refutes the property-preserving sparsification conjectures of Mählmann and Siebertz ([LICS 2026](https://doi.org/10.4230/LIPIcs.LICS.2026.67), Conjectures 3 and 7, numbered 1.3 and 1.7 in [the preprint](https://arxiv.org/abs/2601.15890v1)). The witness is a monadically stable class given by a computable sequence of graphs. Each graph has semi-induced half-graph height three and excludes the co-matching of order three. A fixed pair of first-order transductions through intermediates excluding a fixed biclique recovers only finitely many sequence members from the whole sequence, even with fixed copying factors.

The hereditary closure also has no weakly sparse representative under transduction equivalence. Adding all loops yields the reflexive counterexample for existential positive transductions. Both witnesses admit explicit one-way representations from nowhere dense incidence graphs. Every class of simple graphs of height at most two is equivalent without copying to a class excluding the biclique of order four.

## Manuscript and finite checks

[`main.tex`](main.tex) contains the self-contained proof, the examples testing its hypotheses, and the references. [`verify.py`](verify.py) uses only the Python 3 standard library. Run the following command from the [repository](https://github.com/zxcipo753/property-preserving-fo-transduction-sparsification-refutation) root.

```sh
OMP_NUM_THREADS=1 python3 -IB -W error verify.py
```

Keep assertions enabled. A successful run prints a final line beginning with `PASS` and exits with status 0. The script checks finite cases of locality, copying, reconstruction, pruning and the counting inequalities. It also tests the collision after simultaneous block deletions in Appendix B, reflexive decoding and the height-two argument. The manuscript proves the unbounded claims. The script does not generate the witness sequence.

## Lean 4 proofs

The companion archive `Sparsification-lean4-e2e-v103.tar.gz` contains the library, the declaration export and the saved checker transcripts. The library proves the 17 numbered results. Its search selects the first successful code, so the sequence may differ from the one in Section 8. The height-two proof uses eight anchors, and the common-label obstruction uses integer point–line incidences. The proofs are independent of the finite checks in `verify.py`.

From the repository root, extract the archive into a fresh directory and run the static checks with assertions enabled.

```sh
tar -xzf Sparsification-lean4-e2e-v103.tar.gz
cd Sparsification-lean4-e2e-v103
python3 -IB -W error scope_check.py ../main.tex
python3 -IB -W error proof_paths.py
python3 -IB -W error export_check.py
shasum -a 256 -c SHA256SUMS
```

See `SCOPE.md` for the correspondence between the statements and the Lean declarations. These commands inspect the supplied evidence without rerunning a proof checker.

## Author contributions and AI disclosure

Qian Peng and Peiwei Wu conceived the research program, shaped the mathematical framework and proof strategy, reviewed and revised the manuscript and the Lean 4 formalization scope, and take responsibility for the content of the paper. AI assistants (Antigravity and Codex) contributed to proof exploration, Lean 4 formalization, verification scripting, and manuscript drafting.
