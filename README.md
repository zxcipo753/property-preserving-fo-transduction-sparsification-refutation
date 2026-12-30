# Refutation of Property-Preserving First-Order Transduction Sparsification

Qian Peng and Peiwei Wu · v1.0.1 · December 30, 2026

The preprint refutes the property-level sparsification conjecture of Mählmann and Siebertz (arXiv:2601.15890, Conjecture 1.3, and LICS 2026, Conjecture 3). The witness class is monadically stable, has semi-induced half-graph height three, and excludes co-matchings of order three. Sparse incidence graphs suffice to generate it. Yet no weakly sparse class transducible from the witness can generate it in return, even with fixed copying factors. The separation also holds for the hereditary closure.

## Manuscript and finite checks

[`main.tex`](main.tex) contains the self-contained proof, the examples testing its hypotheses, and the references. [`verify.py`](verify.py) uses only the Python 3 standard library. Run the following command from the [repository](https://github.com/zxcipo753/property-preserving-fo-transduction-sparsification-refutation) root.

```sh
OMP_NUM_THREADS=1 python3 -IB -W error verify.py
```

Keep assertions enabled. A successful run prints a final line beginning with `PASS` and exits with status 0. The script checks finite cases of locality, copying, reconstruction, pruning, and the counting inequalities. It also checks the collision after simultaneous block deletions in Appendix B of `main.tex`. The manuscript proves the unbounded claims.

## Author contributions and AI disclosure

Qian Peng and Peiwei Wu conceived the research program, shaped the mathematical framework and proof strategy, reviewed and revised the manuscript, and take responsibility for the content of the paper. AI assistants (Antigravity and Codex) contributed to proof exploration, verification scripting, and manuscript drafting.
