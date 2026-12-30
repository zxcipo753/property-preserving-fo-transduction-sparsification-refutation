# Refutation of Property-Preserving First-Order Transduction Sparsification

Qian Peng and Peiwei Wu · v1.0.0 · December 30, 2026

The preprint refutes the property-level sparsification conjecture of Mählmann and Siebertz (arXiv:2601.15890, Conjecture 1.3, and LICS 2026, Conjecture 3). The witness class is monadically stable, has semi-induced half-graph height three, and excludes co-matchings of order three. Sparse incidence graphs suffice to generate it. Yet no weakly sparse class transducible from the witness can generate it in return, even with fixed copying factors. The separation also holds for the hereditary closure.

## Manuscript and finite checks

[`main.tex`](main.tex) contains the self-contained proof, the examples testing its hypotheses, and the references. [`verify.py`](verify.py) uses only the Python 3 standard library. From the staging directory containing `work/`, run

```sh
OMP_NUM_THREADS=1 python3 -IB -W error work/verify.py
```

From the [repository](https://github.com/zxcipo753/property-preserving-fo-transduction-sparsification-refutation) root with the script in the current directory, run

```sh
OMP_NUM_THREADS=1 python3 -IB -W error verify.py
```

Keep assertions enabled. A successful run ends with `PASS` and exit status 0. The script checks finite cases of locality, copying, block deletion, reconstruction, pruning, and the counting inequalities. The unbounded claims are proved in the manuscript. The proof filename in the script’s closing message refers to the argument now in `main.tex`.

## Author contributions and AI disclosure

Qian Peng and Peiwei Wu conceived the research program, shaped the mathematical framework and proof strategy, reviewed and revised the manuscript, and take responsibility for the content of the paper. AI assistants (Antigravity and Codex) contributed to proof exploration, verification scripting, and manuscript drafting.
