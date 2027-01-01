# Property-Preserving Sparsification by First-Order Transductions Fails at Half-Graph Height Three

Qian Peng and Peiwei Wu · December 30, 2026

v1.0.3 · [Zenodo concept DOI](https://doi.org/10.5281/zenodo.25784901)

Corresponding author Qian Peng · qianpeng@student.unimelb.edu.au

We refute the property-preserving sparsification conjectures of Mählmann and Siebertz ([LICS 2026](https://doi.org/10.4230/LIPIcs.LICS.2026.67), Conjectures 3 and 7, numbered 1.3 and 1.7 in [the preprint](https://arxiv.org/abs/2601.15890v1)). The witness is a monadically stable class given by a computable sequence of graphs. Each graph has semi-induced half-graph height three and excludes the co-matching of order three. A fixed pair of first-order transductions through intermediates excluding a fixed biclique recovers only finitely many sequence members from the whole sequence, even with fixed copying factors.

The hereditary closure also has no weakly sparse representative under transduction equivalence. Adding all loops yields the reflexive counterexample for existential positive transductions. Both witnesses admit explicit one-way representations from nowhere dense incidence graphs. At height at most two every simple graph class has a copying-free equivalent excluding the biclique of order four. For infinite subsequences of the witness, transducibility is exactly inclusion of the index sets modulo finite sets.

## Manuscript and finite checks

[`main.tex`](main.tex) contains the self-contained proof, the examples testing its hypotheses, and the references. [`verify.py`](verify.py) uses only the Python 3 standard library. Run the following command from the [repository](https://github.com/zxcipo753/property-preserving-fo-transduction-sparsification-refutation) root.

```sh
OMP_NUM_THREADS=1 python3 -IB -W error verify.py
```

With assertions enabled, a successful run prints a final line beginning with `PASS` and exits with status 0. The script checks finite cases of locality, copying, reconstruction, pruning and the counting inequalities. It also tests the collision after simultaneous block deletions in Appendix B, reflexive decoding and the height-two argument. The manuscript proves the unbounded claims. The script does not generate the witness sequence.

## Lean 4 proofs

The companion archive contains the proofs of all 17 numbered results, the exported declarations and the saved checker transcripts. Its scope table maps each result to a Lean declaration. The proofs are independent of the finite tests in `verify.py`.

For Lemmas 4.1 and 4.2, the formal proof splits the selected labels along the forest and builds their matrix of local pair types by successive binary joins. For Theorem 1.1 it uses the degree-independent estimate of Section 6 and searches for the first successful code. The resulting sequence may differ from the one in Section 8. The logarithmic degree bound of Lemma 7.1 is proved separately for the pruned candidates. For Theorem 9.2 the proof uses eight anchors per dense component. For Proposition D.1 it uses integer point–line incidences.

The archived scope checker binds the entire source and line numbers to the Git tag `v1.0.3`. The commands below check that source, then compare the complete numbered statements in the working manuscript with their archived counterparts. They inspect saved evidence without rerunning the Lean kernel.

From a checkout containing the tag, place the single companion Lean archive from the [release](https://github.com/zxcipo753/property-preserving-fo-transduction-sparsification-refutation/releases/tag/v1.0.3) in the repository root. Run the following there with Python 3.11 or later.

```sh
(
  set -eu
  work=$(mktemp -d)
  git show v1.0.3:main.tex > "$work/tagged.tex"
  mkdir "$work/lean"
  tar -xzf ./Sparsification-lean4-*.tar.gz -C "$work/lean" --strip-components=1
  (
    cd "$work/lean"
    shasum -a 256 -c SHA256SUMS
    python3 -IB -W error scope_check.py ../tagged.tex
    python3 -IB -W error proof_paths.py
    python3 -IB -W error export_check.py
  )
  python3 -IB -W error - "$work/tagged.tex" main.tex <<'PY'
import re
import sys
from pathlib import Path

env = rb"\\begin\{(theorem|lemma|proposition|corollary)\}.*?\\end\{\1\}"
def statements(path):
    return [m[0] for m in re.finditer(env, Path(path).read_bytes(), re.S)]

tagged, working = map(statements, sys.argv[1:])
assert len(tagged) == 17 and tagged == working
print("All 17 numbered statements match the archived source.")
PY
)
```

See `SCOPE.md` in the archive for the mathematical correspondence and differences of proof. The byte comparison covers the numbered statements only. Changes to definitions or conventions outside them require separate review.

## Author contributions and AI disclosure

Qian Peng and Peiwei Wu conceived the research program, shaped the mathematical framework and proof strategy, reviewed and revised the manuscript and the Lean 4 formalization scope, and take responsibility for the content of the paper. AI assistants (Antigravity and Codex) contributed to proof exploration, Lean 4 formalization, verification scripting, and manuscript drafting.
