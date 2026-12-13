# A Square Counterexample to a Statistical Query Criterion for Bounded-Memory Learning

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25144959.svg)](https://doi.org/10.5281/zenodo.25144959)

**Yuanhongde Wang** · [ORCID](https://orcid.org/0009-0002-0915-1481) · Preprint

[Paper](paper/main.pdf) · [LaTeX](paper/main.tex) · [Formal proof](lean/SquareSQ/Growth.lean) · [Source and scope audit](AUDIT.md) · [Independent check](review/REVIEW.md) · [Exact checks](verification/exact.py)

This preprint gives a counterexample to the **necessity direction** of [Gonen, Lovett and Moshkovitz, NeurIPS 2020, Conjecture 1, p. 3](https://proceedings.neurips.cc/paper_files/paper/2020/file/665d5cbb82b5785d9f344c46417c6c36-Paper.pdf#page=3). It addresses the polynomial in inverse error written in that conjecture. It is not a claim that the paper's quantitative Theorems 1 and 2 fail.

## Original question

Alon Gonen, Shachar Lovett and Michal Moshkovitz, *Towards a Combinatorial Characterization of Bounded-Memory Learning*, NeurIPS 2020. [Conjecture 1, p. 3](https://proceedings.neurips.cc/paper_files/paper/2020/file/665d5cbb82b5785d9f344c46417c6c36-Paper.pdf#page=3) asks whether, for every error tolerance, bounded-memory learning at a known law $P$ is equivalent to a polynomial-in-inverse-error bound on SQ dimension at every pointwise multiplicatively close law. The two sides use different quantifiers: the learner must work at $P$; the dimension test ranges over all nearby $Q$. See [Appendix A, p. 12](https://proceedings.neurips.cc/paper_files/paper/2020/file/665d5cbb82b5785d9f344c46417c6c36-Supplemental.pdf#page=12) for the PAC convention and SQ dimension. This is a preprint responding to the conference paper, not itself a NeurIPS publication.

## Result

For every integer $s\ge1$, the class and domain both have size $N=3s^2 2^{s^2+s}$. The sign matrix is symmetric, and any two distinct rows or columns disagree on at least a sixth of the entries. Under the uniform law:

- A deterministic one-pass learner recovers **every target** with success probability at least $13/16$, using at most $49s^2$ bits and $225s^6$ examples.
- The statistical query dimension is at least $2^s$. This exceeds every fixed polynomial in $1/\varepsilon$ for $\varepsilon=1/100$, and also for $\varepsilon_s=1/(s^2+4)$.
- The uniform law itself belongs to every allowed multiplicative neighborhood. Requiring the dimension bound throughout a neighborhood cannot remove this obstruction.

The proof uses a short parity key and a longer message, with three cyclic tags. One tag lets the learner infer the key, the next reveals individual message bits, and the third preserves separation. The learner guesses only a tag and a coordinate, then validates its proposal on fresh data.

The paper also distinguishes a common subpolynomial bound on the radius and dimension from **independent** subpolynomial bounds. Only the former is refuted by this example. For each radius $\mu=N^{o(1)}$, the example admits the separate upper bound $18\mu s^2 2^s=N^{o(1)}$. The original Theorem 2 also allows a term exponential in the square root of memory. Statistical query dimension is not the number of queries made by an arbitrary algorithm.

## Reproduce

Requirements: Python 3.10 or later (standard library only), Lean 4.33.1 and the Mathlib version pinned in [the manifest](lean/lake-manifest.json).

~~~sh
sha256sum -c SHA256SUMS
(cd lean && lake exe cache get)
bash verification/replay.sh
~~~

To use prebuilt dependencies without a network connection, set `LEAN_PATH` to the pinned dependency paths and use `bash verification/replay.sh --local`. This compiles all eight modules in order into a fresh temporary directory. To run only the independent integer calculation:

~~~sh
python3 verification/exact.py | diff -u verification/exact.json -
python3 review/independent.py
~~~

The [recorded replay](verification/replay.txt) reproduces the [kernel dependency report](verification/axioms.txt) for 102 named theorems and the [finite counts](verification/exact.json) byte for byte. Only `propext`, `Classical.choice` and `Quot.sound` occur in those dependencies. The independent inclusion–exclusion calculation agreed with the dynamic program on all three instances (876 targets, 598,308 ordered unequal row pairs). These finite checks do not replace the asymptotic proof.

[MIT license](LICENSE) · [Citation metadata](CITATION.cff)
