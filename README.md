# Inapproximability of global sufficient decision datasets

Yuanhongde Wang ([ORCID](https://orcid.org/0009-0002-0915-1481)) · Independent preprint · 15 December 2026

[Paper](paper/main.pdf) · [LaTeX](paper/main.tex) · [Lean proof map](lean/README.md) · [Verification](STATUS.md) · [MIT license](LICENSE)

**Problem source:** [COLT 2026 · Ye, Amin and Özdağlar, §7, global SDD approximation, p. 6935 (PDF p. 12)](https://raw.githubusercontent.com/mlresearch/v336/main/assets/ye26a/ye26a.pdf#page=12), last sentence of “Hardness beyond degeneracy and approximability” in [Learning Decision-Sufficient Representations for Linear Optimization](https://proceedings.mlr.press/v336/ye26a.html).

> Moreover, it is open whether one can compute a global SDD whose cardinality is within a constant factor of the minimum.

**No polynomial-time constant-factor approximation exists unless P = NP.** For every fixed $0<\varepsilon<1$, even a factor of $d^{1-\varepsilon}$ would imply P = NP, where $d$ is the number of cost coefficients. A single fixed list of linear measurements must determine the entire optimizer set for every admissible cost. Only the number of measurements is approximated.

Both reductions use nondegenerate standard-form linear programs, bounded open full-dimensional priors and positive optima. In each case the minimum is $n$ on no instances and $n+m$ on yes instances. The additional restrictions hold **separately**:

- The 3-SAT construction uses a totally unimodular equality matrix with right-hand sides in $\{1,2\}$.
- The Max Cut construction uses a translated open cube of side length two as its cost prior.

COLT is the venue of the source problem, not this preprint.

AI tools assisted research, writing, formalization and internal checks. This independent preprint has not been externally peer reviewed.
