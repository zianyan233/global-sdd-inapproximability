# Inapproximability of global sufficient decision datasets

[Preprint (PDF)](paper/main.pdf) · [LaTeX](paper/main.tex) · [Source question](TARGET.md) · [Review](REVIEW.md) · [Status](STATUS.md)

**No polynomial-time constant-factor approximation exists unless P = NP.** This answers the global dataset approximation question of [Ye, Amin and Özdağlar, COLT 2026, §7](https://raw.githubusercontent.com/mlresearch/v336/main/assets/ye26a/ye26a.pdf#page=12).

A global sufficient decision dataset (SDD) is a fixed set of linear measurements of an unknown cost vector. From the readings one must be able to recover the entire optimizer set of a given linear program for every allowed cost. We minimize the number of measurements. For every fixed $0<\varepsilon<1$, even a $d^{1-\varepsilon}$-approximation would imply P = NP, where $d$ is the number of cost coefficients.

Both reductions use nondegenerate standard-form LPs and bounded, open, full-dimensional cost priors. The minimum is always positive.

| Reduction | Additional restriction | No instance | Yes instance |
| --- | --- | ---: | ---: |
| 3-SAT on $n$ variables | Totally unimodular equality matrix, right-hand sides 1 and 2 | $n$ | $n+m$ |
| Max Cut on $n$ edges | Independent cost intervals of equal width | $n$ | $n+m$ |

## Why the gap can be large

The LP has a simplex of dimension $m$. Moving away from its origin expands a box in $n$ other coordinates. At one cost, the entire box over the origin is optimal, forcing $n$ independent measurements. In a no instance every optimizer remains over the origin. In a yes instance a second cost makes the optimized value constant over the simplex. This forces $m$ more independent measurements.

For an integer approximation factor $K$, take $m=Kn$. In a no instance an approximation returns at most $Kn$ queries. In a yes instance every sufficient dataset has at least $(K+1)n$. Counting the returned queries decides the original problem.

## What was verified

- [Lean 4.35.0 with Mathlib](lean/GlobalSDD.lean) proves the exact 3-SAT gap, including the original standard-form variables and all real linear measurement maps, and the constant-factor counting implication. See the [proof map](lean/README.md) and [axiom audit](lean/build.log).
- The [paper](paper/main.pdf) proves the complexity and encoding statements, total unimodularity, nondegeneracy, the separate cube-prior reduction, and NP-completeness of the size threshold.
- [Exact checks](verification/README.md) cover 281 formulas and 16 graph thresholds. The [saved output](verification/verify.log) reports 8,038 tests of vertex reachability. These finite checks use rational elimination and Z3 linear real arithmetic.

## Reproduction

Run from the repository root in a Python environment with pip, with Lean managed by elan and pdfLaTeX installed. The manifest pins Mathlib. Skip the cache command if the matching packages are already available.

```sh
python3 -m pip install -r verification/requirements.txt
python3 verification/verify.py | diff -u verification/verify.log -
./lean/locked.sh lake exe cache get $(awk '/^public import / {print $3}' lean/GlobalSDD.lean)
./lean/check.sh | diff -u lean/build.log -
(cd paper && pdflatex -halt-on-error main.tex && pdflatex -halt-on-error main.tex)
```

The Lean version line may vary by platform. [check.sh](lean/check.sh) also supports a preinstalled package cache. The reference run used that option. Both Lean scripts use the sprint build lock.

Yuanhongde Wang (zianyan233), December 2026. Independent preprint with AI assistance for research, drafting, implementation and internal review. No external peer review is claimed.
