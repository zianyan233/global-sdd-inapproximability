# Source and verification

[COLT 2026 · Ye, Amin and Özdağlar, §7, global SDD approximation, p. 6935 (PDF p. 12)](https://raw.githubusercontent.com/mlresearch/v336/main/assets/ye26a/ye26a.pdf#page=12) asks whether the minimum cardinality can be approximated within a constant factor. [Definition 1](https://raw.githubusercontent.com/mlresearch/v336/main/assets/ye26a/ye26a.pdf#page=4) requires a global dataset to determine the entire argmin set. [Assumption 12](https://raw.githubusercontent.com/mlresearch/v336/main/assets/ye26a/ye26a.pdf#page=6) requires every vertex to have exactly as many positive coordinates as the rank of the equality matrix. The complexity statements use explicitly encoded rational input. The lower bound permits arbitrary real linear queries and unrestricted decoding.

The [source paper](https://proceedings.mlr.press/v336/ye26a.html) and [related work on network flows](https://doi.org/10.5281/zenodo.24570846) concern exact hardness. The latter [excludes approximation](https://github.com/DannyExperiments/minimum-measurement-dimension-flows/blob/main/CLAIM_SCOPE_AND_LIMITATIONS.md) from its stated scope. No priority claim is made for exact hardness.

## Formal and computational scope

[GlobalSDD.lean](lean/GlobalSDD.lean) was checked with Lean 4.33.1, warnings treated as errors. [Mathlib v4.33.1](lean/lake-manifest.json) is pinned at `0df444a360eaa60ab8c11dca51a86af692955474`. The [nine axiom reports](lean/axioms.log) list only `propext`, `Classical.choice` and `Quot.sound`.

- The [formal proof](lean/README.md) gives the 3-CNF gap for every positive variable count and every simplex dimension, returns to the original standard-form variables, and proves the counting implication for an integer approximation factor.
- The [paper](paper/main.pdf) proves the bit bounds, approximation hardness, total unimodularity, nondegeneracy, separate cube-prior reduction and NP-completeness of deciding whether the minimum is **at least** a given threshold. These are not claims of formalization.
- The [finite checks](verification/README.md) compare exact rational and Z3 calculations on 281 formulas and 16 graph thresholds. The [log](verification/verify.log) covers 6,592 clause-instance checks and 1,446 lifted graph checks. They supplement the general proof.

## Provenance and reproduction

The [source revision](https://github.com/zianyan233/global-sdd-inapproximability/tree/7bcc076f0185def2e9ceb00bd3f8afbe132012b4) credits Yuanhongde Wang. The [MIT notice](LICENSE) and checker are unchanged. The TeX adds Latin Modern fonts. The Lean port makes six tactic imports private without changing the statements or proofs.

From the repository root, use Bash, Python in a virtual environment, Elan and pdfLaTeX. Check the distributed files before rebuilding the PDF. The initial dependency download needs network access.

```bash
set -eo pipefail
sha256sum -c SHA256SUMS
python3 -m pip install -r verification/requirements.txt
python3 -I -B verification/verify.py | diff -u verification/verify.log -
(cd lean && lake exe cache get)
bash lean/verify.sh
(cd paper && pdflatex -halt-on-error main.tex && pdflatex -halt-on-error main.tex)
```

AI tools assisted research, writing, formalization and internal checks. This independent preprint has not been externally peer reviewed.
