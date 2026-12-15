STATUS: SOLVED

The [selected COLT 2026 §7 question](TARGET.md) asks for a constant-factor approximation to minimum global SDD cardinality. The [preprint](paper/main.pdf) proves that a polynomial-time algorithm with such a guarantee would imply P = NP. This holds on nondegenerate LPs with positive minimum, even for the two restricted classes in Theorem 1. For rational standard-form LPs with bounded open polyhedral priors, the converse holds as well. If P = NP, one can compute an exact minimum dataset.

## Evidence and scope

- [Proof and sources](paper/main.tex) and [internal adversarial review](REVIEW.md).
- [Lean source](lean/GlobalSDD.lean) and [build log](lean/build.log). The direct Lean 4.35.0 build used the pinned Mathlib revision and the shared sprint lock. Zero errors, zero warnings, no proof placeholders. All nine axiom reports contain only `propext`, `Classical.choice` and `Quot.sound`.
- The formal result `raw_gap` establishes the 3-SAT size gap in the full LP. `raw_distinguish` proves the approximation threshold implication. The bit-model reductions, NP-completeness inputs, support and minor arguments, independent-cost construction, and general threshold complexity proof are in the paper.
- [Exact verifier](verification/verify.py) and [log](verification/verify.log). The replay matched byte for byte on 6,592 clause and 1,446 graph vertex checks.
- The result is an independent preprint. The literature search found no earlier approximation resolution. Priority and external peer review are unconfirmed.
