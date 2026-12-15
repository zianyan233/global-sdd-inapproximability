# Formal proof map

[GlobalSDD.lean](GlobalSDD.lean) works over the reals. A formula is a finite function from clause indices to triples of signed variable indices. Clauses may repeat literals. `Sat` quantifies over all Boolean assignments.

| Lean declaration | Role |
| --- | --- |
| `LP`, `lpCost`, `LPOpt` | Standard-form constraints, objective including the slack cost, and optimality |
| `RawPrior`, `effective`, `sectionCost` | Raw prior, cost reduction, linear choice of raw costs realizing any reduced cost |
| `RawAchieves` | A real linear map into a space of $r$ readings determines membership in the argmin set for every decision |
| `RawMinimum` | Such a map exists at the stated size and every sufficient map needs at least that size |
| `round_of_large`, `tie_of_sat` | Sign rounding and the interior simultaneous tie |
| `cost_lb`, `cost_pick`, `opt_of_strict` | Conditional minimization and all optimizers in the strict case |
| `kernel_fst`, `kernel_zero` | Perturbations in the kernel force injectivity on the first block, then on the whole reduced cost space |
| `gap`, `distinguish` | Reduced-coordinate gap and separation by a count threshold |
| `cost_identity`, `transfer`, `raw_iff` | Equality of comparisons and equivalence of achievable reading counts before and after elimination |
| `raw_gap`, `raw_distinguish` | Exact minimum in the original system and the implication for any $K$-approximation with $m=Kn$ |

Readings may be indexed by any finite type. An ordered list with repetitions can only be less economical than its distinct rows. Conversely every finite dataset can be enumerated. Thus minimum output dimension agrees with minimum dataset cardinality. The predicate comparing argmin membership is equivalent to existence of a decoder on the set of readings.

The formal proof establishes the gap for every number of clauses, every positive variable count and every simplex dimension. It does not axiomatize an NP-hardness result, use a dimension formula from the literature, or require an external solver. The paper supplies the bit-complexity reduction from 3-SAT, the geometry of bases, and the separate graph result.

## Running the check

Use the commands in the [repository README](../README.md). The Lake manifest pins Mathlib and its dependencies. The direct compiler check builds an object file with warnings treated as errors. To reuse an installed, matching Lake package cache, set `MATHLIB_PACKAGES` to its packages directory before running `check.sh`. The script verifies Mathlib's commit. Both the cache command and the compiler run through [locked.sh](locked.sh).
