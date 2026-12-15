# Exact checks of reachable vertices

Run `python3 verification/verify.py` from the repository root with the wheel pinned in [requirements.txt](requirements.txt). The reference [output](verify.log) is deterministic. No floating-point LP solver is used.

## Clause instances

For each test size the code enumerates all column subsets of size equal to the number of equations. Rational Gauss–Jordan elimination produces the feasible basis solutions and their transformed columns. An assertion rejects every degenerate feasible basis. The code tests reachability of each vertex by conjoining the raw prior with all its reduced-cost inequalities

$$
c_j-c_B^\top A_B^{-1}A_j\ge0 \qquad (j\notin B).
$$

Z3 decides these systems in quantifier-free linear real arithmetic, including strict inequalities. Each positive answer is independently evaluated using Python fractions against every vertex. A separate Boolean truth table predicts the entire set of reachable vertices. For a vertex with $s=0$, optimality requires $h_j\le H(a)$ for its active $j$. The rounding proof forces every literal coefficient away from zero, and the vertex therefore encodes a satisfying sign vector. Conversely the tie cost for that vector reaches the vertex. All vertices with $s=1$ are reachable at the center.

| Variables | Extra coordinates | Cases |
| --- | --- | --- |
| 1 | 4 | All subfamilies of the two tripled literals |
| 2 | 3 | All subfamilies of four signed padded clauses, plus a tautology and a contradiction |
| 3 | 2 | All 256 subfamilies of the eight sign patterns on three distinct variables |
| 2 | 9 | Empty formula, contradiction, and a unique assignment |

These checks include all the indicated subfamilies. They do not enumerate all syntactically possible formulas.

## Cube instances

The second check takes a single edge, a two-edge path, a triangle, a four-cycle and the complete graph on four vertices. It tests every threshold from one to the edge count. Each lifted variable is evaluated directly from the equations. For candidate vertex $v$, the solver uses a scalar $b$ with $b\le c^\top u$ for every vertex $u$ and $b=c^\top v$. The comparison uses all original cost coordinates and no formula for the effective coefficients. The maximum cut size is computed by enumerating signs independently.

Both checks calculate the affine rank by rational elimination on differences of the reachable vertices. The universal proof is in the paper.
