"""Exact, finite cross-checks. Run with the pinned z3-solver wheel."""
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb

import z3 as z

if not __debug__:
    raise RuntimeError("Assertions are required")


def reduce_rows(matrix, cols):
    a = [list(map(Q, row)) for row in matrix]
    pivots = []
    for j in range(cols):
        r = len(pivots)
        k = next((i for i in range(r, len(a)) if a[i][j]), None)
        if k is None:
            continue
        a[r], a[k] = a[k], a[r]
        a[r] = [x / a[r][j] for x in a[r]]
        for i in range(len(a)):
            if i != r and a[i][j]:
                a[i] = [x - a[i][j] * y for x, y in zip(a[i], a[r])]
        pivots.append(j)
    return a, pivots


def affine_rank(vs):
    a = [tuple(x - y for x, y in zip(v, vs[0])) for v in vs[1:]]
    return len(reduce_rows(a, len(vs[0]))[1])


def system(n, m):
    # Variables p, q, t, s in this order.
    d = 2*n + m + 1
    A = [[int(j in (i, n+i, d-1)) for j in range(d)] for i in range(n)]
    A.append([int(j >= 2*n) for j in range(d)])
    return A, [2]*n + [1]


def enumerate_bases(n, m):
    A, b = system(n, m)
    d, r = len(A[0]), len(b)
    bases = {}
    count = 0
    for B in combinations(range(d), r):
        count += 1
        aug = [[row[j] for j in B] + row + [bi] for row, bi in zip(A, b)]
        T, pivots = reduce_rows(aug, r)
        if len(pivots) < r or any(row[-1] < 0 for row in T):
            continue
        assert all(row[-1] > 0 for row in T)
        x = [Q(0)] * d
        for i, j in enumerate(B):
            x[j] = T[i][-1]
        assert all(sum(a*v for a, v in zip(row, x)) == y for row, y in zip(A, b))
        assert tuple(x) not in bases
        bases[tuple(x)] = (B, [row[r:-1] for row in T])
    assert count == comb(d, r)
    assert len(bases) == 2**n * (m+1)
    assert affine_rank(list(bases)) == n + m
    return bases


def sgn(lit):
    return 1 if lit > 0 else -1


def assignments(n, F):
    return {x for x in product([-1, 1], repeat=n)
            if all(any(x[abs(l)-1] == sgn(l) for l in C) for C in F)}


def dot(c, v):
    return sum(x*y for x, y in zip(c, v))


def prior(n, m, c, F):
    a = [(c[i]-c[i+n])/2 for i in range(n)]
    b = [(c[i]+c[i+n])/2 for i in range(n)]
    h = [c[2*n+j] - c[-1] + sum(b) for j in range(m)]
    cond = [f for u in a + b + [c[-1]] for f in (-1 < u, u < 1)]
    cond += [f for v in h for f in (n-Q(1, 2) < v, v < n)]
    cond += [sum(sgn(l)*a[abs(l)-1] for l in C) > -Q(3, 2) for C in F]
    return cond


def witness(n, m, c, F, vertices, vertex):
    assert all(prior(n, m, c, F))
    value = dot(c, vertex)
    assert all(value <= dot(c, v) for v in vertices)


def check_family(n, m, formulas):
    d = 2*n + m + 1
    bases = enumerate_bases(n, m)
    c = z.Reals(" ".join("c%d" % j for j in range(d)))
    sat = checked = hit = 0
    # Test the original standard-form LP's reduced costs. Solver constraints
    # are all linear over the reals, including strict prior inequalities.
    solver = z.SolverFor("QF_LRA")
    solver.add(*prior(n, m, c, ()))
    cones = {}
    for x, (B, T) in bases.items():
        cones[x] = [c[j] >= sum(c[col]*T[i][j] for i, col in enumerate(B))
                    for j in range(d) if j not in B]
    for F in formulas:
        good = assignments(n, F)
        sat += bool(good)
        solver.push()
        solver.add(*prior(n, m, c, F))
        reachable = []
        for x in bases:
            solver.push()
            solver.add(*cones[x])
            status = solver.check()
            assert status in (z.sat, z.unsat)
            checked += 1
            if status == z.sat:
                hit += 1
                reachable.append(x)
                model = solver.model()
                raw = [model.eval(y, model_completion=True).as_fraction() for y in c]
                witness(n, m, raw, F, bases, x)
            solver.pop()
            signs = tuple(1 if x[i+n] else -1 for i in range(n))
            assert (status == z.sat) == (x[-1] == 1 or signs in good)
        solver.pop()
        assert affine_rank(reachable) == (n+m if good else n)
        # Explicitly check all the vertices tied at the two costs in the proof.
        level = n-Q(1, 4)
        center = [Q(0)]*(2*n) + [level]*m + [Q(0)]
        face = [x for x in bases if dot(center, x) == 0]
        assert all(prior(n, m, center, F)) and len(face) == 2**n
        if good:
            a = [s*level/n for s in min(good)]
            tie = a + [-v for v in a] + [level]*m + [Q(0)]
            assert all(prior(n, m, tie, F))
            values = [dot(tie, x) for x in bases]
            assert min(values) == -level and values.count(-level) == m+1
    print(f"n={n} m={m} bases={comb(d, n+1)} vertices={len(bases)} "
          f"formulas={len(formulas)} sat={sat} unsat={len(formulas)-sat} "
          f"cone_checks={checked} reachable={hit}")


def powerset(xs):
    return [tuple(x for x, active in zip(xs, flags) if active)
            for flags in product([False, True], repeat=len(xs))]


def cube_checks():
    """Second reduction. Test the full lifted objective on every vertex."""
    count = queries = yes = 0
    m = 2
    for vertices, edges in [
        (2, [(0, 1)]),
        (3, [(0, 1), (1, 2)]),
        (3, [(0, 1), (1, 2), (2, 0)]),
        (4, [(0, 1), (1, 2), (2, 3), (3, 0)]),
        (4, list(combinations(range(4), 2))),
    ]:
        n = len(edges)
        M = 2*n+3
        d = 2*n+m+1+vertices

        def lift(x):
            net = [Q(2*n + 1)] * vertices
            for i, (u, v) in enumerate(edges):
                net[u] += x[i] - x[n+i]
                net[v] -= x[i] - x[n+i]
            assert min(net) > 0
            return x + tuple(M*w for w in net)

        vs = [lift(x) for x in enumerate_bases(n, m)]
        assert all(sum(u > 0 for u in x) == n+1+vertices for x in vs)
        assert affine_rank(vs) == n+m
        r, signs = max((sum(b[u] != b[v] for u, v in edges), b)
                       for b in product([-1, 1], repeat=vertices))
        c = z.Reals(" ".join("w%d" % j for j in range(d)))
        costs = [dot(c, x) for x in vs]
        # Introduce a common lower bound. Equality for a given vertex
        # certifies its optimality without any eliminated cost variables.
        opt = z.Real("bound")
        solver = z.SolverFor("QF_LRA")
        solver.add(*[opt <= y for y in costs])
        for k in range(1, n+1):
            T = M*(2*k-1)
            center = [Q(0)]*(2*n) + [Q(T)]*m + [Q(0)]*(vertices+1)
            count += 1
            if r >= k:
                yes += 1
                tie = center[:-vertices] + [Q(2*k-1, 2*r)*s for s in signs]
                assert all(abs(a-b) < 1 for a, b in zip(tie, center))
                vals = [dot(tie, x) for x in vs]
                assert {x[2*n:2*n+m+1] for x, y in zip(vs, vals)
                        if y == min(vals)} == {x[2*n:2*n+m+1] for x in vs}
            solver.push()
            for ci, mu in zip(c, center):
                solver.add(mu-1 < ci, ci < mu+1)
            reached = []
            for x, value in zip(vs, costs):
                queries += 1
                solver.push()
                solver.add(value == opt)
                status = solver.check()
                assert status in (z.sat, z.unsat)
                if status == z.sat:
                    reached.append(x)
                    model = solver.model()
                    raw = [model.eval(u).as_fraction() for u in c]
                    assert all(abs(a-b) < 1 for a, b in zip(raw, center))
                    assert dot(raw, x) == min(dot(raw, v) for v in vs)
                solver.pop()
            solver.pop()
            assert affine_rank(reached) == n + m*(r >= k)
    print(f"cube: thresholds={count} yes={yes} no={count-yes} vertex_checks={queries}")
    print("PASS  cube priors, positive lifted variables, ties and affine ranks")


def main():
    print("Z3", z.get_version_string(), "QF_LRA / Fraction")
    check_family(1, 4, powerset([(1,)*3, (-1,)*3]))
    clauses = [(a, b, b) for a in (1, -1) for b in (2, -2)]
    check_family(2, 3, powerset(clauses) + [((1, -1, 2),), ((1, 1, 1), (-1,)*3)])
    triples = list(product((1, -1), (2, -2), (3, -3)))
    check_family(3, 2, powerset(triples))
    # A larger multiplicative gap and a formula with no distinct literals.
    check_family(2, 9, [(), ((1,)*3, (-1,)*3), ((2,)*3, (-1,)*3)])
    print("PASS  nondegeneracy, full optimizer ties, raw-cost reachability, affine ranks")
    cube_checks()


if __name__ == "__main__":
    main()
