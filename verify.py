"""Exact checks. Rows are sweeps, columns are hiding sites."""
from fractions import Fraction as F
from itertools import combinations, product
from math import ceil, gcd, lcm


def matrix(p, k):
    n = len(p)
    return [[q if (i-j) % n < k else F(0) for i, q in enumerate(p)]
            for j in range(n)]


def solve(A):
    """Bland simplex on max sum y, A y <= 1. Read both strategies."""
    n = len(A)
    T = [r + [F(i == j) for j in range(n)] + [F(1)] for i, r in enumerate(A)]
    T.append([F(-1)]*n + [F(0)]*(n+1))
    basis = list(range(n, 2*n))
    while any(t < 0 for t in T[-1][:-1]):
        j = next(j for j, t in enumerate(T[-1][:-1]) if t < 0)
        i = min((i for i in range(n) if T[i][j] > 0),
                key=lambda i: (T[i][-1]/T[i][j], basis[i]))
        basis[i] = j
        T[i] = [t/T[i][j] for t in T[i]]
        for h in range(n+1):
            if h != i and T[h][j]:
                T[h] = [a-T[h][j]*b for a, b in zip(T[h], T[i])]
    v = 1/T[-1][-1]
    x = [t*v for t in T[-1][n:-1]]
    y = [F(0)]*(2*n)
    for i, j in enumerate(basis):
        y[j] = T[i][-1]*v
    y = y[:n]
    assert min(x+y) >= 0 and sum(x) == sum(y) == 1
    assert max(sum(a*t for a, t in zip(row, y)) for row in A) == v
    assert min(sum(a*t for a, t in zip(col, x)) for col in zip(*A)) == v
    return v, y


def brute(A, m):
    n = len(A)
    cols = [[(j, a) for j, a in enumerate(col) if a] for col in zip(*A)]
    best = F(0)
    for bars in combinations(range(m+n-1), n-1):
        x = [b-a-1 for a, b in zip((-1,)+bars, bars+(m+n-1,))]
        for col in cols:
            t = sum(x[j]*a for j, a in col)
            if t <= best:
                break
            low = t if col is cols[0] else min(t, low)
        else:
            best = low
    return best/m


def circuits(n, k):
    # Boundary j starts a block of k starts covering target j+k-1.
    def visit(r, j, seen, sites, w):
        for step, add in ((1, ()), (k, ((j+k-1) % n,))):
            t = (j+step) % n
            z = w + (j+step)//n
            if t == r and sites+add:
                yield sites+add, z
            elif t > r and t not in seen:
                yield from visit(r, t, seen | {t}, sites+add, z)
    for r in range(n):
        yield from visit(r, r, {r}, (), 0)


def predicted(p, m, cycles, v):
    def ok(t):
        return all(sum(ceil(t/p[i]) for i in s) <= m*w for s, w in cycles)
    # The optimum is a breakpoint within one unit of m*v.
    return max(t for q in p for j in range(max(0, ceil((m*v-1)/q)), int(m*v/q)+1)
               if ok(t := q*j))/m


def check(p, k, limit, *, extended=False):
    n = len(p)
    A = matrix(p, k)
    v, y = solve(A)
    cycles = list(circuits(n, k))
    assert v == min(w/sum(1/p[i] for i in s) for s, w in cycles)
    b = [v/q for q in p]
    tight, T = set(), 1
    for s, w in cycles:
        slack = w-sum(b[i] for i in s)
        if slack:
            T = max(T, ceil(len(s)/slack))
        else:
            tight.update(s)
            H = sum(1/p[i] for i in s)
            assert max(sum(row[i]/p[i] for i in s)/H for row in A) == v
    assert all(not t or i in tight for i, t in enumerate(y))
    D = lcm(*(b[i].denominator for i in tight))
    if extended:
        assert T > 8 and limit >= T+2*D-1
    losses = {}
    for m in range(1, limit+1):
        z = brute(A, m)
        losses[m] = m*(v-z)
        if m >= T+D:
            assert losses[m] == losses[m-D]
        assert z == predicted(p, m, cycles, v)
        assert 0 <= m*(v-z) <= F(n-1, n)*max(p)
        assert z != v or m % D == 0
        if m >= T:
            assert (z == v) == (m % D == 0)
        if len(set(p)) == 1:
            assert z == p[0]*F(m*k//n, m)
            if k == n-1 and m % n == 1:
                assert m*(v-z) == F(n-1, n)*max(p)
    if extended:
        assert {losses[t] == 0 for t in range(T, T+D)} == {False, True}
        print(f"brute n={n} k={k} T={T} D={D} M=1..{limit} shifts={limit-T-D+1}")
    for m in (T, T+1, T+2, D*ceil(F(T, D))):
        delta = m*(v-predicted(p, m, cycles, v))
        assert delta == (m+D)*(v-predicted(p, m+D, cycles, v))
        assert (delta == 0) == (m % D == 0)
    return v, D


def run():
    games = budgets = pairs = witnesses = 0
    for n in range(3, 7):
        for k in range(1, n):
            for p in ([F(1)]*n, [F(2, 3)]*n, [F(1, 2)]+[F(1)]*(n-1),
                      [F(2+i % 3, 4) for i in range(n)]):
                # Two complete periods starting at T for heterogeneous sweeps.
                limit = 8
                if k == 2 and p[:3] == [F(1, 2), F(3, 4), F(1)]:
                    limit = {3: 38, 4: 29}.get(n, 8)
                check(p, k, limit, extended=limit > 8)
                games += 1
                budgets += limit
    for a, b in product(range(2, 7), range(3, 9)):
        if a >= b or gcd(a, b) != 1:
            continue
        v = pow(a, -1, b)
        u = (a*v-1)//b
        c = min(F(u, a), 1-F(v, b))
        p = [c/(1-F(v, b)), c/F(u, a), c]
        gap = a*b-a-b
        limit = gap+a+1
        assert check(p, 2, limit) == (c, 1)
        A = matrix(p, 2)
        holes = []
        for m in range(1, limit+1):
            hit = any((m-a*i) % b == 0 for i in range(m//a+1))
            assert (predicted(p, m, list(circuits(3, 2)), c) == c) == hit
            if not hit:
                holes.append(m)
        assert max(holes) == gap
        if (a, b) == (3, 5):
            assert holes == [1, 2, 4, 7]
            print("triangle", p, "value", c, "holes", holes)
            for m in (3, 4, 5, 6, 7, 8):
                print("M", m, "guarantee", brute(A, m))
        budgets += limit
        pairs += 1
        witnesses += 1
    print("PASS", games+pairs, "LP games,", budgets, "exhaustive ticket optima,",
          pairs, "coprime pairs,", witnesses, "last gaps")


if __name__ == "__main__":
    run()
