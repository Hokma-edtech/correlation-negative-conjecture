"""Exact tests for the four rays and three direct activities.
The implication from the systems is conditional on the smaller tests.
"""
from fractions import Fraction as F
from itertools import combinations, product
from math import prod

from FourSegmentsCheck import PAIRS, table, kernel

if not __debug__:
    raise RuntimeError("Checks require assertions")

K = kernel()
BASE = (0, 0, 0)
CASES = (
    ([2, 4, 0], [6, 0, 4], [0, 2, 6], 4),
    ([5, 0, 1], [2, 4, 2], [6, 8, 2], 4),
    ([3, 2, 3], [2, 2, 2], [4, 4, 2], 8),
    ([0, 1, 2], [4, 0, 4], [8, 6, 0], 0),
)


def side(data, i, j):
    # Voltages 3, -1, 1, -1/2. One unit increases the sums of the
    # two pairs by 2 and 8, respectively. Rescaling preserves signs.
    X, Y, Z, w = data
    B = [3*x+y-z//2 for x, y, z in zip(X, Y, Z)]
    a = X+[(2*sum(Y)+3*w)//4+i, j]
    b = B+[i, sum(Z)+3*w+7*j]
    assert min(a+b) >= 0
    assert all(6*x-2*u+2*y-z == 0 for x, u, y, z in zip(X, B, Y, Z))
    assert 4*a[3]-4*b[3] == 2*sum(Y)+3*w
    assert b[4]-7*a[4] == sum(Z)+3*w
    den, tabs = table([x+y for x, y in zip(a, b)], Y, Z, w, a)
    assert den == 1
    U, V = ([sum(col) for col in zip(*t)] for t in tabs)
    return tuple(U[i]*V[j]-U[j]*V[i] for i, j in PAIRS)


def coefficients(data):
    grid = {(i, j): side(data, i, j) for i, j in product(range(4), repeat=2)}
    L = ((2, 0, 0), (-3, 4, -1), (1, -2, 1))
    C = {}
    for a, b in product(range(3), repeat=2):
        vals = [sum(L[a][i]*L[b][j]*grid[i, j][k]
                    for i, j in product(range(3), repeat=2)) for k in range(10)]
        assert all(v % 4 == 0 for v in vals)
        C[a, b] = tuple(v//4 for v in vals)
    for (i, j), row in grid.items():
        assert all(sum(v[k]*i**a*j**b for (a, b), v in C.items()) == x
                   for k, x in enumerate(row))
    return C


def polynomial(x, y):
    return {key: sum(d*x[i]*y[j] for i, j, d in vals) for key, vals in K.items()}


def matrix(P):
    H = [[F(0)]*4 for _ in range(4)]
    for exponent, c in P.items():
        i, j = [0]*(2-sum(exponent))+[a for a, n in enumerate(exponent, 1) for _ in range(n)]
        H[i][j] = H[j][i] = F(c, 1 if i == j else 2)
    return H


def solve(A, S):
    B = [[A[i][j] for j in S]+[F(-1)] for i in S]
    for i in range(len(S)):
        p = next((k for k in range(i, len(S)) if B[k][i]), None)
        if p is None:
            return None
        B[i], B[p] = B[p], B[i]
        B[i] = [x/B[i][i] for x in B[i]]
        for j in range(len(S)):
            if j != i:
                B[j] = [x-B[j][i]*y for x, y in zip(B[j], B[i])]
    v = [r[-1] for r in B]
    assert all(sum(A[i][j]*x for j, x in zip(S, v)) == -1 for i in S)
    return v


def check(C, D):
    polys = [polynomial(C[0, 0], D[0, 0])]
    for a in ((2, 0), (0, 2)):
        polys.extend([polynomial(C[a], D[0, 0]), polynomial(C[0, 0], D[a])])
    regular = 0
    for P in polys:
        A = matrix(P)
        for n in range(4):
            for T in combinations(range(1, 4), n):
                v = solve(A, (0,)+T)
                if v is not None:
                    regular += 1
                    assert min(v) <= 0
        for h in ((0, 0, 0), (3, 7, 5)):
            x = (1,)+h
            assert sum(A[i][j]*x[i]*x[j] for i, j in product(range(4), repeat=2)) == sum(
                c*prod(t**a for t, a in zip(h, e)) for e, c in P.items())
    # All mixed top coefficients are nonnegative at the origins.
    for a in ((2, 0), (0, 2)):
        for b in ((2, 0), (0, 2)):
            assert polynomial(C[a], D[b])[BASE] >= 0
    for a, b in (((2, 2), (0, 0)), ((0, 0), (2, 2))):
        assert polynomial(C[a], D[b])[BASE] >= 0
    return regular, [P[BASE] for P in polys]


if __name__ == "__main__":
    data = list(map(coefficients, CASES))
    for i, j in combinations(range(len(data)), 2):
        regular, vals = check(data[i], data[j])
        print("Sides", i, j, "regular systems", regular, "of 40, values at zero", vals)
    assert min(solve([[F(-1)]], (0,))) > 0
    assert solve([[F(0)]], (0,)) is None
