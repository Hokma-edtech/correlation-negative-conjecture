"""Exact tests of parallel splitting, including the marked-edge criterion."""

from itertools import product

from sympy import Rational, eye

from PrecisionCheck import precision
from SubstitutionCheck import check, enumerate_graph


def split(n, background, i, j, x, y):
    w = x+y
    a, b = Rational(x, w), Rational(y, w)
    merged = background+[(i, j, w)]
    pair = background+[(i, j, x), (i, j, y)]
    C, R = precision(n, merged)
    _, S = precision(n, pair)
    p = C[-1, -1]/2
    E = eye(len(pair))
    M = E[:-1, :]
    M[-1, -1] = 1
    v, t = E[:, -2], E[:, -1]
    u = b*v-a*t
    J = (1/p-Rational(1, w))*u*u.T/(2*a*b)
    check(S == M.T*R*M+v*t.T+t*v.T+J, "parallel split")
    return ((v-t).T*S*(v-t))[0]


def verify(n, background, h, x, y):
    i, j = h
    collapse = lambda v: max(0, v-1)
    reduced = [(collapse(u), collapse(v), w) for u, v, w in background]
    z = split(n, background, i, j, x, y)
    t = split(n-1, reduced, collapse(i), collapse(j), x, y)
    masses = [0]*4
    for _, wt, bits in enumerate_graph(n, [(i, j, 1), (0, 1, 1)]+background):
        masses[bits[0]+2*bits[1]] += wt
    N, A, B, U = masses
    check(2*A*U*x*y*(t-z) == (x+y)*(A*B-N*U), "Rayleigh difference")


if __name__ == "__main__":
    diamond = [(0, 2, 2), (0, 3, 5), (1, 2, 3), (1, 3, 1)]
    graphs = [[], diamond, diamond+[(2, 3, 4), (1, 3, 6)]]
    for graph, h, weights in product(graphs, [(2, 3), (1, 2)], [(1, 1), (2, 5)]):
        verify(4, graph, h, *weights)
    print("Verified 24 exact parallel splits and 12 marked-edge differences.")
