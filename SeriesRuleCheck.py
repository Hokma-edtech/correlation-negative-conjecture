"""Exact checks of replacing a single edge by a path."""

from itertools import product

from sympy import Rational, diag, eye

from PrecisionCheck import positive_semidefinite, precision
from SubstitutionCheck import check


def scaled(n, edges):
    D = diag(*[w for _, _, w in edges])
    return D*precision(n, edges)[1]*D


def series(n, edges, i, j, weights):
    f = 1
    s = 0
    for t in weights:
        f *= 1+Rational(1, t)
        s += Rational(1, t)
    w = 1/(f-1)
    sigma = 1/w-s
    Q = scaled(n, edges+[(i, j, w)])
    nodes = [i]+list(range(n, n+len(weights)-1))+[j]
    path = list(zip(nodes, nodes[1:], weights))
    P = scaled(n+len(weights)-1, edges+path)
    Phi = eye(P.rows)[:, :Q.rows]
    for k in range(Q.rows, P.rows):
        Phi[k, -1] = 1
    a = 1+2*sigma*Q[-1, -1]
    check(a > 0, "series denominator")
    predicted = Q-2*sigma*Q[:, -1]*Q[-1, :]/a
    check(P == Phi*predicted*Phi.T, "series formula")
    if (i, j) == (0, 1):
        merge = lambda v: max(v-1, 0)
        reduced = [(merge(u), merge(v), r) for u, v, r in edges]
        closed = [(merge(u), merge(v), r) for u, v, r in path]
        R = scaled(n-1, reduced)
        S = scaled(n+len(weights)-2, reduced+closed)
        check(S == Phi*diag(R, 1/(2*sigma))*Phi.T, "cycle after identification")
        D = diag(R, 1/(2*sigma))-predicted
        E = D[:-1, :-1]-D[:-1, -1]*D[-1, :-1]/D[-1, -1]
        check(E == R-Q[:-1, :-1], "pole path pivot")
        H = precision(n, edges+[(i, j, w)])[0]
        p = H[-1, -1]/2
        positive_semidefinite((1-p)*scaled(n, edges)+p*R-Q[:-1, :-1])


if __name__ == "__main__":
    base = [(0, 2, 2), (0, 3, 5), (1, 2, 3), (1, 3, 1)]
    graphs = [[], base, base+[(2, 3, 4), (1, 3, 6)]]
    paths = [[1, 1], [2, 5], [3, 1, 2]]
    for edges, tip, weights in product(graphs, [(2, 3), (1, 2)], paths):
        series(4, edges, *tip, weights)
    for edges, weights in product(graphs[1:], paths):
        series(4, edges, 0, 1, weights)
    print("Verified 24 exact series substitutions, including 6 pole paths.")
