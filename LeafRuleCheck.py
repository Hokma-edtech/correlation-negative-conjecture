"""Exact verification of the leaf pullback and its scalar identity."""

from itertools import product

from sympy import diag, eye, factor, symbols, zeros

from PrecisionCheck import positive_semidefinite, precision
from SubstitutionCheck import check


def algebra():
    c, A, B, U, p, z, C, D = symbols("c A B U p z C D")
    r = p*(1-c)/(1-p*c)
    v, u = p*(A+z), (1-r)*B+r*(U+z)
    L = C+2*p*z*A+2*p*z*z
    R = (1-r)*C+r*(D+2*z*U+2*z*z)
    t = (1-p)*(A+z)/(1-c)
    block = C-D+2*A*(U-A)+2*t*((1-2*c)*A+B-(1-c)*U)+2*t*t*c*(1-c)
    check(factor(L-R+2*v*(u-v)-r*block) == 0, "leaf identity")


def pinned(C, D, P, i, s=0):
    v = C[:, i]
    beta = P*D[:, s]-v
    return C-P*D*P.T+v*beta.T+beta*v.T


def verify(n, edges, w):
    merge = lambda v: max(v-1, 0)
    reduced, keep = [], []
    m = len(edges)
    for k, (i, j, u) in enumerate(edges):
        if merge(i) != merge(j):
            reduced.append((merge(i), merge(j), u))
            keep.append(k)
    C, Q = precision(n, edges)
    D, R = precision(n-1, reduced)
    E, S = precision(n+1, edges+[(n, 0, w)])
    H, T = precision(n, edges+[(0, 1, w)])
    P = zeros(C.rows, D.rows)
    for i in range(n):
        P[i, merge(i)] = 1
    for k, j in enumerate(keep):
        P[n+j, n-1+k] = 1
    P0 = zeros(E.rows, H.rows)
    P0[:n, :n] = eye(n)
    P0[n, 1] = 1
    P0[n+1:, n:] = eye(m+1)
    U = P0[:, :-1].T
    U[1, n] = 0
    c, p, r = C[0, 1], E[-1, -1]/2, H[-1, -1]/2
    U[1, :] += (1-p)/(1-c)*(C[0, :]*U+eye(E.rows)[-1, :])
    check(pinned(E, H, P0, n, 1) == r*U.T*pinned(C, D, P, 0)*U, "leaf pullback")
    check(S == diag(Q, 0), "bridge")
    positive_semidefinite(T-S)
    positive_semidefinite(R-Q.extract(keep, keep))


if __name__ == "__main__":
    algebra()
    base = [(0, 2, 2), (0, 3, 5), (1, 2, 3), (1, 3, 1)]
    graphs = [base[:2], base, base+[(2, 3, 4)]]
    for graph, k, w in product(graphs, range(3), [1, 5]):
        verify(4, graph+[(0, 1, 1+j) for j in range(k)], w)
    print("Verified the symbolic identity and 18 exact leaf pullbacks.")
