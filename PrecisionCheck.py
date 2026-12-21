"""Exact checks of the inverse formula, contraction and marked-edge residual."""

from itertools import product

from sympy import Matrix, Rational, diag, eye, zeros

from SubstitutionCheck import check, enumerate_graph, stats


def precision(n, edges):
    m = len(edges)
    C, A, total = zeros(n+m), zeros(m), 0
    for labels, wt, bits in enumerate_graph(n, edges):
        total += wt
        active = list(range(n)) + [n+j for j in range(m) if bits[j]]
        groups = labels + [labels[i] for i, _, _ in edges]
        for i in active:
            for j in active:
                if groups[i] == groups[j]:
                    C[i, j] += wt
        for g, (i, j, _) in enumerate(edges):
            if bits[g]:
                C[n+g, n+g] += wt
            elif labels[i] == labels[j]:
                A[g, g] += wt
                for k in range(m):
                    if bits[k] and groups[n+k] == labels[i]:
                        A[g, k] += wt
    C, A = C/total, A/total
    R = A*C[n:, n:].inv()
    L, B, D = zeros(n), zeros(n, m), eye(m)
    for g, (i, j, w) in enumerate(edges):
        v = eye(n)[:, i] - eye(n)[:, j]
        L += w*v*v.T
        B[i, g] = B[j, g] = 1
        D[g, g] += Rational(1, 2*w)
    check(R == R.T, "symmetry")
    check(C.inv() == Matrix.vstack(
        Matrix.hstack(eye(n)+L/2, -B/2),
        Matrix.hstack(-B.T/2, D+R)), "precision formula")
    return C, R


def positive_semidefinite(M):
    # A symmetric matrix with a zero pivot must have a zero row there.
    for _ in range(M.rows):
        d = M[0, 0]
        check(d >= 0, "pivot sign")
        if d == 0:
            check(M[0, :] == zeros(1, M.cols), "zero pivot")
            M = M[1:, 1:]
        else:
            M = M[1:, 1:] - M[1:, :1]*M[:1, 1:]/d


def subdivision(n, edges, F):
    m = len(edges)
    paths = []
    change = eye(n+m)
    for g, (c, d, w) in enumerate(edges):
        k = n+g
        u, v = 2*w, 1+2*w
        paths += [(c, k, u), (k, d, v)]
        change[c, k] = Rational(u, 1+u+v)
        change[d, k] = Rational(v, 1+u+v)
        change[k, k] = Rational(1, 1+u+v)
    check(stats(n+m, paths, 0, 1)[0] == change.T*F*change, "subdivision")


def verify(n, edges, test_subdivision):
    # The two poles are 0,1. Their identification maps i to max(0,i-1).
    m = len(edges)
    merge = lambda i: max(0, i-1)
    reduced = [(merge(i), merge(j), w) for i, j, w in edges]
    C, R = precision(n, edges)
    H, S = precision(n-1, reduced)
    P = zeros(n+m, n+m-1)
    for i in range(n+m):
        P[i, merge(i)] = 1
    J = S-R
    v = C[:, 0]
    beta = P*H[:, 0]-v
    F = C-P*H*P.T+v*beta.T+beta*v.T
    T = P-v*eye(H.rows)[0, :]
    inv = C.inv()
    check(H.inv()-T.T*inv*T == diag(zeros(n-1), J), "contraction")
    positive_semidefinite(J)
    positive_semidefinite(F)
    # Verify both Schur complements for all directions at once.
    Y = H*T.T
    Z = C-v*v.T-T*Y
    check(F == Z.T*inv*Z+Y[n-1:, :].T*J*Y[n-1:, :], "completion")
    i, j = 2, 3
    x = v[j]*eye(C.rows)[:, i]-v[i]*eye(C.rows)[:, j]
    y = H*P.T*x
    r = C*x-T*y
    masses = [0, 0, 0, 0]
    for labels, wt, bits in enumerate_graph(n, [(i, j, 1), (0, 1, 1)] + edges):
        masses[bits[0]+2*bits[1]] += wt
    N, A, B, U = masses
    expected = 2*v[i]*v[j]*(A*B-N*U)/(N*N*(1-C[0, 1]))
    check(expected == (r.T*inv*r+y[n-1:, :].T*J*y[n-1:, :])[0], "edge residual")
    if test_subdivision:
        subdivision(n, edges, F)


if __name__ == "__main__":
    base = [(0, 2), (0, 3), (2, 1), (3, 1)]
    patterns = [
        [(0, 2), (2, 3), (3, 1)],
        base,
        base+[(0, 2)],
        base+[(2, 4), (4, 3)],
        base+[(0, 4), (4, 1), (2, 4), (4, 3)],
        base+[(0, 4), (4, 1), (0, 5), (5, 1), (4, 5)],
    ]
    for seed, graph in product(range(2), patterns):
        edges = [(i, j, 1+(k*k+seed*k+seed) % 5)
                 for k, (i, j) in enumerate(graph)]
        verify(1+max(max(g) for g in graph), edges, len(edges) <= 5)
    print("Verified 24 precision matrices, 12 contractions and 12 forest residuals.")
    print("Verified 6 extended forms against full path subdivisions.")
