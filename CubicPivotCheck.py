"""Exact endpoint compression, determinant bound and forest derivatives."""

from itertools import product

from sympy import Matrix, Rational, diag, eye, zeros

from SubstitutionCheck import check, enumerate_graph


def moments(n, edges, m):
    Z, entries = 0, []
    for labels, weight, _ in enumerate_graph(n, edges):
        part = Matrix(n, n, lambda i, j: int(labels[i] == labels[j]))
        factors = part*m + Matrix.ones(n, 1)
        for j in set(labels):
            weight *= factors[j]
        T = diag(*[1/t for t in factors])*part
        entries.append((weight, T))
        Z += weight
    mean = sum((w*T for w, T in entries), zeros(n))/Z
    return Z, mean, entries


def verify(n, edges, m, y, x):
    Z, mean, entries = moments(n, edges, m)
    Z1, mean1, _ = moments(n, edges+[(0, 1, 1)], m)
    lam = Z/(Z1-Z)
    B = Matrix.hstack(eye(n)[:, :2], y)
    C, A, N = zeros(3), zeros(3), 0
    for w, T in entries:
        G = B.T*T*B
        C += w*G
        A += w*G.adjugate()
        N += w*G.det()
    scale = A[2, 2]
    C, A, N = C/scale, A/scale, N/scale
    L = C[:2, :2].adjugate()
    D = L.det()-Z/scale
    U = -A[:2, 2]
    V = C[:2, 2]-L.adjugate()*U
    S = A[:2, :2]-N*L-U*U.T
    c = C[2, 2]-(A[:2, :2]*L.adjugate()).trace()+N*L.det()-2*V.dot(U)
    kappa = c+D*N
    W = diag(S.adjugate(), D)
    W[:2, 2], W[2, :2] = -V, -V.T
    for j in range(3):
        check(W[j, j] >= 0 and W.adjugate()[j, j] >= 0, "principal minors")
    check(kappa*kappa <= 4*W.det(), "volume bound")
    d = Matrix([1, -1])
    P = (L-lam*d*d.T).adjugate()
    xi = y+eye(n)[:, :2]*x
    observed = lam*Z1/scale*xi.dot((mean-mean1)*xi)
    expected = (x+U).dot(P*(x+U))+2*V.dot(x+U)+(P*S).trace()+kappa
    check(observed == expected, "edge coefficient")
    return kappa


if __name__ == "__main__":
    path = [(0, 2, 3), (2, 3, 1), (3, 1, 1)]
    graphs = [path, path+[(0, 3, 5), (1, 2, 2)], path+[(2, 3, 4)]]
    probes = [(1, 0), (0, 1), (1, -1), (1, 1), (2, -3)]
    for graph, (a, b), marks in product(graphs, probes, [[1, 2, 7, 7], [2, 3, 5, 1]]):
        y = Matrix([0, 0, a, b])
        k = verify(4, graph, Matrix(marks), y, Matrix([b, -a]))
        if graph == path and marks[0] == 1:
            check(k == Rational(90*a*a+366*a*b+180*b*b, 4*59**3), "path defect")
    print("Verified 30 cubic bounds and edge derivatives, including 5 path defects.")
