"""Exact checks of the path trace and the marked resolvent on two-layer trees."""
from itertools import product

from sympy import Matrix, Rational as Q, SparseMatrix

from CliffordCheck import enumerate_forests, generators, require


def invert(blocks):
    """Gauss-Jordan with scalar pivots. Check every pivot exactly."""
    n, d = len(blocks), blocks[0][0].rows
    I = SparseMatrix.eye(d)
    rows = [row+[int(i == j)*I for j in range(n)] for i, row in enumerate(blocks)]
    for k in range(n):
        pivot = rows[k][k][0, 0]
        require(pivot > 0 and rows[k][k] == pivot*I, "scalar pivot")
        rows[k] = [block/pivot for block in rows[k]]
        for i in range(n):
            if i != k and rows[i][k].nnz():
                a = rows[i][k]
                rows[i] = [b-a*c for b, c in zip(rows[i], rows[k])]
    return [row[n:] for row in rows]


def check(tree):
    h = len(tree)+1
    n, d = 2*h, 1 << h
    I = SparseMatrix.eye(d)
    edges = tree+[(a+h, b+h) for a, b in tree]+[(i, i+h) for i in range(h)]
    theta, adj = {}, [[] for _ in range(n)]
    forest_edges = []
    for k, (a, b) in enumerate(edges):
        t = Q(k+2, k+5)
        theta[a, b] = theta[b, a] = t
        adj[a].append(b)
        adj[b].append(a)
        forest_edges.append((a, b, t*t/(1-t*t)))

    def cov(i, j):
        if i == j:
            return 1
        pending = [(i, -1, theta[i, i+h]*theta[j, j+h])]
        while pending:
            a, parent, value = pending.pop()
            if a == j:
                return value
            for b in adj[a]:
                if b < h and b != parent:
                    pending.append((b, a, value*theta[a, b]*theta[a+h, b+h]))
        raise ValueError("disconnected tree")

    Qs = generators(Matrix(h, h, cov))
    phase = {}
    D = [[int(i == j)*I for j in range(n)] for i in range(n)]
    for i, j, w in forest_edges:
        phase[i, j] = phase[j, i] = Qs[i] if j == i+h else I
        D[i][i] += w*I
        D[j][j] += w*I
        D[i][j] = D[j][i] = -w/theta[i, j]*phase[i, j]
    U = invert(D)
    marks = [Q(2*i+1, i+4) for i in range(n)]
    for i in range(n):
        require(U[i][i] == I, "zero-mark diagonal")
        D[i][i] += marks[i]*I
    G = invert(D)

    def walk(start, path, parameter, transport):
        i = path[-1]
        require((U[i][start]*transport).trace() == d*parameter, "path trace")
        total = 1
        for j in adj[i]:
            if j not in path:
                total += walk(start, path+[j], parameter*theta[i, j], transport*phase[i, j])
        return total

    paths = sum(walk(i, [i], Q(1), I) for i in range(n))
    N, K, L = enumerate_forests(forest_edges, marks)
    for i, j in product(range(n), repeat=2):
        require((U[j][i]*G[i][j]).trace() == d*N[i, j], "M")
        for b in range(n):
            V = G[i][b]*G[b][j]
            require((U[j][i]*V).trace() == d*K[b][i, j], "K")
            require((G[j][i]*V).trace() == d*L[b][i, j], "L")
    return paths, n


if __name__ == "__main__":
    cases = [[], [(0, 1)], [(0, 1), (1, 2)],
             [(0, 1), (1, 2), (2, 3)], [(0, 1), (0, 2), (0, 3)]]
    counts = [check(tree) for tree in cases]
    print(f"Verified scalar pivots and {sum(c[0] for c in counts)} directed paths, including trivial paths.")
    print(f"Verified marked matrices and derivatives at all {sum(c[1] for c in counts)} roots in {len(cases)} two-layer trees.")
