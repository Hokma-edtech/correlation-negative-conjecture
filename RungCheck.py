"""Exact comparison of rung variation and the interior energy matrix."""
from itertools import product
from math import prod

from sympy import Matrix, Rational as Q, SparseMatrix, diag, zeros

from CliffordCheck import generators, require
from LadderCheck import invert


def forest_sums(edges, marks):
    n = len(marks)
    total, M = 0, zeros(n)
    for used in product((False, True), repeat=len(edges)):
        labels, weight = list(range(n)), Q(1)
        for take, (i, j, w) in zip(used, edges):
            if take:
                a, b = labels[i], labels[j]
                if a == b:
                    break
                labels = [a if k == b else k for k in labels]
                weight *= w
        else:
            factors = {k: Q(1) for k in labels}
            for k, m in zip(labels, marks):
                factors[k] += m
            weight *= prod(factors.values())
            total += weight
            M += Matrix(n, n, lambda i, j:
                        weight/factors[labels[i]] if labels[i] == labels[j] else 0)
    return total, M


def check(tree, u):
    h = len(tree)+1
    d, n, v = 1 << h, 2*h, u+h
    I = SparseMatrix.eye(d)
    marks = [Q(i+2, 2*i+3) for i in range(n)]
    edges = tree+[(i+h, j+h) for i, j in tree]+[(i, i+h) for i in range(h)]
    theta = [Q(k+1, k+3) if e != (u, v) else 0 for k, e in enumerate(edges)]
    # Tree edges are listed in parent-first order.
    cov = zeros(h)
    cov[0, 0] = 1
    for k, (i, j) in enumerate(tree):
        for a in range(h):
            cov[j, a] = cov[a, j] = cov[i, a]*theta[k]*theta[k+h-1]
        cov[j, j] = 1
    gram = Matrix(h, h, lambda i, j:
                  1 if i == j else theta[i-h]*theta[j-h]*cov[i, j])
    blocks = generators(gram)
    D = [[int(i == j)*I for j in range(n)] for i in range(n)]
    weights = []
    for (i, j), t in zip(edges, theta):
        if t:
            w = t*t/(1-t*t)
            weights.append((i, j, w))
            D[i][i] += w*I
            D[j][j] += w*I
            D[i][j] = D[j][i] = -w/t*(blocks[i] if j == i+h else I)
    U = invert(D)
    for i in range(n):
        D[i][i] += marks[i]*I
    G = invert(D)
    Q0 = blocks[u]
    pair = [(u, v), (v, u)]
    B = {(a, b): U[a][b]-G[a][b] for a in (u, v) for b in (u, v)}
    scales = []
    for a, b in pair:
        for c in (u, v):
            comp = sum((Q0*B[b, i]*Q0*B[j, c] for i, j in pair),
                       SparseMatrix.zeros(d))
            if a == c:
                scales.append(comp[0, 0])
                require(comp == scales[-1]*I, "compression diagonal")
            else:
                require(comp == 0*I, "compression off diagonal")
    require(scales[0] == scales[1] and scales[0] > 0, "common square")
    def variation(X, i, j):
        return -X[i][u]*Q0*X[v][j]-X[i][v]*Q0*X[u][j]

    z0, m0 = forest_sums(weights, marks)
    z1, m1 = forest_sums(weights+[(u, v, 1)], marks)
    T = (m1*z0-m0*z1)/(z0*z0)
    for i, j in product(range(n), repeat=2):
        Y = sum((G[i][a]*Q0*B[b, c]*Q0*G[f][j] for a, b in pair for c, f in pair),
                SparseMatrix.zeros(d))
        require((variation(U, j, i)*variation(G, i, j)-U[j][i]*Y).trace()
                == d*T[i, j], "rung derivative")
    energy = -T-diag(*(T[i, i]/marks[i] for i in range(n)))
    require(energy*Matrix(marks) == zeros(n, 1), "kernel")
    require(energy.is_positive_semidefinite, "energy")


if __name__ == "__main__":
    trees = [[], [(0, 1)], [(0, 1), (1, 2)],
             [(0, 1), (1, 2), (2, 3)], [(0, 1), (0, 2), (0, 3)]]
    cases = [(tree, u) for tree in trees for u in range(len(tree)+1)]
    for tree, u in cases:
        check(tree, u)
    print(f"Verified all {len(cases)} rung choices on {len(trees)} two-layer trees.")
    print("Compression squares, forest derivatives, energy kernels and positivity agree exactly.")
