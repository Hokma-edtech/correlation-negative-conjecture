"""Exact checks of the split matrix using independent forest sums."""

from itertools import combinations, product
from math import prod

from sympy import Matrix, Rational, diag, zeros


def data(n, edges, m, z):
    # First three coefficients of the partition function and the numerator
    # for N in the direction z. W is its mixed matrix derivative.
    Z = [0, 0, 0]
    U = [zeros(n) for _ in range(3)]
    W = zeros(n)
    Y = diag(*z)
    for bits in product((0, 1), repeat=len(edges)):
        label = list(range(n))
        weight = 1
        for take, (i, j, w) in zip(bits, edges):
            if take:
                a, b = label[i], label[j]
                if a == b:
                    break
                label = [a if x == b else x for x in label]
                weight *= w
        else:
            sizes = [1] * n
            for i, c in enumerate(label):
                sizes[c] += m[i]
            mass = weight * prod(sizes)
            G = Matrix(n, n, lambda i, j: Rational(int(label[i] == label[j]), sizes[label[i]]))
            T = G * Y
            a = T.trace()
            b = (a**2 - (T * T).trace()) / 2
            Z[0] += mass
            Z[1] += mass * a
            Z[2] += mass * b
            U[0] += mass * G
            U[1] += mass * (a * G - T * G)
            U[2] += mass * (b * G - a * T * G + T * T * G)
            w = G * z
            W += mass * ((z.dot(w)) * G - w * w.T)
    N = U[0] / Z[0]
    D = (U[1] - Z[1] * N) / Z[0]
    E = (U[2] - Z[1] * D - Z[2] * N) / Z[0]
    v = N * z
    K = z.dot(v) * N - W / Z[0]
    return N, D, E, K - v * v.T


def verify(n, edges, m):
    rows = 0
    for i, j in combinations(range(n), 2):
        z = zeros(n, 1)
        x, y = i + 1, -(j + 2)
        z[i], z[j] = x, y
        N, D, E, C = data(n, edges, m, z)
        a, b, c = N[i, i], N[j, j], N[i, j]
        # The mixed mark derivative comes from the diagonal response.
        w = (-D[i, i] - x * a**2) / y
        assert a * b >= w >= c**2
        lhs = z.dot(N * z) * z.dot(E * z) - z.dot(D * z)**2
        rhs = (a * b - w) * x**2 * y**2 * (
            ((a - c) * x - (b - c) * y)**2 + (w - c**2) * (x + y)**2)
        assert lhs == rhs
        rows += 1
    tests = [Matrix([(-1)**i * (i + 1) for i in range(n)]), z]
    for z in tests:
        N, D, E, C = data(n, edges, m, z)
        for t in [-3, 0, Rational(2, 5)]:
            B = E + 2 * t * D + t**2 * N - C
            assert C * z == zeros(n, 1)
            assert z.dot(B * z) >= 0
            assert B.diagonal().T + B * m == (N * z).applyfunc(lambda a: (a - t)**2)
    return rows


if __name__ == '__main__':
    graphs = [
        (2, [(0, 1, 3)]),
        (3, [(0, 1, 2), (1, 2, 1)]),
        (3, [(0, 1, 4), (0, 2, 2), (1, 2, 3)]),
        (4, [(i, j, 1 + (i + j) % 3) for i, j in combinations(range(4), 2)]),
        (5, [(i, j, 1 + i * j) for i in range(2) for j in range(2, 5)]),
    ]
    count = sum(verify(n, edges, Matrix(range(1, n + 1))) for n, edges in graphs)
    print(f"{len(graphs)} graphs, {count} two-coordinate squares, "
          f"{6 * len(graphs)} directional signs and row identities checked exactly.")
