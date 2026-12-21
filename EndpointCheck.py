"""Verify the endpoint slide from forest counts over Q[h]/(h^2-d-1/4)."""

from itertools import product
from math import prod

from sympy import Matrix, Rational, Symbol, diag, expand, rem, zeros


def forests(n, edges):
    for bits in product((0, 1), repeat=len(edges)):
        label = list(range(n))
        weight = 1
        for chosen, (i, j, w) in zip(bits, edges):
            if chosen:
                x, y = label[i], label[j]
                if x == y:
                    break
                weight *= w
                label = [x if u == y else u for u in label]
        else:
            yield label, weight


def count(n, edges, marks):
    """Return Z and Z*M simultaneously in integer arithmetic."""
    Z = 0
    M = [[0] * n for _ in range(n)]
    for label, w in forests(n, edges):
        size = [1] * n
        for j, c in enumerate(label):
            size[c] += marks[j]
        mass = w * prod(size)
        Z += mass
        for j, c in enumerate(label):
            for k, d in enumerate(label):
                if c == d:
                    M[j][k] += mass // size[c]
    return Z, Matrix(M)


def mixed(n, edges, marks, W):
    """Differentiate each component determinant and inverse at the diagonal."""
    D, M = count(n, edges, marks)
    N = M / D
    K = N * (N * W).trace()
    for label, w in forests(n, edges):
        size = [1] * n
        for j, c in enumerate(label):
            size[c] += marks[j]
        G = Matrix(n, n, lambda i, j: Rational(int(label[i] == label[j]), size[label[i]]))
        K += w * prod(size) * (G * W * G - G * (G * W).trace()) / D
    return D, N, K


def verify(ps, ls, inner):
    n = len(ps)
    p, l = Matrix(ps), Matrix(ls)
    r = [2 + j % 3 for j in range(n)]
    edges = [(i + 2, j + 2, w) for i, j, w in inner]
    edges += [(i, j + 2, w) for i, row in enumerate((ps, ls))
              for j, w in enumerate(row) if w]
    rho = Rational(4 + sum(ps), 2)
    c = p - rho * l
    W = diag(*(p + rho**2 * l)) + c * c.T
    D, N, K = mixed(n, inner, list(Matrix(r) + p + l), W)

    # Interpolate the multiaffine polynomial at the eight Boolean corners.
    data = {(a, b, t): count(n + 2, edges + [(0, 1, 1)] * t, [a, b] + r)
            for a, b, t in product((0, 1), repeat=3)}
    Z0, M0 = data[0, 0, 0]
    z = M0[0, 1] / D
    x = M0[1, 1] / D - 1 - z
    y = M0[0, 0] / D - 1 - z
    d = Rational(Z0, D) - (1 + x) * (1 + y) - z * (1 + x + y)
    h = Symbol('h')
    relation = h**2 - d - Rational(1, 4)

    def check(expr):
        assert rem(expand(expr), relation, h) == 0

    def residue(b):
        Y = y + b + Rational(1, 2)
        X = rho * (Y + h) + h
        a = X - x - Rational(1, 2)
        k = Y + Rational(1, 2) - (Y - h) / (1 + rho)
        w = -k - z
        check((X + Y) * (k - Rational(1, 2)) - X * Y - h**2)
        Z, S = 0, zeros(n + 2)
        for corner, (mass, numerator) in data.items():
            coeff = prod(t if bit else 1 - t for bit, t in zip(corner, (a, b, w)))
            Z += coeff * mass
            S += coeff * numerator
        check(Z)
        S /= D
        for entry in S * Matrix([a, b] + r) + S.diagonal().T:
            check(entry)
        return S

    u = Matrix([1, -rho])
    column = N * c
    block = (u * u.T).row_join(u * column.T).col_join((column * u.T).row_join(K))
    for value in (1, 3):
        for entry in (1 + rho) * (residue(value) - residue(0)) - value * block:
            check(entry)
    return d


if __name__ == "__main__":
    cases = [
        ([1], [2], []),
        ([1, 0], [0, 2], []),
        ([3, 1], [2, 1], [(0, 1, 3)]),
        ([2, 0, 1], [3, 0, 2], [(0, 1, 1), (1, 2, 2)]),
        ([1, 1, 2], [3, 0, 1], [(0, 1, 2), (1, 2, 3), (0, 2, 1)]),
        ([2, 0, 1, 0], [1, 1, 3, 1],
         [(0, 1, 4), (1, 2, 2), (2, 3, 3), (3, 0, 1), (0, 2, 2)]),
    ]
    for ps, ls, edges in cases:
        defect = verify(ps, ls, edges)
        print(f"{len(ps)+2} vertices, d={defect}, both slide identities verified")
    print("Checked 12 matrix differences over the rationals modulo the quadratic relation for h.")
