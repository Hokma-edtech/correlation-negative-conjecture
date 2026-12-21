"""Exact checks of the two unit paths in the centered moment identity."""

from fractions import Fraction as F


def matrix(entry):
    return [[entry(i, j) for j in range(3)] for i in range(3)]


def adj(a):
    def cofactor(i, j):
        u, v = (i + 1) % 3, (i + 2) % 3
        s, t = (j + 1) % 3, (j + 2) % 3
        return a[s][u] * a[t][v] - a[s][v] * a[t][u]
    return matrix(cofactor)


def det(a):
    b = adj(a)
    return sum(a[0][j] * b[j][0] for j in range(3))


def minors(m, columns):
    """Return D and unnormalized means of A, adj(A), det(A)."""
    n = len(m)
    rows = []
    for cuts in range(1 << (n - 1)):
        endpoints = [0] + [i + 1 for i in range(n - 1) if cuts >> i & 1] + [n]
        w = 1
        a = matrix(lambda i, j: F())
        for s, t in zip(endpoints, endpoints[1:]):
            q = 1 + sum(m[s:t])
            p = [sum(c[s:t]) for c in columns]
            w *= q
            a = matrix(lambda i, j: a[i][j] + F(p[i] * p[j], q))
        rows.append((w, a, adj(a), det(a)))

    def total(k):
        return matrix(lambda i, j: sum(r[0] * r[k][i][j] for r in rows))
    return sum(r[0] for r in rows), total(1), total(2), sum(r[0] * r[3] for r in rows)


def derivative_example():
    m = [30, 6, 6]
    u = [[1, 0, 3], [0, 1, 3], [F(1, 16), 0, 0]]
    assert all(sum(p) <= a for p, a in zip(zip(*u), m))
    d, M, R, _ = minors(m, u)
    values = []
    for i, direction in enumerate(u):
        # D, M, R are separately affine in the marks by the rank-one
        # determinant identity. Each direction uses at most two vertices,
        # so the centered difference below is exact.
        def terms(h):
            a, b, c, _ = minors([x + h * y for x, y in zip(m, direction)], u)
            return [a, b, c[i][i]]
        left, right = terms(-1), terms(1)
        dd = F(right[0] - left[0], 2)
        dm = matrix(lambda j, k: (right[1][j][k] - left[1][j][k]) / 2)
        dr = (right[2] - left[2]) / 2
        j, k = (i + 1) % 3, (i + 2) % 3
        q = adj(M)[i][i] - d * R[i][i]
        dq = (dm[j][j] * M[k][k] + M[j][j] * dm[k][k]
              - 2 * dm[j][k] * M[j][k] - dd * R[i][i] - d * dr)
        values.append(2 * dd * q - d * dq)
    assert d == 2224
    assert values == [F(111200, 256), F(60156, 256), F(-11932, 16)]
    print("Three vertices: D =", d, "and -D^3 sum(d_i V_jk) =", sum(values))
    assert sum(values) < 0


def determinant_example():
    m = [16] * 4
    u = [[8, 1, 0, 0], [0, 0, 0, 1], [8, 0, 1, 0]]
    assert all(sum(p) <= x for p, x in zip(zip(*u), m))
    d, M, R, c = minors(m, u)
    trace = sum(M[i][j] * R[j][i] for i in range(3) for j in range(3))
    assert (d, c, trace, det(M)) == (114952, 2338, 807811856, 30982670957728)
    z = d**2 * c - d * trace + 2 * det(M)
    assert z == -2688704
    print("Four vertices: D =", d, "and D^3 E det(A - E A) =", z)


if __name__ == "__main__":
    derivative_example()
    determinant_example()
