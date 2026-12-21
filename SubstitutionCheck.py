"""Exact two-pole substitution tests including probes in both pieces."""

from itertools import product
from sympy import Matrix, Rational, eye, zeros


def check(ok, label):
    if not ok:
        raise ArithmeticError(label)


def enumerate_graph(n, edges, merge=None):
    for chosen in product((0, 1), repeat=len(edges)):
        labels = list(range(n))
        if merge is not None:
            a, b = merge
            labels[b] = a
        wt = 1
        for bit, (u, v, w) in zip(chosen, edges):
            if bit:
                i, j = labels[u], labels[v]
                if i == j:
                    break
                labels = [i if k == j else k for k in labels]
                wt *= w
        else:
            yield labels, wt, chosen


def stats(n, edges, a, b):
    count = [0, 0]
    sep_l, sep_r, together = ([0] * n for _ in range(3))
    conn = [[0] * n for _ in range(n)]
    for labels, wt, _ in enumerate_graph(n, edges):
        joined = labels[a] == labels[b]
        count[joined] += wt
        for i, label in enumerate(labels):
            if label == labels[a]:
                if joined:
                    together[i] += wt
                else:
                    sep_l[i] += wt
            if not joined and label == labels[b]:
                sep_r[i] += wt
            for j, other in enumerate(labels):
                if other == label:
                    conn[i][j] += wt

    C = Matrix(conn) / sum(count)
    Cwire = zeros(n)
    for labels, wt, _ in enumerate_graph(n, edges, (a, b)):
        for i, label in enumerate(labels):
            for j, other in enumerate(labels):
                if other == label:
                    Cwire[i, j] += wt
    Cwire /= count[0]
    v = C[:, a]
    delta = Cwire[:, a] - v
    F = C - Cwire + v*delta.T + delta*v.T
    t = Rational(count[1], sum(count))
    L, R = Matrix(sep_l) / count[0], Matrix(sep_r) / count[0]
    G = Matrix(together) / count[1]
    S = F - 2*t*(1-t)*(G-L)*(G-L).T
    return F, S, t, L, R, G


def edge_probability(n, edges, merge=None):
    total = used = 0
    for _, wt, chosen in enumerate_graph(n, edges, merge):
        total += wt
        used += wt * chosen[-1]
    return Rational(used, total)


def run(exterior, piece, c, d):
    # Poles 0,1 are exterior. The piece uses interior vertices 4,5.
    _, S, t, L, R, G = stats(6, piece, c, d)
    h = t / (1-t)
    u, v = 2*h, 1+2*h
    X = exterior + [(c, d, h)]
    path = exterior + [(c, 4, u), (4, d, v)]
    p = edge_probability(4, X)
    q = edge_probability(4, X, (0, 1))
    check(p >= q, "effective edge")
    F = stats(6, exterior + piece, 0, 1)[0]
    lifted = stats(5, path, 0, 1)[0]
    change = eye(6)[:5, :]
    for i in (4, 5):
        z = G[i] - L[i] - R[i]
        change[c, i] = L[i] - u*z
        change[d, i] = R[i] - v*z
        change[4, i] = (1+u+v)*z
    check(F == change.T*lifted*change + (p-q)*S/t, "substitution")


if __name__ == "__main__":
    exterior = [(0, 2, 2), (1, 3, 1), (0, 3, 5), (1, 2, 3), (2, 3, 4)]
    for c, d in [(2, 3), (0, 2), (2, 1), (0, 1)]:
        piece = [(c, 4, 3), (c, 5, 5), (4, d, 7), (5, d, 2)]
        run(exterior, piece, c, d)
        run(exterior, piece + [(4, 5, 4)], c, d)
        run(exterior, piece + [(4, 5, 4), (c, d, 6)], c, d)
    print("Verified all entries of 12 two-pole substitution identities.")
    print("The interface shares zero, one or both of the exterior poles.")
