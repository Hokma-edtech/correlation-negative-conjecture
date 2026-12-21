"""Exact finite examples for terminal energies and vertex sums.

Only the Python standard library is used. The tests check the identities
by graph enumeration and are not a proof for arbitrary networks.
"""
from fractions import Fraction as F
from itertools import combinations
from math import prod
from random import Random


def forests(n, edges):
    def rec(i, labels, weight, picked):
        if i == len(edges):
            yield labels, weight, picked
            return
        yield from rec(i+1, labels, weight, picked)
        a, b, t = edges[i]
        x, y = labels[a], labels[b]
        if x != y and t:
            joined = tuple(x if c == y else c for c in labels)
            yield from rec(i+1, joined, weight*t, picked | {i})
    yield from rec(0, tuple(range(n)), F(1), set())


def check(ok):
    if not ok:
        raise ArithmeticError("Terminal identity failed")


def leading(n, k, edges, q):
    """Verify the claimed leading coefficient by counting all subsets."""
    pairs = list(combinations(range(k), 2))
    D, Ds = F(0), F(0)
    P, Ps = dict.fromkeys(pairs, F(0)), dict.fromkeys(pairs, F(0))
    for c, w, bits in forests(n, edges):
        ws = w/edges[0][2] if 0 in bits else F(0)
        if len(set(c[:k])) == k:
            D += w
            Ds += ws
        if len(set(c[:k])) == k-1:
            pair, = [(a, b) for a, b in pairs if c[a] == c[b]]
            P[pair] += w
            Ps[pair] += ws
    energy = sum((D*Ps[a,b]-Ds*P[a,b])*(q[a]-q[b])**2 for a, b in pairs)
    ext = [(0, 1, F(1))]
    for i in range(2, k):
        ext.extend([(0, i, q[i]), (1, i, 1-q[i])])
    A = [[F(0)]*k for _ in range(4)]
    for c, w, bits in forests(n, edges+ext):
        d = sum(j >= len(edges) for j in bits)
        A[0][d] += w
        if 0 in bits:
            A[1][d] += w/edges[0][2]
        if len(edges) in bits:
            A[2][d] += w
            if 0 in bits:
                A[3][d] += w/edges[0][2]
    coeff = [F(0)]*(2*k-1)
    for i in range(k):
        for j in range(k):
            coeff[i+j] += A[1][i]*A[2][j]-A[0][i]*A[3][j]
    check(coeff[-1] == 0 and coeff[-2] == energy)


def marked(n, edges, m, vertex=False):
    """Return M and its derivative in the first edge or the first mark."""
    D, Ds = F(0), F(0)
    A, B = ([[F(0)]*n for _ in range(n)] for _ in range(2))
    for c, w, bits in forests(n, edges):
        r = {a: 1+sum(x for x, b in zip(m, c) if a == b) for a in set(c)}
        w *= prod(r.values())
        if vertex:
            ws = w/r[c[0]]
        else:
            ws = w/edges[0][2] if 0 in bits else F(0)
        D += w
        Ds += ws
        for i in range(n):
            for j in range(n):
                if c[i] == c[j]:
                    A[i][j] += w/r[c[i]]
                    if not vertex or c[i] != c[0]:
                        B[i][j] += ws/r[c[i]]
    return ([[a/D for a in row] for row in A],
            [[(D*b-Ds*a)/D**2 for a, b in zip(row, other)]
             for row, other in zip(A, B)])


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


def form(T, z):
    return dot(z, [dot(row, z) for row in T])


def energy(T, m, z):
    return -form(T, z)-sum(T[i][i]*x*x/r for i, (x, r) in enumerate(zip(z, m)))


def pendant(n, p, X, Y, m, z):
    """X and Y use local vertex 0 as their shared articulation vertex."""
    def idx(i):
        return 0 if i == 0 else n+i-1
    edges = X + [(idx(a), idx(b), t) for a, b, t in Y]
    _, T = marked(n+p-1, edges, m)
    N, dN = marked(p, Y, [F(0)]+m[n:], vertex=True)
    t = N[0][0]
    c = 1/t-1
    w = [a/t for a in N[0][1:]]
    d = [-dN[i][i]/t**2 for i in range(1,p)]
    B = [[-dN[i+1][j+1]/t**2-w[i]*w[j]+(d[i]/m[n+i] if i == j else 0)
          for j in range(p-1)] for i in range(p-1)]
    check([dot(row, m[n:]) for row in B] == w and dot(w, m[n:]) == c)
    mx = [m[0]+c]+m[1:n]
    _, Tx = marked(n, X, mx)
    W = dot(w, z[n:])
    zx = [z[0]+W]+z[1:n]
    penalty = form(B, z[n:])+z[0]**2/m[0]-zx[0]**2/mx[0]
    check(penalty >= 0)
    check(energy(T, m, z) == energy(Tx, mx, zx)-Tx[0][0]*penalty)


def test():
    rng = Random(85504)

    def p():
        return F(rng.randint(1, 7), rng.randint(1, 5))

    def connected(n):
        return [(i,j,p()) for i,j in combinations(range(n),2)
                if j == i+1 or rng.random() < .6]

    for i in range(16):
        k = i%4+2
        n = k+2
        E = [(a,b,p()) for a,b in [(0, k), (k, k+1), (1, k+1), (0,1)]]
        E.extend((j, rng.choice([k,k+1]), p()) for j in range(2,k))
        rng.shuffle(E)
        leading(n, k, E, [F(1), F(0)]+[F(rng.randint(0,5),5) for _ in range(k-2)])
    print("16 terminal network expansions verified.")
    for i in range(28):
        n, k = rng.randint(2,4), rng.randint(2,4)
        X, Y = connected(n), connected(k)
        rng.shuffle(X)
        pendant(n, k, X, Y, [p() for _ in range(n+k-1)],
                [p()-p() for _ in range(n+k-1)])
    print("28 derivative and vertex-sum identities verified.")


if __name__ == "__main__":
    test()
