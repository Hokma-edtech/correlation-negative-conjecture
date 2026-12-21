"""Coefficient extraction for the twelve independent activities on each side.
All computations use integers. The graph table is built from edge contractions
and exclusions, with four bits per exponent (a forest has at most six edges).
"""
from collections import Counter, defaultdict
from itertools import combinations, product

from FourSegmentsCheck import kernel, PAIRS

if not __debug__:
    raise RuntimeError("Checks require assertions")

PROFILES = ((3, 2, 4), (2, 2, 4), (3, 2, 2))
DEGREES = (27, 216, 1017, 3600, 10614, 27243, 38061, 77545)


def edges():
    # The terminals are 0,1,2 and a,b,c,d are 3,4,5,6.
    for h, (x, y, z) in enumerate(PROFILES):
        for i in range(3):
            k = 3*h+i
            for j, weight in enumerate((x, 3*x+y-z//2, y, z), 3):
                yield i, j, k, weight
            yield 3, 5, k, y//2
            yield 4, 6, k, z
    yield 5, 6, 9, 4
    yield 3, 5, 9, 3
    yield 4, 6, 9, 12
    yield 3, 5, 10, 1
    yield 4, 5, 10, 1
    yield 3, 6, 11, 1
    yield 4, 6, 11, 7


def join(p, i, j):
    a, b = sorted([p[i], p[j]])
    if a != b:
        return tuple(a if c == b else c for c in p)


def state(p):
    pairs = [k for k, (i, j) in enumerate(combinations(range(3), 2), 1)
             if p[i] == p[j]]
    return 4 if len(pairs) > 1 else sum(pairs)


def tables():
    current = {tuple(range(7)): {0: 1}}
    for i, j, k, v in edges():
        w = 16**k
        new = {p: row.copy() for p, row in current.items()}
        for p, row in current.items():
            pp = join(p, i, j)
            if pp is None:
                continue
            t = new.setdefault(pp, {})
            for s, u in row.items():
                t[s+w] = t.get(s+w, 0)+u*v
        current = new
    U, V = [Counter() for _ in range(5)], [Counter() for _ in range(5)]
    for p, row in current.items():
        U[state(p)].update(row)
        pp = join(p, 3, 4)
        if pp is not None:
            V[state(pp)].update(row)
    return U, V


def wedge(U, V):
    out = defaultdict(lambda: [0]*10)
    for i, (a, b) in enumerate(PAIRS):
        for aa, bb, v in ((a, b, 1), (b, a, -1)):
            for r, x in U[aa].items():
                for s, y in V[bb].items():
                    out[r+s][i] += v*x*y
    return out


def cone_test():
    U, V = tables()
    print("Table supports", [len(t) for t in U], [len(t) for t in V])
    counts = Counter()
    for key, row in wedge(U, V).items():
        if not any(row):
            continue
        assert min(row[i] for i in (0, 1, 2, 6, 8, 9)) >= 0
        assert row[3] >= sum(abs(row[i]) for i in (4, 5, 7))
        counts[sum(int(t, 16) for t in format(key, "x"))] += 1
    assert counts == dict(enumerate(DEGREES, 2))
    print("Supports by degree", sorted(counts.items()))
    print("Vectors in the cone", sum(counts.values()))


def check_kernel():
    G = [{i: 1} for i in (0, 1, 2, 3, 6, 8, 9)]
    G += [{3: 1, i: a} for i in (4, 5, 7) for a in (-1, 1)]
    K = kernel()
    assert len(K) == 10
    for h, entries in K.items():
        c = Counter(sum(x.get(r, 0)*y.get(s, 0)*t for r, s, t in entries)
                    for x, y in product(G, repeat=2))
        assert c == Counter({0: 93, 1: 46, 2: 30} if sum(h) == 0 else
                            {0: 149, 1: 6, 2: 14} if sum(h) == 1 else
                            {0: 165, 1: 4} if max(h) == 2 else {0: 168, 2: 1})
        print("Direct exponents", h, "multiplicities", sorted(c.items()))


def compare_full_graph():
    """Compare the compatibility minors to a count on all eleven vertices."""
    from math import prod
    from EnergyCheck import diff

    graph = []

    def one_side(params, start):
        # Construct the graph directly from the row and link formulas.
        X, Y, Z = ([sum(params[3*h+i]*PROFILES[h][k] for h in range(3))
                    for i in range(3)] for k in range(3))
        B = [3*x+y-z//2 for x, y, z in zip(X, Y, Z)]
        w, u, v = params[-3:]
        for j, row in enumerate((X, B, Y, Z), start):
            graph.extend((i, j, weight) for i, weight in enumerate(row))
        a, b, c, d = range(start, start+4)
        graph.extend([(a, c, sum(Y)//2+3*w+u), (b, c, u),
                      (a, d, v), (b, d, sum(Z)+12*w+7*v), (c, d, 4*w)])

    left = [2, 1, 1, 0, 2, 3, 1, 2, 2, 3, 2, 1]
    right = [1, 8, 0, 1, 6, 2, 4, 5, 2, 2, 5, 4]
    h = (2, 3, 7)
    one_side(left, 3)
    one_side(right, 7)
    graph.extend((i, j, u) for (i, j), u in zip(combinations(range(3), 2), h))
    direct = diff((11, graph), (3, 4), (7, 8))

    def evaluate(tab, params):
        return [sum(c*prod(p**((key >> (4*k)) & 15) for k, p in enumerate(params))
                    for key, c in col.items()) for col in tab]

    U, V = tables()

    def vector(params):
        a, b = evaluate(U, params), evaluate(V, params)
        return [a[i]*b[j]-a[j]*b[i] for i, j in PAIRS]

    x, y = vector(left), vector(right)
    glued = sum(sum(z*x[i]*y[j] for i, j, z in terms)*prod(a**b for a, b in zip(h, t))
                for t, terms in kernel().items())
    assert direct == glued and direct > 0
    print("Eleven vertices, direct and glued differences", direct, glued)


if __name__ == "__main__":
    check_kernel()
    cone_test()
    compare_full_graph()
