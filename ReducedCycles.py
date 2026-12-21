"""Verify the 217 small coefficient comparisons using integer arithmetic.

Only the Python standard library is needed. Run with assertions enabled.
The low-degree and symmetry reductions are proved in the manuscript.
"""

from collections import Counter, defaultdict
from itertools import combinations, permutations, product

if not __debug__:
    raise RuntimeError("Run without -O")

INCIDENT = ((0, 1), (0, 2))
DISJOINT = ((0, 1), (2, 3))


def edge(a, b):
    return (a, b) if a < b else (b, a)


def relabel(edges, p):
    return tuple(sorted(edge(p[i], p[j]) for i, j in edges))


def group(n, marks, degrees=None, support=None):
    """Preserve the marks as an unordered pair and any extra constraints."""
    r = 3 if marks == INCIDENT else 4
    for left in permutations(range(r)):
        if relabel(marks, left) != marks:
            continue
        for right in permutations(range(r, n)):
            p = left + right
            if degrees and tuple(degrees[i] for i in p) != degrees:
                continue
            if support and relabel(support, p) != support:
                continue
            yield p


def least(edges, symmetries):
    return all(edges <= relabel(edges, p) for p in symmetries)


def multisets(degrees, marks, bound):
    """Complete the first vertex by all permitted higher neighbours."""
    if not any(degrees):
        yield ()
        return
    i = next(i for i, v in enumerate(degrees) if v)
    allowed = [j for j in range(i+1, len(degrees))
               if degrees[j] and (i, j) not in marks]

    def complete(remaining, position, edges):
        if not remaining:
            new = list(degrees)
            new[i] = 0
            for _, j in edges:
                new[j] -= 1
            for tail in multisets(new, marks, bound):
                yield edges + tail
        elif position < len(allowed):
            j = allowed[position]
            for count in range(1 + min(remaining, degrees[j], bound)):
                yield from complete(remaining-count, position+1,
                                    edges + ((i, j),)*count)

    yield from complete(degrees[i], 0, ())


def contacts(internal):
    """Order-nine supports with a prescribed unmarked graph."""
    d = [sum(i in e for e in internal) for i in range(4, 9)]
    options = [combinations(range(4), max(0, 3-x)) for x in d]
    for rows in product(*options):
        if any(sum(i in row for row in rows) < 2 for i in range(4)):
            continue
        outer = tuple((i, j) for j, row in enumerate(rows, 4) for i in row)
        yield tuple(sorted(internal + outer))


def record(n, marks, F):
    """Forest acceptance bits and the ordered oriented cycle if admissible."""
    parent = list(range(n))
    adj = [[] for _ in range(n)]

    def root(i):
        while parent[i] != i:
            i = parent[i]
        return i

    def path(a, prev):
        if a == u:
            return ()
        for b in adj[a]:
            if b == prev:
                continue
            tail = path(b, a)
            if tail is not None:
                return ((a, b),) + tail

    for a, b in F:
        x, y = root(a), root(b)
        if x == y:
            return None
        parent[x] = y
        adj[a].append(b)
        adj[b].append(a)
    (u, v), (r, s) = marks
    ac, bc = root(u) != root(v), root(r) != root(s)
    if not (ac and bc):
        return ac, bc, 0, ()
    parent[root(r)] = root(s)
    if root(u) != root(v):
        return 1, 1, 1, ()
    adj[r].append(s)
    adj[s].append(r)
    return 1, 1, 0, ((u, v),) + path(v, -1)


def sign(cycle, selected):
    if len(cycle) == len(selected):
        return 1
    labels = {v: v for ab in selected for v in ab}
    for a, b in selected:
        x, y = labels[a], labels[b]
        labels = {z: x if r == y else r for z, r in labels.items()}
    first = {}
    for i, (a, b) in enumerate(selected):
        first.setdefault(labels[a], i)
    if len(first) > 3:
        return 0
    order, value = [], 1
    for a, b in cycle:
        ab = edge(a, b)
        if ab in selected:
            i = selected.index(ab)
            if i == first[labels[a]]:
                if a > b:
                    value *= -1
                if sum(j > i for j in order) % 2:
                    value *= -1
                order.append(i)
    assert len(order) == len(first)
    return value


def coefficient(n, marks, G):
    """Compute coefficients in Delta and in the three groups of squares."""
    assert len(G) == 2*n-6 and max(Counter(G).values()) <= 2
    D = frozenset(e for e in G if G.count(e) == 2)
    E = frozenset(set(G)-D)
    ans = [0, 0, 0, 0]
    rec = {frozenset(A): record(n, marks, D.union(A))
           for r in range(len(E)+1) for A in combinations(E, r)}
    for A, R in rec.items():
        if R is None:
            continue
        L = rec[E-A]
        if L:
            ans[0] += R[0]*L[1]-L[2]
        cycle = R[3]
        if not cycle:
            continue
        choices = sorted(A.intersection(edge(a, b) for a, b in cycle))
        for k in range(3):
            if len(D)+len(E)-len(A)+k > n-2:
                continue
            for S in combinations(choices, k):
                L = rec[(E-A).union(S)]
                if not L or not L[3]:
                    continue
                other = L[3]
                if not all(e in other or e[::-1] in other for e in S):
                    continue
                chosen = marks + S
                ans[1+k] += sign(cycle, chosen)*sign(other, chosen)
    return tuple(ans)


def remainder():
    """Expand the five signed cycle lists on eight vertices."""
    out = Counter()
    for h in combinations(range(4, 8), 2):
        a, b = sorted(set(range(4, 8))-set(h))
        rows = defaultdict(list)
        e, f = DISJOINT
        for extra in ((), (a,), (b,), (a, b)):
            for blocks in permutations((f, h) + tuple((i,) for i in extra)):
                for d, j in product((1, -1), repeat=2):
                    s = d*j*(1 if blocks.index(f) < blocks.index(h) else -1)
                    seq = [e]+[f[::d] if z == f else h[::j] if z == h else z
                               for z in blocks]
                    joins = tuple(edge(x[-1], y[0])
                                  for x, y in zip(seq, seq[1:]+seq[:1]))
                    key = {(): "F", (a,): "X", (b,): "Y"}.get(extra)
                    if key is None:
                        key = "U" if (a, b) in joins else "V"
                    rows[key].append((s, tuple(i for i in joins if i != (a, b))))
        assert [len(rows[k]) for k in "FXYUV"] == [8, 24, 24, 48, 48]
        for A, B, m in (("U", "U", 1), ("X", "Y", -4), ("V", "F", 4)):
            for (s, x), (t, y) in product(rows[A], rows[B]):
                out[tuple(sorted(x+y+(h, (a, b))))] += m*s*t
    for g, value in out.items():
        assert value % 2 == 0
        assert [sum(i in e for e in g) for i in range(8)] == [2]*4+[3]*4
    return {g: value//2 for g, value in out.items() if value}


def check(n, marks, supports, symmetries, expected, rhs):
    lists = 0
    totals = [0]*4
    hist = Counter()
    for g in supports:
        lists += 1
        if not least(g, symmetries):
            continue
        v = coefficient(n, marks, g)
        c = v[0]-sum(v[1:])
        assert c == rhs.get(g, 0), (g, v, c, rhs.get(g, 0))
        hist[c] += 1
        totals = [x+y for x, y in zip(totals, v)]
    row = lists, sum(hist.values()), *totals
    assert row == expected, (row, expected)
    print(*row)
    return hist


def main():
    cases = [
        (7, INCIDENT, None, (54, 4, 228, 60, 112, 56)),
        (8, INCIDENT, 0, (2765, 20, 1958, 636, 992, 330)),
        (8, INCIDENT, 1, (810, 11, 2252, 920, 1028, 304)),
        (8, INCIDENT, 3, (460, 18, 2814, 888, 1392, 534)),
        (8, DISJOINT, None, (16443, 147, 1164, 60, 580, 516))
    ]
    print("lists orbits delta C0 C1 C2")
    for n, marks, extra, expected in cases:
        if marks == INCIDENT:
            d = (0, 2, 2) + (3,)*(n-3)
            h = {}
            bound = 1
        else:
            d = (2,)*4 + (3,)*4
            h = remainder()
            bound = 2
        d = tuple(x+(i == extra) for i, x in enumerate(d))
        hist = check(n, marks, multisets(d, marks, bound),
                     list(group(n, marks, degrees=d)), expected, h)
        if marks == DISJOINT:
            assert hist == {-4: 2, -2: 18, 0: 106, 1: 2, 2: 13, 4: 6}
            print("Common coefficients on 147 representatives", sorted(hist.items()))
    star = ((4, 5), (4, 6), (4, 7))
    triangle = ((4, 5), (4, 6), (5, 6))
    for inner, expected in [
            (star, (204, 6, -34, 12, -54, 8)),
            (star + ((4, 8),), (90, 4, 112, 18, 32, 62)),
            (triangle, (256, 7, -96, 0, -72, -24))]:
        check(9, DISJOINT, contacts(inner),
              list(group(9, DISJOINT, support=inner)), expected, {})
    print("All 217 orbit comparisons passed.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions for these exact checks")
    main()
