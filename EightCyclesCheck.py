"""Check the eight-vertex remainder and the one- and two-edge square sums.

Pass the file of nonzero coefficients exported by HarmonicTriple.cpp.
Arithmetic uses only Python integers and the standard library.
"""

from collections import Counter, defaultdict
from itertools import combinations, permutations, product
from math import prod
import sys


def require(test):
    if not test:
        raise ArithmeticError("eight-vertex certificate failed")


def edge(i, j):
    return min(i, j), max(i, j)


def unit(*variables):
    return {tuple(sorted(variables)): 1}


def clean(p):
    return {k: v for k, v in p.items() if v}


def add(*polys):
    sums = Counter()
    for p in polys:
        sums.update(p if isinstance(p, dict) else {(): p})
    return clean(sums)


def times(*polys):
    result = unit()
    for p in polys:
        if isinstance(p, int):
            p = {(): p}
        out = Counter()
        for m, x in result.items():
            for n, y in p.items():
                out[tuple(sorted(m + n))] += x * y
        result = clean(out)
    return result


def residual(path):
    adj = [edge(i, j) for i, j in zip(path, path[1:] + path[:1])]
    return tuple(e for e in adj if e not in ((0, 1), (2, 3)))


def original_sign(path, chosen):
    """Apply the representative rule directly, with lexicographic order."""
    edges = [(i, j) for i, j in zip(path, path[1:] + path[:1])]
    labels = [(0, 1), (2, 3)] + sorted(chosen)
    codes = [labels.index(edge(i, j)) if edge(i, j) in labels else -1
             for i, j in edges]
    split = codes.index(-1)
    components = []
    for j in range(split + 1, split + len(edges) + 1):
        k = j % len(edges)
        if codes[k] == -1:
            continue
        if codes[k-1] == -1:
            components.append([])
        components[-1].append((codes[k], k))
    require(len(components) == 3)
    reps = [min(c) for c in components]
    start = next(i for i, t in enumerate(reps) if t[0] == 0)
    reps = reps[start:] + reps[:start]
    sign = prod(1 if edges[k][0] < edges[k][1] else -1 for _, k in reps)
    return -sign if reps[1][0] > reps[2][0] else sign


def cycles(a, b, h):
    for optional in ([], [(a,)], [(b,)], [(a,), (b,)]):
        for order in permutations([(2, 3), h] + optional):
            for r, s in product((0, 1), repeat=2):
                flip = {(2, 3): r, h: s}
                path = (0, 1) + sum((p[::-1] if flip.get(p) else p
                                     for p in order), ())
                sign = (-1)**(r + s + (order.index((2, 3)) > order.index(h)))
                yield path, sign


def factor_at(h, reserved, original):
    """Compute oriented sums independently of the grouped formulas."""
    a, b = sorted(set(range(4, 8)) - set(h))
    old = [0, 1, 2, 3, *h]
    left = [edge(i, a) for i in old]
    right = [edge(i, b) for i in old]
    w = unit((a, b))
    m, n = (add(*(unit(e) for e in row)) for row in (left, right))
    r, s = add(1, w, m), add(1, w, n)
    empty = add(times(r, s), times(-1, w, w), times(-1, w))
    # Independently extend a cycle by edges at its missing vertices:
    # isolated, attached to one old vertex, or joined to each other.
    branches = add(times(add(1, m), add(1, n)), times(w, add(1, m, n)))
    require(branches == empty)
    F, X, Y, U, V = [Counter() for _ in range(5)]
    aligned = defaultdict(Counter)
    direct = defaultdict(Counter)
    flips = {}
    for path, sign in cycles(a, b, h):
        rem = list(residual(path))
        rem.remove(h)
        extend = unit()
        if a not in path and b not in path:
            target, extend = F, branches
        elif b not in path:
            target, extend = X, s
        elif a not in path:
            target, extend = Y, r
        elif (a, b) in rem:
            target = U
        else:
            target = V
        term = list(rem)
        if target is U:
            term.remove((a, b))
        target[tuple(sorted(term))] += sign

        available = sorted(set(left + right) & set(rem))
        for spokes in [()] + [(i,) for i in available]:
            key = tuple(sorted((h,) + spokes))
            z = original_sign(path, key)
            require(flips.setdefault(key, z * sign) == z * sign)
            contribution = times(extend, unit(*(e for e in rem if e not in spokes)))
            aligned[key].update(times(sign, contribution))
            direct[key].update(times(z, contribution))

    require([len(t) for t in (F, X, Y, U, V)] == [8, 24, 24, 48, 48])
    seen = set()
    def summand(*spokes):
        key = tuple(sorted((h,) + spokes))
        require(key not in seen)
        seen.add(key)
        if key not in aligned:
            return {}
        reserved[key].append(h)
        value = clean(direct[key])
        require(original.setdefault(key, value) == value)
        return times(unit(*spokes), clean(aligned[key]))

    require(summand() == add(times(empty, F), times(s, X), times(r, Y),
                              times(w, U), V))
    require(add(*(summand(e) for e in left)) ==
            add(times(2, s, X), times(w, U), times(2, V)))
    require(add(*(summand(e) for e in right)) ==
            add(times(2, r, Y), times(w, U), times(2, V)))
    require(set(aligned) <= seen)
    return times(unit(h), w, add(times(U, U), times(-4, X, Y), times(4, V, F)))


def verify_cycles(path):
    expected = {}
    with open(path) as data:
        for line in data:
            c, *terms = map(int, line.split())
            key = tuple(sorted(zip(terms[::2], terms[1::2])))
            require(c and len(terms) == 20 and key not in expected)
            expected[key] = 2*c
    require(len(expected) == 3696)
    reserved, original = defaultdict(list), {}
    result = add(*(factor_at(h, reserved, original)
                   for h in combinations(range(4, 8), 2)))
    require(expected == result)
    counts = Counter(v // 2 for v in expected.values())
    require(counts == {-4: 216, -2: 1608, 1: 144, 2: 1488, 4: 240})
    witness = {(0, 2), (1, 3), (0, 7), (1, 6), (2, 5),
               (3, 4), (4, 6), (4, 7), (5, 6), (5, 7)}
    require(sum(v for m, v in result.items() if set(m) <= witness) == -4)
    print("Twice the remainder: all 3696 coefficients agree.")
    print("All six cycle expansions and twelve weighted sums agree.")
    for key, choices in reserved.items():
        require(len(set(choices)) == len(choices) <= len(key))
        require(set(choices) <= set(key))
    counts = Counter((len(key), len(v)) for key, v in reserved.items())
    print("Distinct squared amplitudes by (size, multiplicity):")
    for key in sorted(counts):
        print(key, counts[key])


if __name__ == "__main__":
    verify_cycles(sys.argv[1])
