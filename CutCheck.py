"""Verify the two crossing formulas on every pair of terminal partitions."""
from fractions import Fraction as F
from itertools import product
from math import prod

PARTS = [(0, 1, 2), (0, 0, 2), (0, 1, 0), (0, 1, 1), (0, 0, 0)]
PAIRS = [(1, 2), (2, 0), (0, 1)]


def forest_sum(left, right, edges, join=None):
    """Contract both terminal partitions and sum all acyclic crossing sets."""
    # Coefficients in the common crossing scale, up to degree five.
    values = [0] * 6

    def visit(k, parents, w, size):
        if k == len(edges):
            values[size] += w
            return
        visit(k + 1, parents, w, size)
        i, j, weight = edges[k]
        a, b = parents[left[i]], parents[right[j] + 3]
        if a != b and weight:
            merged = [a if v == b else v for v in parents]
            visit(k + 1, merged, w * weight, size + 1)

    initial = list(range(6))
    if join is not None:
        i, j = join
        initial[right[j] + 3] = left[i]
    visit(0, initial, F(1), 0)
    return values


def rank_formula(left, right, p, q):
    def profile(t, w):
        return (sum(w[i]*w[j] for i, j in PAIRS if t[i] != t[j]),
                prod(w) if len(set(t)) == 3 else 0)
    u, v = profile(left, p)
    y, z = profile(right, q)
    return [1, 1, u+y-2*u*y, v+z+u*y-3*(u*z+v*y)+3*v*z,
            u*z+v*y-5*v*z, v*z]


def match_formula(left, right, shift):
    paired = sum(left[i] == left[j] and
                 right[(i+shift) % 3] == right[(j+shift) % 3] for i, j in PAIRS)
    # Coefficients in the common matching activity, before rescaling.
    return [1, 3, 3-paired, 1-paired+2*(paired == 3), 0, 0]


def contracted(left, right, shift, forced):
    edges = [(i, (i+shift) % 3, 1) for i in range(3)]
    i, j, _ = edges.pop(forced)
    conn = [left[a] == left[b] and right[(a+shift) % 3] == right[(b+shift) % 3]
            for a, b in PAIRS]
    expected = [1, 2-sum(conn)+conn[forced], 1-sum(conn)+2*all(conn), 0, 0, 0]
    assert forest_sum(left, right, edges, (i, j)) == expected


def example():
    edges = [(3, 2, 3), (4, 0, 4), (4, 1, 4), (4, 2, 18),
             (5, 0, 2), (5, 1, 2), (3, 5, 2), (3, 4, 1)]
    sums = [[0]*5 for _ in range(2)]
    for flags in product([0, 1], repeat=len(edges)):
        p, weight = list(range(6)), 1
        for flag, (i, j, w) in zip(flags, edges):
            if not flag:
                continue
            if p[i] == p[j]:
                break
            weight *= w
            p = [p[i] if v == p[j] else v for v in p]
        else:
            a, b, c = p[:3]
            index = 4 if a == b == c else 1 if a == b else 2 if a == c else 3 if b == c else 0
            sums[flags[-1]][index] += weight
    m, n = sums
    assert m == [972, 1224, 2916, 2916, 16584]
    assert n == [218, 272, 672, 672, 3864]
    x, y, z, r = (F(v, m[0]) for v in m[1:])
    a, b, c, h = (F(v*m[0] - w*n[0], m[0]**2) for v, w in zip(n[1:], m[1:]))
    delta = r-x*y-x*z-y*z
    slope = h-a*(y+z)-b*(x+z)-c*(x+y)
    assert (a, b, c, slope) == (F(-17,6561), F(1,54), F(1,54), F(128,19683))
    t = max(delta/x, (1+slope/a)/2)
    v, w = max(delta/y, -a*(1-t)/b), max(delta/z, -a*(1-t)/c)
    margin = 1-t-v-w-t*v*w/delta
    assert margin == F(8848,37179)
    print('terminal arm example, margin', margin)


if __name__ == '__main__':
    profiles = [[F(i, sum(v)) for i in v] for v in
                [(1, 0, 0), (0, 2, 1), (1, 1, 1), (2, 3, 7), (7, 4, 1)]]
    rank_count = match_count = 0
    for l, r in product(PARTS, repeat=2):
        for p, q in product(profiles, repeat=2):
            cut = [(i, j, p[i]*q[j]) for i, j in product(range(3), repeat=2)]
            assert forest_sum(l, r, cut) == rank_formula(l, r, p, q)
            rank_count += 1
        for shift in range(3):
            cut = [(i, (i+shift) % 3, 1) for i in range(3)]
            assert forest_sum(l, r, cut) == match_formula(l, r, shift)
            match_count += 1
            for i in range(3):
                contracted(l, r, shift, i)
    print('verified crossing polynomials for all 25 pairs of partitions')
    print('rank-one cases', rank_count, 'cyclic matching cases', match_count)
    print('forced matching cases', 3*match_count)
    example()
