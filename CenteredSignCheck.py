"""Exact polynomial check of the centered linear coefficient k_0.

A monomial is the integer sum of its exponents times powers of four.
The inputs are multiaffine forest sums and at most three are multiplied.
No digit can carry. All coefficients are arbitrary-precision integers.
"""
from collections import defaultdict
from itertools import combinations

PAIRS = list(combinations(range(4), 2))


def tables(n):
    edges = [(i, j) for i, j in combinations(range(n), 2) if j >= 4]
    pol = defaultdict(dict)

    def visit(labels, start, monomial):
        state = tuple((i, j) for i, j in PAIRS if labels[i] == labels[j])
        pol[state][monomial] = 1
        for h in range(start, len(edges)):
            i, j = edges[h]
            x, y = labels[i], labels[j]
            if x != y:
                visit([x if z == y else z for z in labels], h+1,
                      monomial + (1 << (2*h)))

    visit(list(range(n)), 0, 0)
    return pol


def add_product(target, left, right, scale=1):
    for i, a in left.items():
        c = scale*a
        for j, b in right.items():
            target[i+j] += c*b


def trim(poly):
    return {i: a for i, a in poly.items() if a}


def check(n):
    table = tables(n)
    D = table[()]
    X = {e: table[e,] for e in PAIRS}
    # First group all terms divisible by D.
    L = defaultdict(int)
    for state, poly in table.items():
        coeff = {2: 1, 6: -1}.get(len(state), 0)
        if len(state) == 3 and all(0 not in e for e in state):
            coeff = 2
        if coeff:
            for mon in poly:
                L[mon] = coeff
    W = defaultdict(int)
    add_product(W, D, L)
    for e in PAIRS:
        for state, poly in table.items():
            if len(state) in (2, 3) and e not in state:
                add_product(W, X[e], poly)
    for e, f in combinations(PAIRS, 2):
        if 0 not in e+f:
            add_product(W, X[e], X[f], -2)
        if set(e).isdisjoint(f):
            add_product(W, X[e], X[f], -1)
    Z = defaultdict(int)
    add_product(Z, trim(W), D)
    # A triple of distinct pairs is a tree iff all four terminals occur.
    for e in PAIRS[:3]:
        W = defaultdict(int)
        for a, b, c in combinations(PAIRS, 3):
            if a == e and len(set(a+b+c)) == 4:
                add_product(W, X[b], X[c], -2)
        add_product(Z, trim(W), X[e])
    Z = trim(Z)
    counts = len(Z), min(Z.values()), max(Z.values())
    assert counts[1] > 0
    print("Interior size", n-4, "nonzero coefficients, minimum, maximum:", *counts)
    return counts


if __name__ == "__main__":
    checks = [check(n) for n in (5, 6, 7)]
    assert checks[-1] == (229294, 2, 348)
