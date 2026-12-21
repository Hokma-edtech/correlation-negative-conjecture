"""Independent finite tests of the incident path bound and equality criterion.

For each graph J on five vertices, determine all vertex-weighted forest
partition functions by direct acyclic subsets. Form P_S independently by
connecting to the distinguished vertex and compare every pair with the
sum over simple paths. No matrix formula or cycle recurrence is used.
"""
from itertools import combinations
from math import prod


def partitions(vertices, edges):
    """Generate all forests by including an edge only between components."""
    def visit(index, blocks, weight):
        if index == len(edges):
            yield blocks, weight
            return
        yield from visit(index + 1, blocks, weight)
        u, v, w = edges[index]
        left = next(b for b in blocks if u in b)
        right = next(b for b in blocks if v in b)
        if left != right:
            joined = [b for b in blocks if b != left and b != right]
            yield from visit(index + 1, joined + [left | right], weight * w)
    yield from visit(0, [{v} for v in vertices], 1)


def check(n, mask):
    vertices = frozenset(range(n))
    weights = {e: 1 + ((7 * mask + 3 * k) % 5)
               for k, e in enumerate(combinations(range(n), 2)) if mask >> k & 1}
    edges = [(i, j, w) for (i, j), w in weights.items()]
    b = [1 + (mask + i) % 7 for i in range(n)]
    def c(i, j):
        return weights.get((min(i, j), max(i, j)), 0)

    # Enumerate ordinary forests on J[S], then choose at most one
    # attachment per component to the collapsed complement and the hub.
    values = {}
    for r in range(n + 1):
        for subset in combinations(range(n), r):
            S = frozenset(subset)
            ext = {i: b[i] + sum(c(i, j) for j in vertices - S) for i in S}
            inner = [(i, j, w) for i, j, w in edges if i in S and j in S]
            values[S] = sum(w * prod(1 + sum(ext[u] for u in block) for block in blocks)
                            for blocks, w in partitions(S, inner))

    def paths(i, j, remaining, factors):
        if i == j:
            yield factors * values[remaining] ** 2
        else:
            for k in remaining:
                a = c(i, k)
                if a:
                    yield from paths(k, j, remaining - {k}, factors * a * (1 + a))

    for i, j in combinations(range(n), 2):
        d = (values[vertices - {i}] * values[vertices - {j}]
             - values[vertices] * values[vertices - {i, j}])
        terms = list(paths(i, j, vertices - {i}, 1))
        if d < sum(terms) or (d == sum(terms)) != (len(terms) <= 1):
            raise ArithmeticError((mask, i, j, d, terms))


if __name__ == "__main__":
    for mask in range(1024):
        check(5, mask)
    print("All 10240 weighted tests of the path inequality and equality criterion passed.")
