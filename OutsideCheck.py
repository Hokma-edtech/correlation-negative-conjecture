"""Exact tests of the spanning-forest bound by off-cycle activities.

For every two-connected edge subset and pair of marks, enumerate ordered
forest pairs with that exact union. Check the signed bound coefficient by
coefficient in the remaining activities. Separately evaluate the full
block expansion at positive integer activities, including cut vertices.
"""

from itertools import combinations
from math import prod


def subsets(mask):
    full = mask
    while mask:
        yield mask
        mask = (mask - 1) & full
    yield 0


def check(name, edges):
    n = max(max(pair) for pair in edges) + 1
    bits = [1 << i for i in range(len(edges))]
    full = sum(bits)
    incident = [sum(g for g, edge in zip(bits, edges) if v in edge)
                for v in range(n)]
    rank, weight = [], []
    for mask in range(full + 1):
        # Rank is the size of a maximal forest, computed by merging labels.
        labels = list(range(n))
        for g, (a, b) in zip(bits, edges):
            if mask & g:
                i, j = labels[a], labels[b]
                labels = [i if x == j else x for x in labels]
        rank.append(n - len(set(labels)))
        weight.append(prod(1 + i % 3 for i, g in enumerate(bits) if mask & g))
    forest = [r == mask.bit_count() for mask, r in enumerate(rank)]
    union = [0] * (full + 1)
    for a in range(full + 1):
        if forest[a]:
            for b in range(full + 1):
                if forest[b]:
                    union[a | b] += weight[a] * weight[b]

    cycles, excess, outside = [], {}, {}
    for b in range(1, full + 1):
        stars = [s for s in incident if b & s]
        if rank[b] != len(stars) - 1 or b.bit_count() < len(stars):
            continue
        if any(rank[b & ~s] != len(stars) - 2 for s in stars):
            continue
        excess[b] = b.bit_count() - len(stars)
        if excess[b] == 0:
            cycles.append(b)
        # No cycle can meet both the block and the outside edges.
        outside[b] = sum(union[u] for u in subsets(full ^ b)
                         if rank[b | u] == rank[b] + rank[u])

    # Every acyclic edge set after contracting a cycle can be inserted
    # into the exterior pair in all three colors, independently.
    yweight = [prod((1 + i % 3) * (3 + i % 3)
                    for i, g in enumerate(bits) if g & mask)
               for mask in range(full + 1)]
    for b in excess:
        for c in cycles:
            if c & b == c:
                phi = sum(yweight[t] for t in subsets(b ^ c)
                          if rank[c | t] == rank[c] + t.bit_count())
                assert outside[b] * phi <= outside[c]

    # Test all spanning forests T of G/C and group the possible blocks
    # of C by D = (B minus C) minus T. The exterior images are disjoint
    # at fixed D, since reinserting D recovers B.
    for c in cycles:
        blocks = [b for b in excess if b & c == c]
        for t in subsets(full ^ c):
            if rank[c | t] != rank[full] or rank[c] + t.bit_count() != rank[full]:
                continue
            groups = {}
            for b in blocks:
                d = (b ^ c) & ~t
                assert excess[b] <= d.bit_count()
                groups[d] = groups.get(d, 0) + outside[b] * yweight[b & t]
            assert all(cost <= outside[c] for cost in groups.values())

    cases = coefficients = negative = 0
    for e, f in combinations(bits, 2):
        marks = e | f
        z = [0] * (full + 1)
        for a in range(full + 1):
            if forest[a]:
                z[a & marks] += weight[a & ~marks]
        delta = z[e] * z[f] - z[0] * z[marks]
        total = 0
        for b, r in excess.items():
            if b & marks != marks:
                continue
            cases += 1
            common = [c for c in cycles if c & b == c and c & marks == marks]
            assert all(outside[b] <= outside[c] for c in common)
            h = b ^ marks
            coeff = dict.fromkeys(subsets(h), 0)
            for red in subsets(h):
                for both in subsets(red):
                    blue = (h ^ red) | both
                    coeff[both] += (forest[red | e] * forest[blue | f]
                                    - forest[red | marks] * forest[blue])
            for both, d in coeff.items():
                # 'both' specifies the edges of exponent two.
                coefficients += 1
                if r == 0:
                    assert d == 1
                elif r == 1:
                    assert d >= 0
                else:
                    bound = (4 ** (r - 1) - 1) * sum(
                        2 ** ((b ^ c) & ~both).bit_count() for c in common)
                    assert d >= -bound
                negative += d < 0
                total += outside[b] * d * weight[h] * weight[both]
        assert delta == total
    print(name, 'marks', len(edges) * (len(edges) - 1) // 2,
          'marked blocks', cases, 'coefficients', coefficients, 'negative', negative)
    return cases, coefficients, negative


if __name__ == '__main__':
    k4 = list(combinations(range(4), 2))
    graphs = [
        ('parallel', [(0, 1)] * 5),
        ('theta', [(0, 1), (0, 2), (2, 1), (0, 3), (3, 4), (4, 1)]),
        ('K4', k4),
        ('subdivided K4', k4[1:-1] + [(0, 4), (4, 5), (5, 1), (2, 6), (6, 3)]),
        ('K4 with attached cycle', k4 + [(3, 4), (4, 5), (5, 3)]),
        ('K3,3', [(a, b) for a in range(3) for b in range(3, 6)]),
        ('K5', list(combinations(range(5), 2))),
    ]
    totals = [sum(xs) for xs in zip(*(check(*graph) for graph in graphs))]
    assert totals[-1] > 0
    print('verified', totals[0], 'marked blocks and', totals[1], 'coefficients')
