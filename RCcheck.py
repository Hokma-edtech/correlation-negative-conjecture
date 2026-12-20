"""Integer certificates for the random-cluster Rayleigh differences.

Run with Python >= 3.10, standard library only. No parameter is sampled.
For each orbit representative, remove its two indexed edges, then number
the other seven edges from bit 0 in the indicated order. A row (s,h,*terms)
means (1-q) q^h x^s (sum(sign(t) x^abs(t) for t in terms))^2, with each
unsigned mask coding a squarefree monomial. See RCproof.tex.
"""
from collections import Counter, defaultdict
from itertools import combinations, permutations, product
from math import comb

K33 = [(i, j) for i in range(3) for j in range(3, 6)]
PRISM = [(0, 1), (1, 2), (2, 0), (3, 4), (4, 5), (5, 3), (0, 3), (1, 4), (2, 5)]

CASES = {
    "K33": (K33, {
        (0, 1): [],
        (0, 4): [
            (2, 1, 56, -100), (8, 1, 50, -81), (16, 1, 42, -73),
            (24, 2, 34, -65), (32, 1, 26, -70), (34, 2, 24, -68),
            (64, 0, 23, 45, -58),
        ],
    }),
    "Prism": (PRISM, {
        (0, 1): [], (0, 3): [], (0, 6): [], (6, 7): [],
        (0, 4): [
            (2, 0, 57, -85), (8, 0, 85, -102), (16, 1, 41, -69, 104),
            (18, 1, 41, -69), (64, 1, 21, -38, -42, -50),
            (72, 1, 21, -38), (80, 2, 5, -34, -40),
        ],
        (0, 8): [
            (4, 0, 106, -113), (8, 1, -37, 70, 98), (16, 1, 37, -70, 97),
            (40, 2, 5, -66), (80, 2, 6, -33), (124, 1, 1, -2),
        ],
    }),
}


def require(condition, detail):
    if not condition:
        raise ArithmeticError(detail)


def orbit_sizes(edges, representatives):
    labels = {frozenset(edge): i for i, edge in enumerate(edges)}
    actions = []
    for p in permutations(range(6)):
        images = [frozenset((p[i], p[j])) for i, j in edges]
        if set(images) == labels.keys():
            actions.append([labels[x] for x in images])
    seen, sizes = set(), {}
    for e, f in representatives:
        orbit = {tuple(sorted((p[e], p[f]))) for p in actions}
        require(not seen.intersection(orbit), ("orbit overlap", e, f))
        seen.update(orbit)
        sizes[e, f] = len(orbit)
    require(seen == set(combinations(range(9), 2)), "incomplete orbit list")
    return sizes


def partition(edges):
    # Union by component labels, including isolated vertices.
    labels = list(range(6))
    for u, v in edges:
        old, new = labels[u], labels[v]
        labels = [new if x == old else x for x in labels]
    return labels


def verify(edges, pair, rows):
    e, f = (edges[i] for i in pair)
    rest = [edge for i, edge in enumerate(edges) if i not in pair]
    powers, crossing = [], []
    for mask in range(128):
        chosen = [edge for j, edge in enumerate(rest) if mask & (1 << j)]
        powers.append([len(set(partition(chosen + extra))) - 1
                       for extra in ([], [e], [f], [e, f])])
        comp = partition(chosen)
        a, b, c, d = (comp[v] for v in e + f)
        if a != b and {a, b} == {c, d}:
            crossing.append((mask, powers[-1][0] - 1, 1 if a == c else -1))

    # A key (s,d) denotes x^s (x^d)^2 for disjoint masks s,d.
    residual = defaultdict(Counter)
    for i, j in product(range(128), repeat=2):
        poly = residual[i ^ j, i & j]
        poly[powers[i][1] + powers[j][2]] += 1
        poly[powers[i][0] + powers[j][3]] -= 1

    def subtract_square(s, h, terms):
        for (i, u, sign), (j, v, other) in product(terms, repeat=2):
            require(0 <= i < 128 and not (s & i) and u >= 0, (s, i, u))
            poly = residual[s | (i ^ j), i & j]
            poly[h + u + v] -= sign * other
            poly[h + u + v + 1] += sign * other

    subtract_square(0, 0, crossing)
    for s, h, *terms in rows:
        require(0 <= s < 128 and h >= 0 and 0 not in terms, (s, h, terms))
        subtract_square(s, h, [(abs(t), 0, 1 if t > 0 else -1) for t in terms])

    # For a(q)=sum a_j q^j, b_l=sum_{j<=l} a_j C(12-j,l-j) gives
    # a(q)=sum b_l q^l (1-q)^(12-l). Retain strict endpoint witnesses.
    nonzero = forests = connected = 0
    require(len(residual) == 3**7, "incorrect number of monomials")
    for (s, d), poly in residual.items():
        require(all(0 <= j <= 12 for j in poly), ("degree", poly))
        b = [sum(c * comb(12-j, l-j) for j, c in poly.items() if j <= l)
             for l in range(13)]
        require(min(b) >= 0, (pair, s, d, b))
        nonzero += any(b)
        connected += b[0] > 0
        degree = s.bit_count() + 2*d.bit_count()
        for l, coefficient in enumerate(b):
            if coefficient:
                require(l + degree >= 8, ("forest scaling", s, d, l))
                forests += l + degree == 8
    require(connected and forests, ("missing strictness witness", pair))
    return nonzero, forests, connected


if __name__ == "__main__":
    print("Graph    pair    orbit  extra-squares  nonzero  forest  connected")
    for name, (edges, cases) in CASES.items():
        sizes = orbit_sizes(edges, cases)
        for pair, rows in sorted(cases.items()):
            nz, forest, conn = verify(edges, pair, rows)
            print(f"{name:7}  {pair}  {sizes[pair]:3}        {len(rows):2}"
                  f"          {nz:4}    {forest:4}    {conn:4}")
    print("PASS. All 72 pairs covered. Integer arithmetic only.")
