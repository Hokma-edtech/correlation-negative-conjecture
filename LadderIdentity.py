"""Exact polynomial check for the eight-vertex Mobius ladder.

Run with Python 3.9+ and the standard library. No input data are needed.
The two marks are e=01 and f=23. A key (P,D) represents w^P (w^D)^2,
where P and D are disjoint sets of background edges. The verification
uses every ordered forest pair and all selected subsets of every cycle.
"""
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations
from math import prod

EDGES = dict(zip("efabuvwxpqrs", ("01", "23", "02", "13", "07", "16",
                                "25", "34", "46", "47", "56", "57")))
INDEX = {name: i for i, name in enumerate(EDGES)}
MARKS = frozenset("ef")
N = frozenset(EDGES) - MARKS
EMPTY = frozenset()


def check(test):
    if not test:
        raise ArithmeticError("Ladder certificate failed")


def subsets(edges):
    ordered = sorted(edges, key=INDEX.get)
    for size in range(len(edges) + 1):
        yield from map(frozenset, combinations(ordered, size))


@lru_cache(None)
def forest(edges):
    labels = {str(i): i for i in range(8)}
    for name in edges:
        x, y = EDGES[name]
        a, b = labels[x], labels[y]
        if a == b:
            return False
        for vertex, label in labels.items():
            if label == b:
                labels[vertex] = a
    return True


def cycle_of(A):
    """Removing an edge breaks the unique cycle exactly on that cycle."""
    return frozenset(k for k in A if forest((A - {k}) | MARKS))


def sign(S, C):
    """Traverse C with its marks. Take one representative per selected path."""
    if S == C:
        return 1
    walk = [("e", 1)]
    vertex = "1"
    remaining = (C | MARKS) - {"e"}
    while remaining:
        k, = (k for k in remaining if vertex in EDGES[k])
        x, y = EDGES[k]
        walk.append((k, 1 if vertex == x else -1))
        vertex = y if vertex == x else x
        remaining = remaining - {k}
    check(vertex == "0")
    selected = S | MARKS
    representatives = []
    for i, (name, _) in enumerate(walk):
        if name not in selected or walk[i - 1][0] in selected:
            continue
        component = []
        while walk[i][0] in selected:
            edge, orientation = walk[i]
            component.append((INDEX[edge], orientation))
            i = (i + 1) % len(walk)
        representatives.append(min(component))
    start = representatives.index((INDEX["e"], 1))
    order = representatives[start:] + representatives[:start]
    inversions = sum(a > b for a, b in combinations(order, 2))
    return (-1)**inversions * prod(orientation for _, orientation in order)


def word(edges):
    return "".join(sorted(edges, key=INDEX.get))


def subtotals():
    """Check the two-colour counts, including the four square patterns."""
    rows = [
        ("abr", "uwpq", (1, 1, 1, 1), (0, 0, 1, 1)),
        ("abwxps", "uv", (9, 9, 9, 9), (0, 6, 6, 8)),
        ("bvxpqr", "uw", (16, 0, 16, 0), (14, 0, 20, 0)),
        (word(N), "", (94, 92, 92, 94), (0, 90, 90, 118)),
    ]
    square_rows = {(0, ""): (20, 24, 18, 32), (0, "a"): (25, 26, 16, 25),
                   (1, "a"): (17, 26, 14, 33), (1, "ab"): (28, 32, 22, 36)}
    for p, d, left, right in rows:
        P, D = frozenset(p), frozenset(d)
        for side, expected in enumerate((left, right)):
            counts = Counter()
            patterns = defaultdict(Counter)
            redmarks = EMPTY if side else frozenset("e")
            for red in subsets(P):
                if not (forest(D | red | redmarks) and
                        forest(D | (P - red) | (MARKS - redmarks))):
                    continue
                key = word(red & {"a", "b"})
                counts[key] += 1
                if P == N:
                    rim = word(red & set("pqrs"))
                    category = {1: 0, 2: 2 if rim in ("ps", "qr") else 1, 3: 3}
                    patterns[key][category[len(rim)]] += 1
            check(tuple(counts[w] for w in ("", "a", "b", "ab")) == expected)
            for (which, key), values in square_rows.items():
                if P == N and side == which:
                    check(tuple(patterns[key][i] for i in range(4)) == values)
    print("All two-colour subtotals agree.")


def verify():
    subtotals()
    all_forests = [A for A in subsets(N) if forest(A)]
    E, F, EF = [[A for A in all_forests if forest(A | m)]
                for m in (frozenset("e"), frozenset("f"), MARKS)]
    delta = Counter()
    for A in E:
        for B in F:
            delta[A ^ B, A & B] += 1
    for A in all_forests:
        for B in EF:
            delta[A ^ B, A & B] -= 1

    # Admissibility and all seven cycles are found directly from the graph.
    groups = defaultdict(list)
    cycles = set()
    for A in set(E).intersection(F).difference(EF):
        C = cycle_of(A)
        cycles.add(word(C))
        for S in subsets(C):
            groups[S].append((A - S, sign(S, C)))
    check(cycles == set("ab avxp uvwxqr buwpqr buws uvwxps avxqrs".split()))
    residue = delta.copy()
    wheel = Counter()
    spokes = Counter()
    for S, terms in groups.items():
        for A, x in terms:
            for B, y in terms:
                key = (S | (A ^ B), A & B)
                residue[key] -= x * y
                if S == frozenset("ab"):
                    wheel[key] += x * y
                    if key == (N, EMPTY):
                        spokes[len(A & set("uvwx"))] += 1
    check({k: v for k, v in residue.items() if v} == {(N, EMPTY): -4})
    check(delta[N, EMPTY] == 74)
    check(spokes == {1: 8, 2: 12, 3: 8})
    check(wheel[N, EMPTY] == 28)
    wheel[N, EMPTY] -= 4
    check(min(wheel.values()) >= 0)
    print("Delta minus all natural signed squares = -4 abuvwxpqrs.")
    print("The wheel term has coefficient 28 at that monomial.")
    print("Its correction has only nonnegative coefficients.")


if __name__ == "__main__":
    verify()
