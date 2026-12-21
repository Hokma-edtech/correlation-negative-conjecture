"""Six-coefficient obstruction to positive semidefinite Gram matrices on cycle supports.

Only integer coefficient identities and equality in Cauchy-Schwarz are used.
The graph is the eight-vertex Möbius ladder. Marks are 01 and 23.
"""
from collections import Counter
from functools import cache

EDGES = [(0, 2), (1, 3), (0, 7), (1, 6), (2, 5), (3, 4),
         (4, 6), (4, 7), (5, 6), (5, 7)]
FULL = (1 << len(EDGES)) - 1


@cache
def table(mask):
    parent = list(range(8))
    for i, (a, b) in enumerate(EDGES):
        if mask >> i & 1:
            u, v = parent[a], parent[b]
            if u == v:
                return (0, 0, 0, 0)
            parent = [u if x == v else x for x in parent]
    a, b, c, d = parent[:4]
    e, f = a != b, c != d
    return (1, int(e), int(f), int(e and f and {a, b} != {c, d}))


def submasks(mask):
    s = mask
    while True:
        yield s
        if s == 0:
            return
        s = (s - 1) & mask


LETTERS = "abuvwxpqrs"


def mask(word):
    return sum(1 << LETTERS.index(k) for k in word)


def word(bits):
    return "".join(k for i, k in enumerate(LETTERS) if bits >> i & 1)


@cache
def core(bits):
    accepted = (1, 1, 1, 0)
    if table(bits) != accepted:
        return 0
    return sum(1 << k for k in range(len(EDGES))
               if (bits >> k) & 1 and table(bits ^ (1 << k)) != accepted)


CYCLES = [mask(w) for w in ("ab", "avxp", "uvwxqr", "buwpqr", "buws", "uvwxps", "avxqrs")]


def coefficient(p, d):
    left = right = diagonal = 0
    cross = Counter()
    for i in submasks(p):
        n, e, _, _ = table(i | d)
        _, _, f, b = table((p ^ i) | d)
        left += e * f
        right += n * b
        for s in submasks(p ^ i):
            # The three parts are s, i and j = p ^ s ^ i.
            a = core(i | s | d)
            c = core((p ^ i) | d)
            if not a or not c or (a & c & s) != s:
                continue
            if a == c:
                diagonal += 1
            else:
                x, y = sorted((CYCLES.index(a) + 1, CYCLES.index(c) + 1))
                cross[f"{x}{y}{word(s)}"] += 1
    assert all(n % 2 == 0 for n in cross.values())
    return left, right, diagonal, Counter({k: v // 2 for k, v in cross.items()})


def verify():
    assert {core(b) for b in range(FULL + 1)} == set(CYCLES) | {0}
    last = {"13": 1, "16": 1, "25": 4, "12a": 10, "17a": 1, "14b": 1,
            "15b": 10, "24p": 1, "47qr": 1, "57s": 1}
    rows = [
        ("abr", "uwpq", 4, 2, 0, {"14b": 1}),
        ("abs", "vxqr", 4, 2, 0, {"17a": 1}),
        ("abwxps", "uv", 36, 20, 4, {"16": 1, "25": 1, "12a": 2, "15b": 2}),
        ("bvxpqr", "uw", 32, 34, 0, {"34qr": 1}),
        ("auwqrs", "vx", 32, 34, 0, {"37qr": 1}),
        (LETTERS, "", 372, 298, 28, last),
    ]
    for p, d, l, r, z, expr in rows:
        assert coefficient(mask(p), mask(d)) == (l, r, z, expr)
        print(p, d or "-", l, r, z, " ".join(f"{expr[k]}*{k}" for k in sorted(expr)))
    # The first three rows saturate their upper bounds. The next two force
    # [34]qr = [37]qr = -1, so [47]qr = 1 for unit vectors.
    forced = set().union(*(row[-1] for row in rows[:3])) | {"47qr"}
    minimum = sum(v if k in forced else -v for k, v in last.items())
    assert z + 2 * minimum == 78 > l - r == 74
    print("Full singleton coefficient is 74. Cycle Gram lower bound is 78.")


if __name__ == "__main__":
    verify()
