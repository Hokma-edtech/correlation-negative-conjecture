"""Verify the row changes and the identity on a harmonic triple in integer polynomials.

Run the companion C++ program with one output path and give this script that path.
No numerical sampling is used.
"""
from collections import Counter
from itertools import combinations, product
import sys


def require(test):
    if not test:
        raise ValueError("identity check failed")


def omit_zeros(d):
    return {m: c for m, c in d.items() if c}


def pair(i, j):
    return min(i, j), max(i, j)


def load(path):
    terms = {}
    allowed = set(combinations(range(8), 2)) - {(0, 1), (2, 3)}
    with open(path) as f:
        for line in f:
            c, *tail = map(int, line.split())
            require(len(tail) == 20 and c)
            m = tuple(sorted(zip(tail[::2], tail[1::2])))
            require(set(m) <= allowed and m not in terms)
            require(Counter(tail) == {i: (2 if i < 4 else 3) for i in range(8)})
            terms[m] = c
    require(len(terms) == 3696)
    return terms


def shear(terms, i):
    # Replace every background weight at i by itself plus t times
    # the corresponding weight at its partner. Keys include the t-degree.
    new = Counter()
    for m, c in terms.items():
        positions = [k for k, edge in enumerate(m) if i in edge]
        for mask in (1, 2, 3):
            out = list(m)
            for l, k in enumerate(positions):
                if mask & (1 << l):
                    a, b = out[k]
                    out[k] = pair(i ^ 1, a + b - i)
            new[mask.bit_count(), tuple(sorted(out))] += c
    require(not omit_zeros(new))


def product_poly(*polys):
    out = Counter()
    for terms in product(*(p.items() for p in polys)):
        c, labels = 1, []
        for term, factor in terms:
            c *= factor
            labels.extend(term)
        out[tuple(sorted(labels))] += c
    return omit_zeros(out)


def difference(*polys):
    out = Counter(polys[0])
    for p in polys[1:]:
        out.subtract(p)
    return omit_zeros(out)


def normalized(terms):
    fixed = {(0, 3): 0, (0, 4): 0, (1, 3): 1, (1, 4): 1, (2, 4): 0, (3, 4): -1}
    fixed.update({(i, j): 1 for i in (3, 4) for j in (5, 6, 7)})
    out = Counter()
    for m, c in terms.items():
        for edge in m:
            c *= fixed.get(edge, 1)
        out[tuple(edge for edge in m if edge not in fixed)] += c
    return omit_zeros(out)


def squares():
    def atom(i, j, plus_one=False):
        a = {(pair(i, j),): 1}
        if plus_one:
            a[()] = 1
        return a

    X, Y = atom(0, 2), atom(1, 2)
    x, y, p, t, a = {}, {}, {}, {}, {}
    triples = [(5, 6, 7), (6, 7, 5), (7, 5, 6)]
    for i, j, k in triples:
        a[i], x[i], y[i] = atom(j, k), atom(0, i), atom(1, i, True)
        t[i] = product_poly(atom(j, k, True),
                            difference(product_poly(X, y[i]), product_poly(Y, x[i])))
    for i, j, k in triples:
        p[i] = product_poly(atom(2, i),
                            difference(product_poly(x[j], y[k]), product_poly(x[k], y[j])))
    result = Counter()
    for i, j, k in triples:
        s = difference(t[j], t[k], p[j], p[k])
        result.update(product_poly(a[i], s, s))
    return omit_zeros(result)


def check_classes(target):
    # Each coefficient class in the Lean file is a sum of signed monomials.
    from pathlib import Path
    source = Path(__file__).with_name("HarmonicTriple.lean").read_text()
    labels = {(0, 2): "X", (1, 2): "Y"}
    for i in (5, 6, 7):
        for j, letter in enumerate("xyu"):
            labels[j, i] = letter + str(i)
    names = {v: k for k, v in labels.items()}
    edges = [(6, 7), (5, 7), (5, 6)]
    classes = [[(0,)], [(0, 1)], [(0, 1, 2)], [(0, 0, 1), (0, 0, 2)]]
    full = Counter()
    for index, prefixes in enumerate(classes, 1):
        text = source.split(f"def C{index} (")[1].split(":=")[1].split("theorem")[0]
        text = "".join(text.split()).replace("(", "").replace(")", "")
        for term in text.split("+"):
            c, tail = (-1, term[1:]) if term.startswith("-") else (1, term)
            pairs = []
            for symbol in tail.split("*"):
                if symbol.isdigit():
                    c *= int(symbol)
                elif symbol.endswith("^2"):
                    pairs.extend([names[symbol[:-2]]] * 2)
                else:
                    pairs.append(names[symbol])
            for offset in range(1 if index == 3 else 3):
                shifted = [(i, j if j < 5 else 5 + (j - 5 + offset) % 3) for i, j in pairs]
                for prefix in prefixes:
                    m = shifted + [edges[(k + offset) % 3] for k in prefix]
                    full[tuple(sorted(m))] += c
    require(omit_zeros(full) == target)
    print("The four Lean coefficient classes recover the full normalized polynomial.")


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit("expected a path to the C++ output")
    H = load(sys.argv[1])
    print("Verified multidegree 2,2,2,2,3,3,3,3.")
    for coord in range(4):
        shear(H, coord)
    print("All four polynomial shears verified.")
    target = normalized(H)
    require(target == squares())
    print("Three weighted squares verified. Nonzero normalized terms:", len(target))
    check_classes(target)
