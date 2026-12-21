"""Exact half-line checks for adding two direct cross edges.

Call check_pairs(n, edges) with vertices 0,...,n-1, positive rational
activities (u,v,w), and the four marked endpoints first. The background
contains none of the four direct cross edges or the two marked edges.
"""
from itertools import combinations
from pathlib import Path

from sympy import Poly, QQ, Rational, symbols

S, T = symbols("s t")
CROSS = ((0, 2), (0, 3), (1, 2), (1, 3))
E, F = (0, 1), (2, 3)


def join(partition, edge):
    i, j = edge
    a, b = sorted((partition[i], partition[j]))
    if a == b:
        return None
    return tuple(a if c == b else c for c in partition)


def table(n, edges):
    """Sum acyclic subsets, merging identical connectivity states."""
    assert n >= 4
    states = {tuple(range(n)): 1}
    for i, j, weight in edges:
        assert 0 <= i < n and 0 <= j < n and max(i, j) >= 4
        w = Rational(weight)
        assert w >= 0
        w = int(w) if w.q == 1 else w
        for part, mass in list(states.items()):
            new = join(part, (i, j))
            if new is not None:
                states[new] = states.get(new, 0) + mass * w
    out = {}
    for part, mass in states.items():
        key = part[:4]
        out[key] = out.get(key, 0) + mass
    return out


def sample_cells(polys):
    """One rational sample in every open cell in (0,infinity)."""
    product = Poly(S, S, domain=QQ)
    for p in polys:
        if not p.is_zero:
            product *= p
    product = product.sqf_part()
    eps = Rational(1, 2)
    while True:
        roots = [interval for interval, _ in product.intervals(eps=eps, inf=0)]
        assert roots[0] == (0, 0)
        if all(a[1] < b[0] for a, b in zip(roots, roots[1:])):
            break
        eps /= 16
    return [(a[1] + b[0]) / 2 for a, b in zip(roots, roots[1:])] + [roots[-1][1] + 1]


def check_pairs(n, edges):
    """Return the partition table and certificates indexed by edge pairs."""
    masses = table(n, edges)

    def addable(*edges):
        total = 0
        for part, mass in masses.items():
            for edge in edges:
                part = join(part, edge)
                if part is None:
                    break
            else:
                total += mass
        return total

    certificates = {}
    for g, h in combinations(CROSS, 2):
        def z(*forced):
            return (addable(*forced) + S * addable(*forced, g)
                    + T * addable(*forced, h) + S*T * addable(*forced, g, h))

        delta = Poly(z(E)*z(F) - z()*z(E, F), T)
        assert delta.degree() <= 2
        a, b, c = [Poly(delta.nth(i), S, domain=QQ) for i in (2, 1, 0)]
        disc = 4*a*c - b*b
        assert max(a.degree(), b.degree(), c.degree()) <= 2
        if set(g).intersection(h):
            assert a.degree() <= 0 and b.degree() <= 1
        else:
            assert disc.degree() == 4 and disc.LC() < 0
        samples = sample_cells((a, b, c, disc))
        negative = []
        for s in samples:
            assert a.eval(s) >= 0 and c.eval(s) >= 0
            if b.eval(s) < 0:
                assert disc.eval(s) >= 0
                negative.append(s)
        # A strict violation, even at zero or another root, would persist
        # on an open cell by continuity.
        certificates[g, h] = (a, b, c, disc, samples, negative)
    return masses, certificates


def verify_lean_inputs(masses):
    """Reconstruct the 11 four-count records used in EightVertices.lean."""
    text = Path(__file__).with_name("EightVertices.lean").read_text(encoding="utf8")
    data = "".join(text.split())

    def counts(edges):
        totals = []
        for marks in ((), (E,), (F,), (E, F)):
            total = 0
            for key, mass in masses.items():
                for edge in edges + marks:
                    key = join(key, edge)
                    if key is None:
                        break
                else:
                    total += mass
            totals.append(str(total))
        return "⟨" + ",".join(totals) + "⟩"

    labels = dict(zip("xyzw", CROSS))
    expected = ["defbase:Masses:=" + counts(())]
    for name, edge in labels.items():
        expected.append(f"def{name}:Masses:=" + counts((edge,)))
    for x, y in combinations(labels, 2):
        forced = counts((labels[x], labels[y]))
        expected.append(f"def{x}{y}:Table:=⟨base,{x},{y},{forced}⟩")
    for line in expected:
        if data.count(line) != 1:
            raise ArithmeticError("Inconsistent Lean input for " + line)
    print("All 44 input integers in EightVertices.lean agree with the graph counts.")


def example(name, rows, inside):
    n = 4 + len(rows[0])
    edges = [(i, j+4, w) for i, row in enumerate(rows)
             for j, w in enumerate(row) if w] + inside
    masses, cert = check_pairs(n, edges)
    print(name, "background mass", sum(masses.values()), "discrete mass",
          masses[(0, 1, 2, 3)])
    for pair, (a, b, c, disc, samples, negative) in cert.items():
        message = f"  {pair}, cells={len(samples)}, negative b cells={len(negative)}"
        if negative:
            message += f", first sample={negative[0]}"
        print(message)
    if name == "uneven K4":
        verify_lean_inputs(masses)
    return cert


if __name__ == "__main__":
    example("star", [[1], [3], [2], [5]], [])
    example("two centres", [[4, 1], [1, 6], [1, 7], [5, 1]], [(4, 5, 2)])
    cert = example("uneven K4", [[7, 1, 2, 3], [1, 6, 3, 1], [1, 2, 8, 2], [3, 1, 2, 9]],
            [(4, 5, 1), (4, 6, 2), (4, 7, 3), (5, 6, 4), (5, 7, 5), (6, 7, 6)])
    a, b, c, disc, _, _ = cert[((0, 2), (1, 3))]
    assert b.eval(0) == -1023210444344 and disc.eval(0) > 0
    print("At s=0 for 02,13 the linear coefficient is", b.eval(0))
