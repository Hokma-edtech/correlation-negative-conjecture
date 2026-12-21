"""Reconstruct the two tables from the graph and check the ten-vertex order."""
from collections import defaultdict
from fractions import Fraction as F
from pathlib import Path
import re
from ast import literal_eval

from NineCheck import PAIRS, forest_dp, graph


def four():
    rows = [(0, 0, 3), (4, 3, 17), (2, 2, 0), (0, 33, 33)]
    edges = [(k+3, j, w) for k, row in enumerate(rows) for j, w in enumerate(row)]
    return edges + [(3, 4, 1), (3, 5, 2), (4, 6, F(33, 16))]


def verify_tables():
    # A forest on n vertices with k components has n-k edges.
    # Delete the weight of the required edge from its monomial.
    polynomials = defaultdict(lambda: defaultdict(F))
    for (state, bit), mass in forest_dp(7, four(), {(3, 4): 1}).items():
        pairs = [k+1 for k, (i, j) in enumerate(PAIRS) if state[i] == state[j]]
        index = 4 if len(pairs) == 3 else sum(pairs)
        degree = 7-len(set(state))-bit
        polynomials[bit, index][degree] += 16*mass
    source = Path(__file__).with_name("FourCap.lean").read_text()
    table = dict(re.findall(r"^def (\w+) : Poly := \[([\d,]+)\]", source, re.M))
    assert len(table) == 10
    for bit, names in enumerate(["nxyzr", "mXYZR"]):
        for k, name in zip([0, 2, 3, 1, 4], names):
            p = polynomials[bit, k]
            assert [p[i] for i in range(max(p)+1)] == list(map(int, table[name].split(",")))
    print("Both scaled tables match FourCap.lean coefficient by coefficient.")


def verify_order():
    right = graph(((0, 0, 3), (2, 2, 0), 2, 4, 0), 7)
    edges = four() + right
    # A single block is needed for n to equal ten.
    for removed in range(10):
        reached = {int(removed == 0)}
        for _ in range(9):
            for i, j, w in edges:
                if w and removed not in (i, j) and (i in reached or j in reached):
                    reached.update([i, j])
        assert len(reached) == 9
    poly = [defaultdict(F) for _ in range(4)]
    for (state, bit), mass in forest_dp(10, edges, {(3, 4): 1, (7, 8): 2}).items():
        poly[bit][10-len(set(state))-bit.bit_count()] += mass
    delta = defaultdict(F)
    for m, n, sign in [(1, 2, 1), (0, 3, -1)]:
        for a, x in poly[m].items():
            for b, y in poly[n].items():
                delta[a+b] += sign*x*y
    assert max(i for i in delta if delta[i]) == 14
    assert delta[14] == 443282666153184
    assert all(delta[i] > 0 for i in range(4, 15))
    print("One ten-vertex block. Rayleigh coefficients at degrees 16, 15, 14:",
          delta[16], delta[15], delta[14])
    print("Order k = 2. All coefficients from degree 4 to degree 14 are positive.")



def verify_family():
    # In the base graph the three edges incident to vertex 6 are tagged
    # and their weights removed. Restore w for each terminal edge and
    # 2*w/(w-1) for the internal edge. Both tables are scaled by w-1.
    from math import comb
    from sympy import Poly, symbols
    t, u = symbols("t u")
    tags = {(3, 4): 1, (4, 6): 2, (6, 1): 4, (6, 2): 8}
    edges = [(i, j, 1 if (i, j) in tags else weight) for i, j, weight in four()]
    coeffs = defaultdict(lambda: defaultdict(int))
    for (state, mask), count in forest_dp(7, edges, tags).items():
        pairs = [k+1 for k, (i, j) in enumerate(PAIRS) if state[i] == state[j]]
        index = 4 if len(pairs) == 3 else sum(pairs)
        deg = 7-len(set(state))-(mask & 1)
        m = (mask >> 2).bit_count()
        # Expand (2+u)^m times either 4+2u or 1+u.
        p = coeffs[mask & 1, index]
        lo, hi = (4, 2) if mask & 2 else (1, 1)
        for k in range(m+1):
            n = int(count)*comb(m, k)*2**(m-k)
            p[deg, k] += lo*n
            p[deg, k+1] += hi*n
    order = [0, 2, 3, 1, 4]
    U, V = [[Poly.from_dict(coeffs[bit, j], (t, u)) for j in order] for bit in range(2)]
    lean = Path(__file__).with_name("FourCapFamily.lean").read_text()
    raw = dict(re.findall(r"^def ([nxyzrmXYZR]) : Table :=\s*(\[[\[\],\d\s]+\])", lean, re.M))
    assert len(raw) == 10
    for name, p in zip("nxyzrmXYZR", U+V):
        table = literal_eval(raw[name])
        check = {(i, j): x for j, row in enumerate(table) for i, x in enumerate(row) if x}
        assert check == p.as_dict()
    print("All ten two-variable inputs match FourCapFamily.lean.")
    n, x, y, z, r = U
    a, b, c, d, e, f, g = [U[i]*V[j]-U[j]*V[i] for i, j in
                           [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4)]]
    Q = a*b+(a+b)*c
    N = a*(d+c)+e*(a+c)+f*(a+b)
    T = a*N+(a+b)*(a*g+e*f)
    tests = [a, b, -e, -f, a+c, b+c, Q, N, T]
    assert all(min(p.coeffs()) > 0 for p in tests)
    assert [len(p.coeffs()) for p in tests] == [27, 27, 29, 22, 27, 27, 89, 89, 200]
    assert [(k, v) for k, v in (-c).terms() if v < 0] == [((6, 4), -256)]
    assert [(-c).nth(i, 4) for i in (5, 7)] == [64, 9984]
    assert (y*c+x*(b+c)).eval({t: 1, u: 31}) == -2983731656802336*8
    print("Two parameters checked from forest counts. Final polynomial: 200 positive coefficients.")



    # Use a second, unscaled interior in the same terminal order.
    from itertools import combinations
    opposite = graph(((0, 0, 3), (2, 2, 0), 2, 4, 0), 3)
    raw = [[0]*5 for _ in range(2)]
    for (state, mark), weight in forest_dp(6, opposite, {(3, 4): 1}).items():
        pairs = [k+1 for k, (i, j) in enumerate(PAIRS) if state[i] == state[j]]
        j = 4 if len(pairs) == 3 else sum(pairs)
        raw[mark][order.index(j)] += weight*t**(6-len(set(state))-mark)
    for label, entries in zip(["other", "otherMark"], raw):
        block = lean.split("def "+label+" : States :=", 1)[1].split("⟩", 1)[0]
        rows = [literal_eval(x) for x in re.findall(r"\[\[([\d,]+)\]\]", block)]
        assert len(rows) == 5
        assert [sum(c*t**i for i, c in enumerate(row)) for row in rows] == entries

    def compatible(A, B):
        return (A[0]*sum(B) + B[0]*sum(A[1:]) +
                sum(A[i]*B[j]+A[j]*B[i] for i, j in combinations([1, 2, 3], 2)))

    O, P = [[Poly(v, t, u) for v in row] for row in raw]
    delta = compatible(U, P)*compatible(V, O)-compatible(U, O)*compatible(V, P)
    lead = 389376*(u+2)**3*(289*u**3+13924*u**2+318125*u+586730)
    coeffs = literal_eval(re.search(r"def leading : List Int := (\[[\d,\s]+\])", lean)[1])
    assert delta.degree(t) == 14
    assert Poly(lead, u) == Poly(delta.as_expr().coeff(t, 14), u)
    assert list(reversed(Poly(lead, u).all_coeffs())) == coeffs
    print("Ten-vertex family: degree 14 for every w >= 2. Leading polynomial verified.")


if __name__ == "__main__":
    verify_tables()
    verify_order()
    verify_family()
