"""Exact large-activity checks by two independent calculations.

The forest calculation merges labelled components, retaining every edge
subset that is a forest. The electrical calculation uses only Laplacians,
harmonic extension and positive principal minors. All graph activities
and every comparison are rational. Run with Python 3 and SymPy.
"""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations

from sympy import Matrix, zeros


def merge(labels, edge):
    i, j = edge
    x, y = labels[i], labels[j]
    if x == y:
        return None
    x, y = min(x, y), max(x, y)
    return tuple(x if z == y else z for z in labels)


def leading_direct(n, weights, e, f):
    # Neither of the two marked edge weights enters the Rayleigh
    # difference. T uses both, so compute it in the same enumeration.
    states = {tuple(range(n)): 1}
    for edge, w in weights.items():
        if edge in (e, f):
            continue
        nxt = defaultdict(int, states)
        for labels, mass in states.items():
            new = merge(labels, edge)
            if new is not None:
                nxt[new] += w * mass
        states = nxt
    z, a, b, u = (Counter() for _ in range(4))
    for labels, mass in states.items():
        d = n - len(set(labels))
        with_e = merge(labels, e)
        z[d] += mass
        if with_e is not None:
            a[d] += mass
            if merge(with_e, f) is not None:
                u[d] += mass
        if merge(labels, f) is not None:
            b[d] += mass
    T = (z[n-1] + weights[e]*a[n-2] + weights[f]*b[n-2]
         + weights[e]*weights[f]*u[n-3])
    for j in range(2*n-3):
        power = 2*n-4-j
        coeff = sum(a[d]*b[power-d] - z[d]*u[power-d] for d in range(n))
        if coeff:
            return j, coeff, T
    raise AssertionError("zero Rayleigh difference within a block")


def leading_electrical(n, weights, e, f):
    L = zeros(n)
    for (i, j), w in weights.items():
        L[i, i] += w
        L[j, j] += w
        L[i, j] -= w
        L[j, i] -= w
    ground = f[1]
    free = [v for v in range(n) if v != ground]
    D = L.extract(free, free)
    T = D.det()
    G = D.inv().row_insert(ground, zeros(1, n-1)).col_insert(ground, zeros(n, 1))
    v_f = G[:, f[0]] - G[:, f[1]]
    S = list(e)
    B = Matrix([[1, -1], [-1, 1]])
    interior = set()
    for order in range(n):
        # Symmetric, with row sums zero and positive definite on 1^perp.
        assert B == B.T and B*Matrix.ones(len(S), 1) == zeros(len(S), 1)
        assert all(B[:d, :d].det() > 0 for d in range(1, len(S)))
        p = v_f.extract(S, [0])
        if len(set(p)) > 1:
            return order, T*T*(p.T*B*p)[0], T
        potentials = []
        for i, j in combinations(range(len(S)), 2):
            v = G[:, S[i]] - G[:, S[j]]
            assert v[f[0]] == v[f[1]] == 0
            potentials.append((-B[i, j], v))
            interior.update(i for i in range(n) if v[i])
        assert set(S) <= interior and interior.isdisjoint(f)
        I = sorted(interior)
        layer = [(i, j) for i, j in weights if i in interior or j in interior]
        boundary = sorted({v for edge in layer for v in edge} - interior)
        m = len(boundary)
        assert m >= 2
        H = zeros(n, m)
        for i, x in enumerate(boundary):
            H[x, i] = 1
        harmonic = -L.extract(I, I).inv()*L.extract(I, boundary)
        for i, x in enumerate(I):
            H[x, :] = harmonic[i, :]
        h = H[S[0], :]
        assert all(H[x, :] == h for x in S)
        B = zeros(m)
        for gamma, v in potentials:
            for i, j in layer:
                r = v[j]*(H[i, :]-h) - v[i]*(H[j, :]-h)
                B += gamma*weights[i, j]*(r.T*r)
        S = boundary
    raise AssertionError("transmission did not terminate")


def check(n, weights, e, f, name=None):
    direct = leading_direct(n, weights, e, f)
    predicted = leading_electrical(n, weights, e, f)
    assert direct == predicted and direct[1] > 0, (weights, e, f, direct, predicted)
    if name:
        j, coeff, T = direct
        print(f"{name} | vertices {n} | edges {len(weights)} | "
              f"j {j} | H_j {coeff} | T {T}", flush=True)
    return direct[0]


def block(n, weights):
    # Test connectivity after deleting each vertex.
    adj = [0]*n
    for i, j in weights:
        adj[i] |= 1 << j
        adj[j] |= 1 << i
    if any(x.bit_count() < 2 for x in adj):
        return False
    for omit in range(n):
        unused = ((1 << n) - 1) ^ (1 << omit)
        todo = unused & -unused
        while todo:
            v = todo & -todo
            unused ^= v
            todo = (todo | adj[v.bit_length()-1]) & unused
        if unused:
            return False
    return True


def small(n, e, f):
    remaining = [x for x in combinations(range(n), 2) if x not in (e, f)]
    counts = Counter()
    for mask in range(1 << len(remaining)):
        w = {e: 1, f: 1}
        w.update({x: 1 for i, x in enumerate(remaining) if mask >> i & 1})
        if block(n, w):
            counts[check(n, w, e, f)] += 1
    print(f"All labelled unit blocks n={n}, e={e}, f={f} | "
          f"{counts.total()} | orders {dict(sorted(counts.items()))}", flush=True)


def chain(k):
    n = 2*(k+1)
    w = {edge: 1 for i in range(k) for edge in combinations(range(2*i, 2*i+4), 2)}
    assert check(n, w, (0, 1), (n-2, n-1), f"K4 chain, {k} blocks") == k


def rational():
    # The extra vertex 2 has half the potential of 0 when the probe
    # injects at 0 and extracts at 1. Vertices 3,4,5 have zero potential.
    Q = Fraction
    w = {(0, 1): Q(1, 3), (1, 2): Q(1, 7)}
    for j in (3, 4, 5):
        w[0, j] = Q(j-1, j+1)
        w[2, j] = Q(1, j)
        w[1, j] = w[0, j]+w[2, j]/2
    w[0, 2] = 3*w[1, 2]+sum(w[2, j] for j in (3, 4, 5))
    w.update({(3, 5): Q(2, 7), (4, 5): Q(1, 5)})
    assert check(6, w, (0, 1), (3, 5), "Rational, three contacts") == 1
    for j in (3, 4, 5):
        w[j, 6] = Q(j, j-1)
        w[j, 7] = 2*w[j, 6]
    w[6, 7] = Q(5, 3)
    assert check(8, w, (0, 1), (6, 7), "Rational, two layers") == 2


if __name__ == "__main__":
    for k in range(1, 5):
        chain(k)
    rational()
    for n in range(3, 7):
        small(n, (0, 1), (0, 2))
        if n >= 4:
            small(n, (0, 1), (2, 3))
