"""Exact checks of the three-terminal comparison by counting forests."""
from fractions import Fraction as F
from itertools import combinations, permutations

PAIRS = list(combinations(range(3), 2))


def forest_dp(n, edges, marks):
    """Count forests by their components and the mask of selected marks."""
    table = {(tuple(range(n)), 0): F(1)}
    for i, j, w in edges:
        if not w:
            continue
        bit = marks.get((i, j), 0)
        new = table.copy()
        for (state, mask), weight in table.items():
            lo, hi = sorted((state[i], state[j]))
            if lo != hi:
                updated = tuple(lo if k == hi else k for k in state)
                key = updated, mask | bit
                new[key] = new.get(key, 0) + weight*w
        table = new
    return table


def graph(parameters, a):
    X, Y, s, t, q = parameters
    b, c = a+1, a+2
    P = F((1+s)*q+s*sum(Y), t)
    edges = [(a, b, 1), (a, c, P), (b, c, q)]
    for j in range(3):
        edges += [(a, j, X[j]), (b, j, (s+t)*X[j]+s*Y[j]), (c, j, Y[j])]
    return edges


def Q(p):
    return sum(p[i]*p[j] for i, j in PAIRS)


def B(p, v):
    return sum(p[i]*v[j]+p[j]*v[i] for i, j in PAIRS)


def minus(p, r, v):
    return tuple(x-r*y for x, y in zip(p, v))


def pieces(parameters):
    states = forest_dp(6, graph(parameters, 3), {(3, 4): 1})
    U, V = [[F(0)]*5 for _ in range(2)]
    for (state, bit), mass in states.items():
        pairs = [k+1 for k, (i, j) in enumerate(PAIRS) if state[i] == state[j]]
        index = 4 if len(pairs) == 3 else sum(pairs)
        (U, V)[bit][index] += mass
    n = U[0]
    p = tuple(x/n for x in U[1:4])
    sigma = U[4]/n - Q(p)
    *v, d = [n*x-V[0]*y for x, y in zip(V[1:], U[1:])]
    eta = d - B(p, v)
    i, j, k = sorted(range(3), key=lambda h: v[h]/p[h], reverse=True)
    assert v[j] > 0
    direct = tuple(F(h == i) for h in range(3))
    scale = v[i] - v[j]*p[i]/p[j]
    assert scale >= 0
    balanced = minus(v, scale, direct)
    terms = []
    for w, f, m in [(balanced, eta, 1), (direct, 0, scale)]:
        tau = min(x/y for x, y in zip(p, w) if y > 0)
        P = minus(p, tau, w)
        u = max(0, -min(w))
        H = sum(w)+u
        D = f+2*tau*Q(w)-u
        star = sigma-tau*f-tau*tau*Q(w)
        R = P[j]*P[k]/(P[j]+P[k]) if P[j]+P[k] else 0
        assert min(P) == P[i] == 0 and Q(w) >= 0 and H > 0 and D >= 0
        assert all(w[l]+w[r] >= 0 for l, r in PAIRS)
        assert star <= D/H+(w[i]/H)**2*R
        terms.append((P, w, H, D, star, m))
    return terms, v[k] < 0, i


def comparison(left, right, h):
    P, v, H, D, s, m = left
    T, w, K, E, t, n = right
    Z = tuple(x+y+z for x, y, z in zip(P, T, h))
    value = (H+B(Z, v)+D)*(K+B(Z, w)+E)-(1+sum(Z)+Q(Z)+s+t)*B(v, w)
    assert value >= 0
    return value*m*n


def check(left, right, h):
    edges = graph(left, 3) + graph(right, 6)
    edges += [(i, j, w) for (i, j), w in zip(PAIRS, h)]
    counts = [0]*4
    for (_, mask), weight in forest_dp(9, edges, {(3, 4): 1, (6, 7): 2}).items():
        counts[mask] += weight
    delta = counts[1]*counts[2]-counts[0]*counts[3]
    A, s, i = pieces(left)
    C, t, j = pieces(right)
    assert sum(comparison(x, y, h) for x in A for y in C) == delta
    return s, t, i == j


if __name__ == "__main__":
    examples = [
        ((0, 0, 3), (2, 2, 0), 2, 4, 0),
        ((2, 40, 0), (20, 20, 2), F(1, 80), 40, F(1, 20)),
        ((1, 3, 5), (4, 2, 2), 1, 3, 1),
        ((3, 2, 1), (1, 2, 3), F(1, 3), F(2, 5), 2),
    ]
    cases = set()
    num = 0
    for left, right in combinations(examples, 2):
        X, Y, *rest = right
        for k, perm in enumerate(permutations(range(3))):
            permuted = tuple(X[i] for i in perm), tuple(Y[i] for i in perm), *rest
            h = (0, 0, 0) if k % 2 == 0 else (2, 3, F(1, 7))
            cases.add(check(left, permuted, h))
            num += 1
    assert len({(s+t, same) for s, t, same in cases}) == 6
    print(f"Nine-vertex determinants checked by direct forest counts: {num}")
    print(f"Nonnegative summands checked before recombination: {4*num}")
    print("Both pivot alignments checked with zero, one and two negative rates.")
