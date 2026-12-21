"""Exact checks of the star integral and split formulas by forest enumeration.

The integral moments I_k are evaluated by their analytic recurrence.
All conductances, counts and polynomial coefficients are rational.
"""

from itertools import combinations
from sympy import Poly, Rational as Q, cancel, diff, expand, symbols

r, t, u, v = symbols("r t u v")


def forests(n, edges):
    """All acyclic subsets with their weights, grouped by size."""
    for length in range(n):
        for subset in combinations(edges, length):
            labels = list(range(n))
            weight = Q(1)
            for i, j, w in subset:
                a, b = labels[i], labels[j]
                if a == b:
                    break
                labels = [a if c == b else c for c in labels]
                weight *= w
            else:
                yield labels, weight


def partition(n, edges):
    return expand(sum(w for _, w in forests(n, edges)))


def check(left, right):
    if cancel(left-right) != 0:
        raise ArithmeticError((left, right))


def integral(poly, X, shift=0):
    """I_k integrates s^{-k} against the unnormalized star factor."""
    p = Poly(poly, r)
    moments = [1+X, Q(1)]
    for k in range(1, p.degree()+shift):
        moments.append((moments[k-1]+(2*k-3)*moments[k])/X**2)
    return sum(coef*moments[k+shift] for (k,), coef in p.terms())


def verify(edges, x, y, f):
    # i=0 is the old endpoint, n is the new vertex a.
    n = len(x)
    k, l = f
    extra = [(k, l, v)]
    moved = [(n, j, w) for j, w in enumerate(x) if w]
    direct = partition(n+1, edges+extra+moved+[(n, 0, y)])
    X = sum(x)
    H = edges+extra+[(0, j, (1+t)*w) for j, w in enumerate(x) if w]
    H += [(i, j, u*x[i]*x[j]) for i, j in combinations(range(n), 2) if x[i]*x[j]]
    Z = partition(n, H)
    at = {t: 0, u: 0}
    N = Z.subs(at)
    check(direct, y*N + ((1+X)*(Z-diff(Z, t))+diff(Z, u)+diff(Z, t, 2)/2).subs(at))
    P = 1-diff(Z, v)/Z
    g = (1+X)-diff(Z, t)/Z
    F = (g*diff(P, t)-diff(P, u)-diff(P, t, 2)/2).subs(at)
    check(F*N**2, N*diff(direct, v)-direct*diff(N, v))

    # The starred edge has activity y. The entire star enters the integral.
    weights = [y]+x[1:]
    total = X+y
    effective = edges+extra+[(i, j, r*weights[i]*weights[j])
        for i, j in combinations(range(n), 2) if weights[i]*weights[j]]
    Zs = weighted = 0
    for labels, w in forests(n, effective):
        Zs += w
        weighted += w*sum(weights[j] for j in range(n) if labels[j] == labels[0])
    check(integral(Zs, total), direct)
    # The numerator of the old-to-new connection probability.
    check(integral(weighted, total, 1), direct-N)


def main():
    examples = [
        ([], [0, 1, 2, 3], 1, (1, 2)),
        ([(0, 1, 3), (1, 3, 1), (2, 3, 1)], [0, 1, 2, 1], 0, (1, 2)),
        ([(0, 2, 1), (2, 3, 1), (3, 4, 1), (4, 1, 1), (2, 1, 1)],
         [0, 0, 1, 1, 1], 0, (2, 4)),
        ([(0, 1, 2), (0, 2, Q(2, 5)), (1, 3, 1), (1, 4, 3), (3, 4, Q(5, 7))],
         [0, Q(2, 9), Q(4, 7), 3, 1], Q(3, 2), (2, 3)),
    ]
    for edges, x, y, f in examples:
        verify(edges, list(map(Q, x)), Q(y), f)
    print(f"Verified {len(examples)} star integrals, inverse entries and split responses.")
    print("All checks treat the tested edge activity as an indeterminate.")


if __name__ == "__main__":
    main()
