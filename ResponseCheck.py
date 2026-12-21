"""Exact certificate for five interior vertices, common mark t >= 2.

All edges of K5 other than 01 have weight one. Z and Q count forests
omitting and using 01, respectively, with the factor for 01 suppressed.
On H = K5 - 0 the tested negative shift is x = -Z/Q at vertex 1.
"""
from itertools import combinations
from math import prod

from sympy import Matrix, Poly, diag, expand, symbols, trace, zeros


def check(condition, message):
    if not condition:
        raise ArithmeticError(message)


def forests(n, skip_edge=False):
    edges = list(combinations(range(n), 2))
    if skip_edge:
        edges.remove((0, 1))
    for k in range(n):
        for chosen in combinations(edges, k):
            labels = list(range(n))
            for i, j in chosen:
                if labels[i] == labels[j]:
                    break
                labels = [labels[i] if v == labels[j] else v for v in labels]
            else:
                yield [[i for i, v in enumerate(labels) if v == j]
                       for j in sorted(set(labels))]


def masses(t):
    z, q = 0, 0
    for forest in forests(5, True):
        factors = [1+t*len(tree) for tree in forest]
        z += prod(factors)
        j = next(j for j, tree in enumerate(forest) if 0 in tree)
        k = next(k for k, tree in enumerate(forest) if 1 in tree)
        if j != k:
            q += (factors[j]+factors[k]-1)*prod(
                v for i, v in enumerate(factors) if i not in (j, k))
    return expand(z), expand(q)


def shifted_form(t, x):
    # H has its vertices in the order 1, 2, 3, 4.
    m = Matrix([t+x, t+1, t+1, t+1])
    p = Matrix([0, 1, 1, 1])
    directions = [diag(*p), p*p.T]
    rho, first = 0, zeros(4)
    mixed = [zeros(4), zeros(4)]
    for partition in forests(4):
        rows = Matrix([[int(i in tree) for i in range(4)] for tree in partition])
        factors = [1+a for a in rows*m]
        rho += prod(factors)
        first += rows.T*diag(*[prod(factors[:i]+factors[i+1:])
                               for i in range(len(factors))])*rows
        for i, j in combinations(range(len(factors)), 2):
            a, b = rows[i, :].T, rows[j, :].T
            weight = prod(v for k, v in enumerate(factors) if k not in (i, j))
            # Mixed derivative of the tree-block determinant.
            for k, W in enumerate(directions):
                mixed[k] += weight*((a.T*W*a)[0]*b*b.T+(b.T*W*b)[0]*a*a.T
                                    -(a.T*W*b)[0]*(a*b.T+b*a.T))
    rho = expand(rho)
    first = first.applyfunc(expand)
    B, K = [first*trace(first*W)-rho*T for T, W in zip(mixed, directions)]
    return ((-x-1)*B-K+first*p*p.T*first).applyfunc(expand)


def main():
    t, x, u = symbols("t x u")
    z, q = masses(t)
    # K[m] = t times the mark derivative of q/z.
    sign = Poly(q*z.diff(t)-z*q.diff(t), t).exquo(Poly(t, t))
    check(min(sign.all_coeffs()) > 0, "strict radial sign")
    print("Z =", z)
    print("Q =", q)
    print("Smallest coefficient of (Q Z' - Z Q') / t:", min(sign.all_coeffs()))
    for value in (2, 3):
        s = (z/q).subs(t, value)
        check(1 < s < 4, "outside the single-neighbourhood bound")
        print(f"t = {value}, s = {s}")
    raw = shifted_form(t, x)

    def clear(entry):
        poly = Poly(entry, x)
        check(poly.degree() <= 3, "degree of cleared response")
        return expand(sum(poly.nth(j)*(-z)**j*q**(3-j) for j in range(4)))

    cert = raw.applyfunc(clear).subs(t, u+2)
    check(cert == cert.T, "symmetry")
    for k, expected in enumerate([(17, 24), (36, 20), (55, 16), (74, 12)], 1):
        minor = Poly(cert[:k, :k].det(method="domain-ge"), u)
        result = minor.degree(), min(minor.all_coeffs())
        check(result == expected and result[1] > 0, f"minor {k}")
        print(f"Minor {k}, degree {result[0]}, smallest coefficient {result[1]}.")


if __name__ == "__main__":
    main()
