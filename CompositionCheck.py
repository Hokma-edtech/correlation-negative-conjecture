"""An integer-polynomial certificate for the Wheatstone bridge response."""

from itertools import combinations
from sympy import Poly, symbols

VARIABLES = symbols("p q r s z")
EDGES = list(combinations(range(4), 2))[1:]
ZERO, ONE = (Poly(t, *VARIABLES) for t in (0, 1))


def check(actual, expected, name):
    if actual != expected:
        raise ArithmeticError(name)


def tables():
    counts = [[[ZERO for _ in range(4)] for _ in range(4)] for _ in range(3)]
    totals = [0, 0]

    def visit(labels, start, weight):
        joined = int(labels[0] == labels[1])
        totals[joined] += 1
        for a in range(4):
            for b in range(4):
                if labels[a] == labels[b]:
                    counts[joined][a][b] += weight
                if not joined and (labels[a] == labels[b] or
                                   {labels[a], labels[b]} == {labels[0], labels[1]}):
                    counts[2][a][b] += weight
        for j in range(start, len(EDGES)):
            a, b = EDGES[j]
            u, v = labels[a], labels[b]
            if u != v:
                nxt = [u if k == v else k for k in labels]
                visit(nxt, j+1, weight * Poly(VARIABLES[j], *VARIABLES))

    visit(list(range(4)), 0, ONE)
    check(totals, [14, 10], "forest counts")
    return counts


def verify():
    sep, con, wired = tables()
    a, b = sep[0][0], con[0][0]
    p, q, r, s, z = (Poly(t, *VARIABLES) for t in VARIABLES)
    x, y = 1+p+r, 1+q+s
    check(a, x*y+z*(x+y-1), "separated mass")
    check(b, p*r*y+q*s*x+z*(p+q)*(r+s), "connected mass")

    def h(j):
        return b*wired[j][0] - a*con[j][0]  # a^2 times h_j

    def k(j, l):
        return (a+b)*wired[j][l] - a*(sep[j][l]+con[j][l])  # a^2 times K_jl

    def entry(j, l):
        base = k(j, 0)*k(l, 1)+k(j, 1)*k(l, 0)-a*a*k(j, l)
        return b*base-2*(a+b)*h(j)*h(l)  # a^4 b times R_jl

    e = p*r*y*(y+z) + z*(p*s*(1+s)+q*r*(1+q))
    f = q*s*x*(x+z) + z*(q*r*(1+r)+p*s*(1+p))
    d = (p*s-q*r)**2 + p*s*(1+p+s)+q*r*(1+q+r)
    check(entry(2, 2), 2*a*a*q*s*e, "first diagonal")
    check(entry(3, 3), 2*a*a*p*r*f, "second diagonal")
    check(entry(2, 3), -2*a**3*p*q*r*s, "mixed entry")
    check(e*f-p*q*r*s*a*a, z*b*d, "determinant factor")
    print("14 separated and 10 connected forests.")
    print("Both masses, three scaled response entries and the determinant factor verified.")


if __name__ == "__main__":
    verify()
