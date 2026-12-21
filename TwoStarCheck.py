"""Exact integer coefficients for the two-parameter family in the cubic test."""
from fractions import Fraction
from itertools import combinations, product
from math import factorial

from sympy import Poly, symbols

from FourSegmentsCheck import table

if not __debug__:
    raise RuntimeError("Checks require assertions")

lam, z = symbols("lam z")


def Q(x):
    return sum(i*j for i, j in combinations(x, 2))


def B(x, y):
    return sum((sum(x)-i)*j for i, j in zip(x, y))


def positive(label, polys, rectangles, shift=0):
    """Check strict positivity and the exact support of each polynomial."""
    assert len(polys) == len(rectangles)
    counts = []
    for p, (low, high, height) in zip(polys, rectangles):
        if shift:
            p = p.shift_list([shift, 0])
        assert p.domain.is_ZZ and min(p.coeffs()) > 0
        assert set(p.monoms()) == set(product(range(low, high+1), range(height+1)))
        counts.append(len(p.terms()))
    print(label, counts)


def evaluate(Z):
    """Return g^4 times the ten table entries at the given Z."""
    m = [30, 3, 3, 1, 5]
    g = 116*Z-570
    x = [Fraction(60*Z+450, g), 0, 0, 1, Fraction(37*Z+180, g)]
    den, rows = table(m, [30, 5, 0], [0, 5, Z], 1, x)
    vals = []
    for tab in rows:
        for row in zip(*tab):
            assert all(c*g**4 % den == 0 for c in row)
            vals.append(Poly.from_dict({(i, 0): c*g**4//den
                                        for i, c in enumerate(row)}, lam, z))
    return vals


def tables():
    """Interpolate the degree-five polynomials in Z-8 by finite differences."""
    values = [evaluate(8+i) for i in range(6)]
    polys = []
    for row in zip(*values):
        p = 0
        mon = Poly(1, lam, z)
        for i in range(6):
            p += row[0].exquo_ground(factorial(i))*mon
            row = [b-a for a, b in zip(row, row[1:])]
            mon *= Poly(z-i, lam, z)
        # Substitute Z-8 = 12z/(1+z) and clear the common denominator.
        polys.append(sum(Poly(c*lam**i*(12*z)**j*(1+z)**(5-j), lam, z)
                         for (i, j), c in p.terms()))
    return polys[:5], polys[5:]


def check():
    U, V = tables()
    n, *X, R = U
    h, *Y, T = V
    v = [n*b-h*a for a, b in zip(X, Y)]
    d = n*T-h*R
    q = Q(v)
    positive("Direction", [v[0], v[1], v[0]+v[2], v[1]+v[2], q],
             [(2, 7, 10)]*4+[(4, 14, 20)])
    for u in (Poly(0, lam, z), -v[2]):
        A = B(X, v)+n*(u-d)
        M = [2*q*a-A*b-2*n*u*u*int(i == 2) for i, (a, b) in enumerate(zip(X, v))]
        E = 4*q*(n*R-Q(X))+(A-n*u)**2-(n*u)**2
        F = 2*n*M[0]*M[1]*M[2]-E*(q*E+Q(M))
        positive("u = 0" if u.is_zero else "u = -v3", M+[F],
                 [(5, 19, 25)]*2+[(6, 19, 25), (16, 61, 80)])
    positive("Balancing obstruction for lambda >= 1",
             [-v[2], v[1]*X[0]-v[0]*X[1], -X[1]*(v[0]+v[2])-X[0]*v[2]],
             [(0, 7, 10), (0, 12, 15), (0, 12, 15)], shift=1)


if __name__ == "__main__":
    print("Verified support rectangles, with the following positive coefficient counts.")
    check()
