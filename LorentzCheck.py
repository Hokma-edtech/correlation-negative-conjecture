"""Integer checks for the two copies of the shifted family."""
from fractions import Fraction
from itertools import combinations, permutations
from sympy import Poly, symbols
from FourSegmentsCheck import PAIRS, kernel, table

if not __debug__:
    raise RuntimeError("Checks require assertions")

lam, u, w = symbols("lam u w")


def evaluate(U):
    """Multiply each table by (2+U)*224^6 to clear denominators."""
    s = 224*(2+U)
    m = [0, (2+U)*s//2, s//32, 3*s//(32*(2+U)), 17*s//14]
    y = [s//16, 0, s//32]
    z = [s//2, 8*s, 0]
    x = [0, s//2, 0, m[3], 0]
    den, rows = table(m, y, z, 0, x)
    assert den == 1
    result = []
    for tab in rows:
        for row in zip(*tab):
            coeffs = [Fraction(c*(2+U)*224**6, s**i) for i, c in enumerate(row)]
            assert all(t.denominator == 1 for t in coeffs)
            result.append(Poly.from_dict({(i, 0): int(c) for i, c in enumerate(coeffs)},
                                         lam, u))
    return result


def tables():
    # Only AC and B2 depend on u. After clearing, the degree is at most two.
    result = []
    for a, b, c in zip(*(evaluate(i) for i in range(3))):
        result.append(a+(b-a)*Poly(u, lam, u)
                      +(a+c-2*b).exquo_ground(2)*Poly(u*(u-1), lam, u))
    return result[:5], result[5:]


def Q(p):
    return sum(x*y for x, y in combinations(p, 2))


def B(p, v):
    return sum((sum(p)-a)*b for a, b in zip(p, v))


def subst(p, low, high, degree):
    """Substitute (low + high*t)/(8*(1+t)), clearing to the given degree."""
    assert p.degree(lam) <= degree
    result = Poly(0, lam, u)
    for i in range(degree+1):
        h = Poly.from_dict({(0, b): c for (a, b), c in p.terms() if a == i}, lam, u)
        result += h*Poly((low+high*lam)**i*(8*(1+lam))**(degree-i), lam, u)
    return result


def middle(U, V):
    n, *X, R = U
    h, *Y, T = V
    v = [n*b-h*a for a, b in zip(X, Y)]
    d = n*T-h*R
    q = Q(v)
    H = v[0]+v[2]
    E = n*d-B(X, v)
    A = [2*q*x+E*a for x, a in zip(X, v)]
    S = 4*q*(n*R-Q(X))+E**2
    L = 4*q*Q(X)+n*n*d*d-B(X, v)**2
    tests = [v[0], v[2], -v[1], v[0]+v[1], v[2]+v[1], 50*q-9*H**2,
             4*q*n*n-100*S, sum(A), L]
    degrees = [(7, 3)]*5+[(14, 6), (23, 10), (19, 8), (24, 10)]
    for p, (i, j) in zip(tests, degrees):
        t = subst(p, 1, 16, i)
        assert t.domain.is_ZZ and t.degree_list() == (i, j)
        assert len(t.terms()) == (i+1)*(j+1) and min(t.coeffs()) > 0
    print("Middle interval, full rectangles", degrees)


def small(U, V):
    W = [subst(U[i]*V[j]-V[i]*U[j], 0, 1, 11) for i, j in PAIRS]
    A = [Poly.from_dict({(i, j, 0): c for (i, j), c in p.terms()}, lam, u, w)
         for p in W]
    total = 0
    for perm in permutations([1, 2, 3]):
        p = (0,)+perm+(4,)
        B = []
        for i, j in PAIRS:
            a, b = p[i], p[j]
            t = W[PAIRS.index(tuple(sorted((a, b))))]
            B.append((1 if a < b else -1)*Poly.from_dict(
                {(r, 0, s): c for (r, s), c in t.terms()}, lam, u, w))
        counts = []
        for h, terms in sorted(kernel().items()):
            if sum(h) > 1:
                continue
            P = sum(c*A[i]*B[j] for i, j, c in terms)
            assert P.domain.is_ZZ and min(P.coeffs()) > 0
            counts.append(len(P.terms()))
        assert len(counts) == 4
        print("Small scales", perm, counts)
        total += sum(counts)
    print("Total positive coefficients", total)


if __name__ == "__main__":
    U, V = tables()
    middle(U, V)
    small(U, V)
