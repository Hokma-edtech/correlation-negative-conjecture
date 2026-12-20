"""Exact triangle check for the pinned derivative criterion, Section 7.

Uses the polynomial ring ZZ[a,b,c,x,y]. The distinguished vertex is 0.
A symmetric matrix is stored as the triple of entries (11,12,22).
"""

from sympy import ZZ
from sympy.polys.rings import ring


ring5, a, b, c, x, y = ring("a,b,c,x,y", ZZ)
d = a*b + b*c + c*a
Q = (1+x)*(1+y)*(1+a+b) + (c+d)*(1+x+y)
P = (1+x)*(1+y) + a*(1+y) + b*(1+x) + c*(1+x+y) + d
v = (a*(1+y)+d, b*(1+x)+d)


def count(z):
    """Return rho and the three off-diagonal numerators rho M_ij."""
    marks = (z, x, y)
    edges = ((0, 1, a), (0, 2, b), (1, 2, c))
    totals = [ring5.zero] * 4
    for mask in range(8):
        labels = [0, 1, 2]
        weight = ring5.one
        for k, (i, j, w) in enumerate(edges):
            if (mask >> k) & 1:
                left, right = labels[i], labels[j]
                if left == right:
                    break
                weight *= w
                labels = [left if s == right else s for s in labels]
        else:
            factors = {s: ring5.one for s in labels}
            for j, s in enumerate(labels):
                factors[s] = factors[s] + marks[j]
            total = weight
            for f in factors.values():
                total = total*f
            totals[0] += total
            for k, (i, j, _) in enumerate(edges, start=1):
                if labels[i] == labels[j]:
                    val = weight
                    for s, f in factors.items():
                        if s != labels[i]:
                            val = val*f
                    totals[k] += val
    return tuple(totals)


def det(matrix):
    return matrix[0]*matrix[2] - matrix[1]**2


def positive(name, poly):
    if not poly or min(poly.values()) <= 0:
        raise ArithmeticError(name)
    print(name, len(poly), min(poly.values()), max(poly.values()))


def check():
    # Each entry is affine in z, so checking its values at 0 and 1 is exact.
    for z in (0, 1):
        if count(z) != (Q+z*P, v[0], v[1], c*(1+z)+d):
            raise ArithmeticError("Triangle enumeration")
    print("All seven forests and the four affine numerators verified.")
    u = [Q.diff(s)*P-Q*P.diff(s) for s in (x, y)]
    off = (c+d)*P-c*Q
    R = (u[0]-v[0]**2, off-v[0]*v[1], u[1]-v[1]**2)
    T = tuple(2*u[i]*P.diff(s)-P*u[i].diff(s)
              for i, s in [(0, x), (0, y), (1, y)])
    if T[1] != 2*u[1]*P.diff(x) - P*u[1].diff(x):
        raise ArithmeticError("T is not symmetric")
    print("Polynomial, monomials, minimum and maximum nonzero coefficients")
    dR, dT = det(R), det(T)
    labels = "R11 R12 R22 T11 T12 T22 u1 u2 detR detT".split()
    for name, value in zip(labels, list(R)+list(T)+u+[dR, dT], strict=True):
        positive(name, value)
    # Principal minors of 2P T^{-1} - R^{-1} - diag(x/u1,y/u2).
    B = tuple(2*P*t*dR-r*dT for t, r in zip(T, R))
    first = B[2]*u[0]-x*dR*dT
    second = B[0]*u[1]-y*dR*dT
    positive("first diagonal", first)
    positive("second diagonal", second)
    trace = R[0]*T[2]+R[2]*T[0]-2*R[1]*T[1]
    determinant = ((4*P**2*dR+dT-2*P*trace)*u[0]*u[1]
                   - x*u[1]*B[0] - y*u[0]*B[2] + x*y*dR*dT)
    positive("determinant", determinant)
    print("Triangle certificate verified.")


if __name__ == "__main__":
    check()
