"""Check the pinned derivative against the exact table, without cubic centering."""
from sympy import Rational, factor, symbols
from MatrixOppositeCheck import counts, join


def check():
    h = symbols("h")
    masses = counts()
    for state, mass in list(masses.items()):
        new = join(state, (0, 1))
        if new is not None:
            masses[new] += mass * h
    g = x = y = z = t = 0
    for (_, a, b, c), mass in masses.items():
        if a == b == c:
            t += mass
        elif a == b:
            x += mass
        elif a == c:
            y += mass
        elif b == c:
            z += mass
        else:
            g += mass
    theta = Rational(1749530, 29791)
    lam = Rational(27344655, 3694084)
    a = Rational(38444032, 3844)
    residual = z/g - t/g + (x*y + y*z + z*x)/g**2
    assert factor(residual - a + theta/g - lam/g**2) == 0
    assert g.diff(h) == 1 and g.subs(h, 0) > 1 and theta > 2*lam > 0
    print("g =", g, "theta =", theta, "lambda =", lam)


if __name__ == "__main__":
    check()
