"""Verify the opposite-edge obstruction from the uncompressed graph."""
from itertools import combinations

from sympy import Poly

from DirectPairCheck import CROSS, E, F, S, T, join, table


def check():
    x, y, z, w = CROSS
    edges = [(0, 4, 3), (1, 4, 3), (2, 5, 3), (3, 5, 3), (4, 5, 1)]
    factor = 1
    for k, ((i, j), r) in enumerate(((x, 11), (w, 11), (z, 1106)), 6):
        edges.extend([(i, k, 2*r), (k, j, 2*r+1)])
        factor *= 4*r + 2
    masses = table(9, edges)
    assert len(masses) == 15 and all(v % factor == 0 for v in masses.values())
    masses = {k: v // factor for k, v in masses.items()}
    assert masses[0, 0, 0, 0] == 10659055 and masses[0, 1, 2, 3] == 62

    # Forget terminal 0 after increasing the all-connected mass.
    marginal = [0, 0, 0, 0, 3724]
    for (_, i, j, k), weight in masses.items():
        slot = 4 if i == j == k else 1 if i == j else 2 if i == k else 3 if j == k else 0
        marginal[slot] += weight
    assert marginal == [834, 923331, 9309, 1071, 11507575]
    d, a, b, c, r = marginal
    assert d*r-a*b-a*c-b*c == 3171831 > d*c

    def admit(*forced):
        total = 0
        for state, mass in masses.items():
            for edge in forced:
                state = join(state, edge)
                if state is None:
                    break
            else:
                total += mass
        return total

    assert (admit(), admit(E), admit(F), admit(E, F)) == (12438396, 933474, 933474, 70034)
    for g, h in combinations(CROSS, 2):
        if g == x and h != w:
            g, h = h, g

        def count(*forced):
            return (admit(*forced) + S*admit(*forced, g) + T*admit(*forced, h)
                    + S*T*admit(*forced, g, h))

        u = count(E, F)
        shifted = (count(E)*count(F) - (count() + 3724)*u).expand()
        if (g, h) == (x, w):
            assert shifted.subs({S: 1, T: 1}) == -1128
            assert u.subs({S: 1, T: 1}) == 70158
        elif (g, h) == (y, z):
            assert shifted.subs({S: 0, T: 0}) > 0
            assert min(Poly(shifted, S, T).coeffs()) > 0
            assert [[shifted.coeff(S, i).coeff(T, j) for j in range(3)] for i in range(3)] == [
                [2276596, 261916, 288], [5017945020, 10023120, 4960],
                [4707605232, 8507888, 3844]]
        else:
            c, b, a = (shifted.coeff(T, i) for i in range(3))
            assert shifted == (a*T**2 + b*T + c).expand() and a == 519972
            margin = Poly(4*a*c-b**2, S)
            assert min(margin.all_coeffs()) > 0
    print("Five positive shifted families and one strict opposite-edge obstruction verified.")


if __name__ == "__main__":
    check()
