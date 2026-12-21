"""Exact check of the five-edge obstruction to the local path identity."""

from itertools import product
from math import prod

from sympy import Rational, Symbol, diff, expand, sympify


def check(actual, expected):
    if actual != expected:
        raise ArithmeticError(f"Expected {expected}, obtained {actual}")


def main():
    # Vertices 0 and 1 are the left and right poles.
    edges = [(0, 2), (2, 3), (3, 4), (4, 1), (2, 1)]
    s = Symbol("s")
    marks = [0, 0, 1, 1, s]
    count = D = X = Y = H = total = 0
    left = right = full_left = full_right = 0

    for bits in product((False, True), repeat=len(edges)):
        labels = list(range(5))
        for take, (i, j) in zip(bits, edges):
            if take:
                if labels[i] == labels[j]:
                    break  # Adding this edge would close a cycle.
                labels = [labels[i] if c == labels[j] else c for c in labels]
        else:
            count += 1
            L, R = labels[:2]
            mass = {c: 0 for c in labels}
            for c, m in zip(labels, marks):
                mass[c] += m
            w = prod(1 + mass[c] for c in mass if c not in (L, R))
            total += prod(1 + m for m in mass.values())
            if L == R:
                H += w
            else:
                D += w
                X += w * mass[L]
                Y += w * mass[R]
                left += w * int(labels[4] == L)
                right += w * int(labels[4] == R)
            if labels[4] == L:
                full_left += w * (1 if L == R else 1 + mass[R])
            if labels[4] == R:
                full_right += w * (1 if L == R else 1 + mass[L])

    check(count, 30)
    check(tuple(map(expand, (D, X, Y, H, total))),
          (44 + 18*s, 13 + 6*s, 19 + 24*s, 11 + 4*s, 104 + 68*s))

    def at_one(expr):
        return sympify(expr).subs(s, 1)

    check(tuple(map(at_one, (left, right, full_left, full_right))), (1, 19, 7, 30))
    x, y, h, F = (poly / D for poly in (X, Y, H, total))
    P, Q = 1 + x + h, 1 + y + h
    d = F - P*Q + h**2 + h
    U, V = left / D, right / D
    a = full_right / D - P*V - h*U
    b = full_left / D - Q*U - h*V
    check((at_one(a), at_one(b)), (Rational(21, 3844), Rational(29, 3844)))

    # For z = e_4 at s = 1, the matrix derivative is twice the mark derivative.
    CC = -2 * (2*diff(h, s) + U*V)
    DD = 2*diff(d - h, s) - 2*(a*V + b*U)
    check((at_one(CC), at_one(DD)), (Rational(25, 1922), Rational(240, 29791)))
    remainder = at_one(DD - 2*a*b/h - (1 - d/h)*CC)
    check(remainder, Rational(-16, 14415))
    print(f"Verified {count} forests. The local path remainder is {remainder}.")


if __name__ == "__main__":
    main()
