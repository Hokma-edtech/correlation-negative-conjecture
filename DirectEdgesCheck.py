"""Check the direct-edge derivatives on the entire symbolic four-terminal table.

The fifteen initial masses are independent except for discrete mass 1.
The three-terminal inequalities, used for signs, are graph input on paper.
"""
from itertools import combinations, product
from sympy import Symbol, symbols, expand, diff

pairs = list(combinations(range(4), 2))
cross = [(0, 2), (0, 3), (1, 2), (1, 3)]
direct = symbols("p q r s")
discrete = tuple(range(4))


def canonical(part):
    return tuple(part.index(block) for block in part)


def join(part, edge):
    i, j = (part[t] for t in edge)
    if i == j:
        return None
    return canonical(tuple(i if k == j else k for k in part))


def insert(table, edge):
    out = {}
    for part, mass in table.items():
        nxt = join(part, edge)
        if nxt is not None:
            out[nxt] = out.get(nxt, 0) + mass
    return out


def check(lhs, rhs):
    if expand(lhs - rhs) != 0:
        raise ArithmeticError(expand(lhs - rhs))


def verify():
    parts = {canonical(p) for p in product(range(4), repeat=4)}
    table = {p: Symbol("m" + "".join(map(str, p))) for p in sorted(parts)}
    table[discrete] = 1
    for edge, t in zip(cross, direct):
        for p, mass in insert(table, edge).items():
            table[p] += t * mass
    a, x, y, z, w, b = (table[join(discrete, e)] for e in pairs)
    n = sum(table.values())
    left = insert(table, (0, 1))
    A = sum(left.values())
    B = sum(insert(table, (2, 3)).values())
    u = sum(insert(left, (2, 3)).values())
    check(u, 1+x+y+z+w)
    F = expand(A-(1+x+z)*(1+y+w)-b*u)
    G = expand(B-(1+x+y)*(1+z+w)-a*u)
    for v in direct:
        check(diff(F, v), 0)
        check(diff(G, v), 0)
    p, q, r, s = direct
    L, M = a+z, b+y
    short = insert(table, (0, 2))
    triple = short[(0, 0, 0, 0)]
    defect = expand(triple-L*M-w*(L+M))
    check(diff(n, p), sum(short.values()))
    check(diff(A, p)*diff(B, p)-diff(n, p), w*(1+w)-defect)
    check(diff(n, p, q), 1+a+z+w)
    check(diff(n, p, r), 1+b+y+w)
    check(diff(n, q, r), 1+a+b+x+w)
    check(diff(A, p), 1+b+y+w)
    check(diff(B, p), 1+a+z+w)
    check(diff(n, p, p), 0)
    # Coefficient extraction along the fixed-sum line, without graph signs.
    h, k = symbols("h k")
    step = [(p, -h-k), (q, h), (r, k)]

    def jet(poly):
        lin = sum(t*diff(poly, v) for v, t in step)
        quad = sum(t*diff(lin, v) for v, t in step)/2
        return expand(lin), expand(quad)

    A1, A2 = jet(A)
    B1, B2 = jet(B)
    n2 = jet(n)[1]
    Y, Z = 1+2*(y+w), 1+2*(z+w)
    U, V = (y+w)*(1+y+w)-F, (z+w)*(1+z+w)-G
    check(4*(A1*B1+A*B2+B*A2-u*n2),
          4*V*h**2+4*U*k**2+2*(2*Y*Z-4*w*u)*h*k)
    check(2*n2.subs({h: Y, k: -Z}),
          -(1+2*a)*Y**2-(1+2*b)*Z**2-2*(x+w)*Y*Z)
    print(len(parts), "partitions, 14 independent masses, 4 direct activities.")
    print("Verified both excess invariants, the contraction and mixed derivatives,")
    print("the full fixed-sum quadratic and the chosen direction symbolically.")


if __name__ == "__main__":
    verify()
