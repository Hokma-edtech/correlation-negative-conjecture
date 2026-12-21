"""Compare the normalized clique recursion with direct forest counts."""
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from math import factorial, prod


def gap(vertices):
    # Vertices 0,1 carry the first test. The poles carry the second.
    n = len(vertices)
    edges = [(i, n + s, v[1+s]) for i, v in enumerate(vertices) for s in (0, 1)]
    edges += [(i, j, vertices[i][0]*vertices[j][0])
              for i, j in combinations(range(n), 2) if (i, j) != (0, 1)]
    z = a = b = c = 0

    def visit(start, comps, w):
        nonlocal z, a, b, c
        z += w
        x, y = comps[:2]
        p, q = comps[n:]
        if x != y:
            a += w
        if p != q:
            b += w
        if x != y and p != q and {x, y} != {p, q}:
            c += w
        for k in range(start, len(edges)):
            i, j, t = edges[k]
            u, v = comps[i], comps[j]
            if u != v and t:
                visit(k+1, tuple(u if h == v else h for h in comps), w*t)

    visit(0, tuple(range(n+2)), 1)
    return a*b-z*c


def base(p, q, r, s):
    return (p*s-q*r)**2+p*s*(1+p+s)+q*r*(1+q+r)


@lru_cache(None)
def verify(vertices):
    (x, p, q), (y, r, s), *rem = vertices
    g = Fraction(gap(vertices), x*y*prod(v[0]**2 for v in rem))
    if not rem:
        assert g*x*y == base(p, q, r, s)
        return g
    h = (x+y, p+r, q+s)
    step = sum(verify((h, v, *rem[:i], *rem[i+1:])) for i, v in enumerate(rem))
    u, a, b = map(sum, zip(*vertices))
    lower = factorial(len(rem)-1)*sum(
        Fraction(base(a-i, b-j, i, j), (u-k)*k) for k, i, j in rem)
    assert 0 <= lower <= step <= g
    assert (g > 0) == any(v[1]*w[2] > 0 for i, v in enumerate(vertices)
                           for j, w in enumerate(vertices) if i != j)
    return g


if __name__ == '__main__':
    for n in range(2, 7):
        values = tuple((j+1, (j+1) % 4, (2*j+1) % 5) for j in range(n))
        print(n, "normalized difference", verify(values))
    for tail in ((1, 0, 0), (3, 4, 0), (2, 0, 5)):
        verify(((2, 1, 1), (4, 0, 0), tail, (5, 0, 0)))
    verify(((2, 0, 1), (4, 3, 0), (6, 0, 0), (2, 0, 0)))
    print(verify.cache_info().currsize, "contracted instances checked exactly")
