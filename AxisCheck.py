"""Verify the axis formula directly from unnormalized forest numerators."""

from sympy import Matrix, Rational, diag
from EndpointCheck import count, mixed


def run(ps, ls, inner):
    n = len(ps)
    p, l = Matrix(ps), Matrix(ls)
    r = [i+1 for i in range(n)]
    m = list(Matrix(r)+p+l)

    def reduced(c):
        D, N, K = mixed(n, inner, m, diag(*c)+c*c.T)
        return D, N, K-(N*c)*(N*c).T

    D, N, R = reduced(l)
    R0 = reduced(p+l)[2]
    edges = [(i+2, j+2, w) for i, j, w in inner]
    edges += [(i, j+2, w) for i, row in enumerate((ps, ls))
              for j, w in enumerate(row) if w]
    Z, T = count(n+2, edges, [0, 0]+r)
    z = T[0, 1]/D
    beta, alpha = [T[j, j]/D-z for j in (0, 1)]
    u = alpha+beta-1
    d = Rational(Z, D)-alpha*beta-u*z
    delta = beta**2-beta-d
    theta = delta/(beta+d)
    assert 0 <= theta < u

    def at(t):
        a, b = count(n+2, edges, [t, 0]+r)
        c, f = count(n+2, edges+[(0, 1, 1)], [t, 0]+r)
        S = (c*b-a*f)/(D*(c-a))
        P, Q = S[:2, :2], S[:2, 2:]
        assert P.det() < 0
        return S[2:, 2:]-Q.T*P.inv()*Q, Q-P*(N*p).row_join(N*l).T

    G, V = at(0)
    w = V[1, :].T-d/(beta+d)*V[0, :].T
    L = R+V[0, :].T*V[0, :]/(beta+d)
    if ps == [3, 0] and ls == [0, 1] and inner == [(0, 1, 1)]:
        deriv = L-delta/u**2*R0-theta/(u-theta)**2*w*w.T
        assert G[0, 0] == Rational(20058, 594797)
        assert deriv[0, 0] == Rational(-885580371, 101080991774)
        print("Path example, initial value", G[0, 0], "initial derivative", deriv[0, 0])
    for t in (1, 2, 9, 100):
        current, other = at(t)
        assert V == other
        assert current == (G+t*L-t*delta/(u*(u+t))*R0
                           -t*theta/((u-theta)*(u-theta+t))*w*w.T)
    print("interior size", n, "defect", d, "second shift", theta)


if __name__ == '__main__':
    examples = [
        ([0], [0], []),
        ([1], [2], []),
        ([3, 0], [0, 1], [(0, 1, 1)]),
        ([1, 0, 1], [0, 3, 4], [(0, 1, 1), (1, 2, 2), (0, 2, 5)]),
        ([1, 2, 0, 1], [2, 1, 3, 2],
         [(0, 1, 2), (1, 2, 1), (2, 3, 1), (0, 3, 3), (0, 2, 1)])
    ]
    for p, l, inner in examples:
        run(p, l, inner)
        run(l, p, inner)
    print("40 exact Schur complement identities checked")
