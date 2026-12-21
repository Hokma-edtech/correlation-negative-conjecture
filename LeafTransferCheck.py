"""Exact leaf transfer, pole shift and discriminant checks."""

from itertools import product

from sympy import Matrix, Rational, diag, eye, zeros

from CubicPivotCheck import moments
from PrecisionCheck import positive_semidefinite
from SubstitutionCheck import check


def compute(n, edges, m):
    Z, N, states = moments(n, edges, m)
    Z1, G, _ = moments(n, edges+[(0, 1, 1)], m)
    Q = (N-G)*Z1/Z
    q = Z1/Z-1
    def K(v):
        Y = v*v.T
        return v.dot(N*v)*N + sum((wt*(T*Y*T-v.dot(T*v)*T)
                        for wt, T in states), zeros(n))/Z
    i, j = eye(n)[:, 0], eye(n)[:, 1]
    A, B = K(i), K(j)
    return N, Q, q, A, B, (K(i+j)-A-B)/2


def corrected(Q, m):
    return Q+diag(*[Q[i, i]/r for i, r in enumerate(m)])


def verify(n, edges, r, w, t):
    d = 1+w+t
    tau, rho = w/d, t/d
    m = r+w*rho*eye(n)[:, 0]
    N, Q, q, A, B, U = compute(n, edges, m)
    beta, gamma, h = 1-N[1, 1], 1-N[0, 0], N[0, 1]
    perm = lambda i: n if i == 0 else i
    stars = [(perm(i), perm(j), a) for i, j, a in edges]+[(0, n, w)]
    marks = Matrix([t]+list(r[1:])+[r[0]])
    _, Q0, *_ = compute(n+1, stars, marks)
    ids = [perm(i) for i in range(n)]
    expected = tau*(1-rho)*Q+rho*((1+tau)*B-2*tau*U)
    check(Q0.extract(ids, ids) == expected, "leaf transfer")
    T = Q-beta*A-gamma*B+2*U
    x, s, b = Rational(2), Rational(3), Rational(-1)
    u = x/(1+x*N[0, 0])
    _, _, _, A1, B1, U1 = compute(n, edges, m+x*eye(n)[:, 0])
    L = (s*s*(q+beta*gamma)+2*s*b*(1-h)+b*b)
    lhs = s*s*B1+2*s*(s+b)*x*U1+(s+b)**2*x*x*A1
    rhs = s*s*B+u*(2*s*(s+b)*U-s*s*T)+u*u*L*A
    check(lhs == rhs, "mark shift")
    for v in [Matrix(range(1, n+1)), Matrix([(-1)**i for i in range(n)])]:
        D = v.dot((s*T-2*(s+b)*U)*v)
        check(D*D <= 4*v.dot(A*v)*v.dot(B*v)*L, "discriminant")
    upper = beta*(1+tau)-2*tau*(1-h)
    if upper >= 0 and upper**2 >= 4*tau**2*q and t**2 <= q*(1+w)**2:
        positive_semidefinite(corrected(Q, m))
        positive_semidefinite(corrected(Q0, marks))
        return 1
    return 0


if __name__ == "__main__":
    triangle = [(0, 2, 2), (2, 1, 1), (1, 0, 3)]
    graphs = [triangle[:1], triangle[:2], triangle,
              triangle+[(0, 3, 1), (3, 2, 4), (3, 1, 2)]]
    count = 0
    for H, k, (w, t) in product(graphs, [1, 3], [(1, 1), (2, 1), (5, 2)]):
        n = 1+max(max(i, j) for i, j, _ in H)
        marks = Matrix([k+j for j in range(n)])
        count += verify(n, H, marks, Rational(w, 20), Rational(t, 10))
    check(count > 0, "empty transfer sample")
    print(f"Verified 24 transfers, 48 discriminants and {count} sufficient tests.")
