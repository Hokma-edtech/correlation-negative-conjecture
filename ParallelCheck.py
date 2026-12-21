"""Independent exact checks of the parallel-path interior matrix.

Direct enumeration differentiates the marked connection matrix by splitting
on the distinguished edge. The second calculation uses only path data.
All weights, marks, matrix operations and positivity checks are rational.
"""

from itertools import product
from math import prod

from sympy import Matrix, Rational as Q, diag, zeros


def check(ok, label):
    if not ok:
        raise ArithmeticError(label)


def positive(A):
    """Exact symmetric elimination, recording the signs of all pivots."""
    check(A == A.T, "symmetry")
    while A.rows:
        if A[0, 0] <= 0:
            return False
        A = A[1:, 1:] - A[1:, :1] * A[:1, 1:] / A[0, 0]
    return True


def enumerate_graph(edges, m):
    n = len(m)
    Z, N = [0, 0], [zeros(n), zeros(n)]
    probes = [(0, 1, Q(1)), *edges]
    for chosen in product((False, True), repeat=len(probes)):
        labels = list(range(n))
        wt = Q(1)
        for take, (i, j, w) in zip(chosen, probes):
            if not take:
                continue
            a, b = labels[i], labels[j]
            if a == b:
                break
            labels = [a if v == b else v for v in labels]
            wt *= w
        else:
            marks = {i: Q(1) for i in labels}
            for i, v in zip(labels, m):
                marks[i] += v
            wt *= prod(marks.values())
            e = int(chosen[0])
            Z[e] += wt
            for i in range(n):
                for j in range(n):
                    if labels[i] == labels[j]:
                        N[e][i, j] += wt / marks[labels[i]]
    derivative = (N[1]*Z[0]-N[0]*Z[1])/Z[0]**2
    return -derivative-diag(*(derivative[i, i]/m[i] for i in range(n))), Z


def path(theta, m):
    n = len(m)
    w = [t*t/(1-t*t) for t in theta]
    q = [t/(1-t*t) for t in theta]
    t = prod(theta)
    l = Matrix([prod(theta[:i+1]) for i in range(n)])
    r = Matrix([t/u for u in l])
    K = diag(*(1+w[i]+w[i+1]+m[i] for i in range(n)))
    for i in range(n-1):
        K[i, i+1] = K[i+1, i] = -q[i+1]
    G = K.inv()
    s, v = q[0]*G[:, 0], q[-1]*G[:, -1]
    c = q[0]*q[-1]*G[0, -1]
    h = c*t
    x, y, d = w[0]-q[0]*s[0]-h, w[-1]-q[-1]*v[-1]-h, h-c*c*(1-t*t)
    U, V = diag(*l)*s, diag(*r)*v
    a, b = c*diag(*s)*(r-t*l), c*diag(*v)*(l-t*r)
    check([f.dot(m) for f in (U, V, a, b)] == [x, y, d, d], "path moments")
    check(d >= 0 and d*(x*y+x*h+y*h+d) <= x*y*h, "triple bound")
    XX, YY, XY, R, C = (zeros(n) for _ in range(5))
    for i, j in product(range(n), repeat=2):
        z = min(l[i], l[j])/max(l[i], l[j])
        mark = 1/m[i] if i == j else 0
        XX[i, j] = s[i]*s[j]*(z+mark)-U[i]*U[j]
        YY[i, j] = v[i]*v[j]*(z+mark)-V[i]*V[j]
        XY[i, j] = s[i]*v[j]*t*(1/z+mark)-U[i]*V[j]
        R[i, j] = G[i, j]*h*(1/z-z)
        C[i, j] = c*s[i]*v[j]*(z-t*t/z+(1-t*t)*mark)-a[i]*V[j]-U[i]*b[j]
    CC, DD = XY+XY.T-2*R, C+C.T+2*h*R
    check(DD == (a*b.T+b*a.T)/h+(1-d/h)*CC, "local identity")
    return w, K.det(), (x, y, d, h), (U, V, a, b), (XX, YY, CC, DD)


def run(lengths, seed):
    n = 2+sum(k-1 for k in lengths)
    m = Matrix([Q(1+(3*i+seed) % 7, 2+(i+seed) % 4) for i in range(n)])
    X, Y, D, H = m[0], m[1], Q(0), Q(0)
    cols = [Matrix([1, 0]), Matrix([0, 1]), zeros(2, 1), zeros(2, 1)]
    data, edges, determinant, first = [], [], Q(1), 2
    for j, k in enumerate(lengths):
        theta = [Q(1+(seed+i+3*j) % 5, 6+(seed+2*i+j) % 3) for i in range(k)]
        last = first+k-1
        w, det, (x, y, d, h), vectors, blocks = path(theta, m[first:last, :])
        chain = [0, *range(first, last), 1]
        edges.extend(zip(chain, chain[1:], w))
        cols = [p.col_join(v) for p, v in zip(cols, vectors)]
        data.append((x, y, d, h, vectors, blocks))
        X, Y, D, H = X+x, Y+y, D+d, H+h
        first, determinant = last, determinant*det
    M = X+Y
    g = (X*Y+D)/(1+M)
    A, B, ell = Y-g, X-g, g-D
    check(min(A, B, ell) > 0, "global coefficients")
    blocks = [A/m[0], B/m[1]]
    budget = (A*m[0]+B*m[1])/ell
    for x, y, d, h, (_, _, a, b), (XX, YY, CC, DD) in data:
        L = A*XX+B*YY-(1+g)*CC+DD
        cost = (A*x+B*y-M*d)/ell
        check(cost > 0 and positive(L), "local positivity")
        check(((b-a).T*L.inv()*(b-a))[0] <= cost, "local cost")
        blocks.append(L)
        budget += cost
    check(budget == M+2, "total cost")
    U, V, a, b = cols
    L = diag(*blocks)
    Qform = (L+A*U*U.T+B*V*V.T-(1+g)*(U*V.T+V*U.T)
             +a*V.T+V*a.T+b*U.T+U*b.T)
    direct, Z = enumerate_graph(edges, m)
    check(Z == [determinant*(1+M)*(1+g+H), determinant*(1+M)], "partition")
    check(Qform == (1+M)*(1+g+H)**2*direct, "interior matrix")
    check(Qform*m == zeros(n, 1) and positive(Qform[1:, 1:]), "kernel")
    z = Matrix([Q(2*i+seed, i+2) for i in range(n)])
    z -= m*((U+V).dot(z)/M)
    alpha = U.dot(z)
    check(z.dot(Qform*z) == z.dot(L*z)+(M+2)*alpha**2+2*alpha*(b-a).dot(z),
          "centered matrix")


if __name__ == "__main__":
    cases = [(2,), (3,), (2, 3), (3, 4), (2, 2, 2), (2, 3, 4),
             (2, 2, 2, 2), (2, 2, 3, 3)]
    for seed, lengths in enumerate(cases):
        run(lengths, seed)
    print(f"All {len(cases)} parallel-path examples passed.")
    print("Verified partition, interior form, kernel, local and total costs.")
