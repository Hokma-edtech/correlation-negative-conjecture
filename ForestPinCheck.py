"""Independent exact enumeration for the forest deletion identities.

This is a consistency check over finitely many rational examples.
The proof for all weights is in the manuscript.
"""
from itertools import product
from sympy import Matrix, Rational as Q, diag, eye, zeros


def check(a, b, name):
    if a != b:
        raise ArithmeticError(name)


def enumerate_rooted(n, edges, marks):
    # Treat the distinguished root as vertex 0.
    Z, Q0 = 0, 0
    Z1, Q1 = zeros(n, 1), zeros(n, 1)
    Z2, Q2, N, N1 = (zeros(n) for _ in range(4))
    for chosen in product((False, True), repeat=len(edges)):
        labels = list(range(n))
        wt = Q(1)
        for pick, (u, v, w) in zip(chosen, edges):
            if pick:
                i, j = labels[u], labels[v]
                if i == j:
                    break
                wt *= w
                labels = [i if k == j else k for k in labels]
        else:
            d = {i: 1 for i in labels}
            for i, r in zip(labels, marks):
                d[i] += r
            for f in d.values():
                wt *= f
            Y = Matrix(n, n, lambda i, j: Q(1, d[labels[i]])
                       if labels[i] == labels[j] else 0)
            y, col, t = Y.diagonal().T, Y[:, 0], Y[0, 0]
            # Differentiate the factor product and its numerator for M_00.
            q = y-col
            Z += wt
            Q0 += wt*t
            Z1 += wt*y
            Q1 += wt*t*q
            Z2 += wt*(y*y.T-Y.multiply_elementwise(Y))
            W = Y-col*col.T/t
            Q2 += wt*t*(q*q.T-W.multiply_elementwise(W))
            N += wt*Y
            N1 += wt*(t*Y-col*col.T)
    t, M = Q0/Z, N/Z
    K = t*M-N1/Z
    k = K.diagonal().T
    check(Q1, t*Z1-Z*k, "gradient")
    L = (Q2-t*Z2+k*Z1.T+Z1*k.T)/(2*Z)
    return M, K, L


def run(tree, variant):
    n = len(tree)+1
    D = eye(n)
    edges = []
    for i, j in enumerate(tree, start=1):
        theta = Q(i+1, i+variant+3)
        w = theta**2/(1-theta**2)
        D[i, i] += w
        D[j, j] += w
        D[i, j] = D[j, i] = -theta/(1-theta**2)
        edges.append((i+1, j+1, w))
    p = Matrix([Q(i+variant+1, i+2) for i in range(n)])
    r = Matrix([Q(i+2, i+variant+3) for i in range(n)])
    P = diag(*p)
    marks = [Q(2, 5), *r]
    edges += [(0, i+1, w) for i, w in enumerate(p)]
    M, K, L = enumerate_rooted(n+1, edges, marks)
    alpha, G0, G = D.inv(), (D+P).inv(), (D+P+diag(*r)).inv()
    F = G*(P+P*alpha*P)*G
    g = 1/M[0, 0]
    v = alpha.multiply_elementwise(G)*p
    h = F.diagonal().T
    check(g*M[1:, 0], v, "root column")
    check(g**2*K[1:, 1:].diagonal().T, h, "root gradient")
    C = g**2*L[1:, 1:]-h*h.T/g
    R = g**2*K[1:, 1:]-v*v.T
    check(C, G.multiply_elementwise(F), "Hessian Schur complement")
    # Polarize the skew square on all coordinate vectors.
    X = [diag(*eye(n)[:, i]) for i in range(n)]
    W = [(x*G*P-P*G*x)*alpha for x in X]
    skew = Matrix(n, n, lambda i, j: -(W[i]*W[j]).trace()/2)
    check(R, alpha.multiply_elementwise(G*P*G)+skew, "skew square")
    U = G0.multiply_elementwise(F)
    V = C.inv()-U.inv()-diag(*(a/b for a, b in zip(r, h)))
    for name, A in [("first matrix bound", R-U), ("second matrix bound", V)]:
        for mask in range(1, 2**n):
            idx = [i for i in range(n) if mask & (1 << i)]
            if A.extract(idx, idx).det() < 0:
                raise ArithmeticError(name)


if __name__ == "__main__":
    trees = [(), (0,), (0, 1), (0, 0, 0), (0, 1, 2), (0, 0, 2, 2)]
    for example in trees:
        for variant in (0, 2):
            run(example, variant)
    print("All 12 rational forest examples passed including all principal minors.")
