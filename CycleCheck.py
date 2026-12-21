"""Exact tests of the deletion identities on unicyclic interiors.

All arithmetic is in Q[s] / (s^2 + 1 - c^2), c the product of the
edge parameters around the cycle. The finite tests complement the proof.
"""

from itertools import combinations, product
from sympy import Matrix, Rational as Q, diag, eye, zeros


def check(a, b, name):
    if a != b:
        raise ArithmeticError(name)


def enumerate_rooted(n, edges, marks):
    # Treat the distinguished root as vertex 0.
    Z, Q0 = 0, 0
    Z1, Q1 = zeros(n, 1), zeros(n, 1)
    Z2, Q2, N, N1 = (zeros(n) for _ in range(4))
    partitions = {}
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
            labels = tuple(labels.index(i) for i in labels)
            partitions[labels] = partitions.get(labels, 0) + wt
    for labels, wt in partitions.items():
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


class Extension:
    """Matrix A + s B with A,B rational and s^2 = -q."""

    def __init__(self, a, b, q):
        self.a, self.b, self.q = a, b, q

    def __matmul__(self, other):
        a, b, q = self.a, self.b, self.q
        if isinstance(other, Extension):
            check(q, other.q, "quadratic extension")
            return Extension(a*other.a-q*b*other.b, a*other.b+b*other.a, q)
        return Extension(a*other, b*other, q)

    def shift(self, P):
        return Extension(self.a+P, self.b, self.q)

    def inv(self):
        # (A+sB)^{-1} = C − s A^{-1} B C
        t = self.a.inv()*self.b
        C = (self.a+self.q*self.b*t).inv()
        return Extension(C, -t*C, self.q)

    def pair(self, other):
        # Entrywise real part of the conjugate product.
        return (self.a.multiply_elementwise(other.a) +
                self.q*self.b.multiply_elementwise(other.b))


def principal(A, count, label):
    check(A, A.T, label+" symmetry")
    for k in range(1, count+1):
        for subset in combinations(range(A.rows), k):
            if A.extract(subset, subset).det() < 0:
                raise ArithmeticError(label)


def run(length, parents, variant):
    n = length+len(parents)
    links = [(i, (i+1) % length) for i in range(length)]
    links.extend((i, p) for i, p in enumerate(parents, start=length))
    data, c = [], Q(1)
    for index, (i, j) in enumerate(links):
        theta = Q(index+1+variant, index+3+variant)
        w = theta**2/(1-theta**2)
        if index < length:
            c *= theta
        data.append((i, j, theta, w))
    q = 1-c*c
    D, A = eye(n), zeros(n)
    edges = []
    for index, (i, j, theta, w) in enumerate(data):
        D[i, i] += w
        D[j, j] += w
        b = -theta/(1-theta**2)
        if index == 0:
            D[i, j] = D[j, i] = b*c
            A[i, j], A[j, i] = b, -b
        else:
            D[i, j] = D[j, i] = b
        edges.append((i+1, j+1, w))
    D = Extension(D, A, q)
    p = Matrix([Q(i+variant+1, i+2) for i in range(n)])
    r = Matrix([Q(i+2, i+variant+3) for i in range(n)])
    P, Rm = diag(*p), diag(*r)
    marks = [Q(2, 5), *r]
    edges += [(0, i+1, w) for i, w in enumerate(p)]
    M, K, L = enumerate_rooted(n+1, edges, marks)
    Ui, G0, G = D.inv(), D.shift(P).inv(), D.shift(P+Rm).inv()
    check(Ui.a.diagonal().T, Matrix.ones(n, 1), "unit diagonal")
    W = Extension(P+P*Ui.a*P, P*Ui.b*P, q)
    F = G @ W @ G
    V = G @ P @ Ui
    v = Ui.pair(G)*p
    g = 1/M[0, 0]
    h = F.a.diagonal().T
    check(g*M[1:, 0], v, "root column")
    check(g**2*K[1:, 1:].diagonal().T, h, "root gradient")
    C = g**2*L[1:, 1:]-h*h.T/g
    R = g**2*K[1:, 1:]-v*v.T
    check(C, G.pair(F), "Hessian Schur complement")
    correction = V.b.diagonal().T
    R0 = (Ui.pair(F)-V.a.multiply_elementwise(V.a.T)
          + q*V.b.multiply_elementwise(V.b.T))
    check(R, R0-q*correction*correction.T, "rank-one correction")
    check(R*r, v-h, "Ward identity")
    check(g, 1+marks[0]+v.dot(r), "root identity")
    J = Extension(Ui.a-G0.a, Ui.b-G0.b, q)
    # For X diagonal, the trace of J (r G X - X G r) divided by 2i
    # is the coefficient of s in diag(J r G), multiplied by sqrt(q).
    t = (J @ Rm @ G).b.diagonal().T
    check(t*t.T, correction*correction.T, "trace correction")
    A = []
    for i in range(n):
        X = diag(*eye(n)[:, i])
        A.append(J @ Extension(Rm*G.a*X-X*G.a*Rm, Rm*G.b*X-X*G.b*Rm, q))
    H = Matrix(n, n, lambda i, j: -(A[i] @ A[j]).a.trace()/2)
    bound = G0.pair(F)
    check(R-bound, H-q*t*t.T, "trace difference")
    check(H*r, zeros(n, 1), "shift by marks")
    principal(H-q*t*t.T, 2, "two-coordinate trace inequality")
    principal(C.inv()-bound.inv()-diag(*(a/b for a, b in zip(r, h))),
              n, "Hadamard inequality")
    principal(K-L, 2, "two-coordinate derivative bound")


if __name__ == "__main__":
    cases = [(3, ()), (4, ()), (3, (0,)), (4, (0,)),
             (3, (0, 3)), (3, (0, 2)), (5, ())]
    for length, parents in cases:
        for variant in (0, 2):
            run(length, parents, variant)
    print("All 14 unicyclic examples, including pendant paths and branches, passed.")
