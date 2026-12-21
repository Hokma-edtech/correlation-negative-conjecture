"""Exact tests of the deletion identities on cactus interiors.

All arithmetic is in Q[s] / (s^2 + 1 - c^2), c the product of the
edge parameters around each cycle. The finite tests complement the proof.
"""

from itertools import product
from sympy import Matrix, Rational as Q, diag, eye, zeros

from CycleCheck import Extension, check, enumerate_rooted, principal


def run(cycles, bridges=()):
    # Keep the phase cosine constant so all phases lie in one field.
    n = 1 + max(v for block in [*cycles, *bridges] for v in block)
    c = Q(1, 8)
    q = 1-c*c
    D = eye(n)
    A = [zeros(n) for _ in cycles]
    edges = []

    def add(i, j, theta, phase=None):
        w = theta**2/(1-theta**2)
        edges.append((i+1, j+1, w))
        D[i, i] += w
        D[j, j] += w
        b = -theta/(1-theta**2)
        if phase is None:
            D[i, j] = D[j, i] = b
        else:
            D[i, j] = D[j, i] = b*c
            A[phase][i, j], A[phase][j, i] = b, -b

    for k, cycle in enumerate(cycles):
        rest = c
        for t, (i, j) in enumerate(zip(cycle, cycle[1:])):
            theta = Q(2+k+t, 3+k+t)
            add(i, j, theta)
            rest /= theta
        add(cycle[-1], cycle[0], rest, k)
    for i, j in bridges:
        add(i, j, Q(3, 5))
    p = Matrix([Q(i+1, i+2) for i in range(n)])
    r = Matrix([Q(i+2, i+3) for i in range(n)])
    P, Rm = diag(*p), diag(*r)
    marks = [Q(2, 5), *r]
    edges += [(0, i+1, w) for i, w in enumerate(p)]
    M, K, L = enumerate_rooted(n+1, edges, marks)
    g = 1/M[0, 0]
    v = g*M[1:, 0]
    h = g**2*K[1:, 1:].diagonal().T
    C = g**2*L[1:, 1:]-h*h.T/g
    R = g**2*K[1:, 1:]-v*v.T
    vals = {}
    mean_N, mean_R, mean_C = (zeros(n) for _ in range(3))
    mean_h = zeros(n, 1)
    count = 2**len(cycles)
    for signs in product((-1, 1), repeat=len(cycles)):
        E = Extension(D, sum((s*a for s, a in zip(signs, A)), zeros(n)), q)
        U, G0, G = E.inv(), E.shift(P).inv(), E.shift(P+Rm).inv()
        check(U.a.diagonal().T, Matrix.ones(n, 1), "unit diagonal")
        W = Extension(P+P*U.a*P, P*U.b*P, q)
        F = G @ W @ G
        V = G @ P @ U
        d = V.b.diagonal().T
        N0 = U.pair(G)
        R0 = (U.pair(F)-V.a.multiply_elementwise(V.a.T)
              + q*V.b.multiply_elementwise(V.b.T)-q*d*d.T)
        C0 = G.pair(F)
        h0 = F.a.diagonal().T
        vals[signs] = N0
        mean_N += N0/count
        mean_R += R0/count
        mean_C += C0/count
        mean_h += h0/count
        bound = G0.pair(F)
        principal(R0-bound, 2, "two-coordinate trace inequality")
        check((R0-bound)*r, zeros(n, 1), "shift by marks")
        principal(C0.inv()-bound.inv()-diag(*(a/b for a, b in zip(r, h0))),
                  n, "Hadamard inequality")
    check(v, mean_N*p, "root column")
    check(h, mean_h, "root gradient")
    check(C, mean_C, "Hessian Schur complement")
    check(R*r, v-h, "Ward identity")
    check(g, 1+marks[0]+v.dot(r), "root identity")
    correction = zeros(n)
    for subset in product((False, True), repeat=len(cycles)):
        if not any(subset):
            continue
        T = zeros(n)
        for signs, N0 in vals.items():
            chi = 1
            for pick, s in zip(subset, signs):
                if pick:
                    chi *= s
            T += chi*N0/count
        if sum(subset) % 2:
            check(T, zeros(n), "odd Fourier coefficient")
        if T.rank() > 2:
            raise ArithmeticError("Fourier rank")
        term = (T*p)*(T*p).T-p.dot(T*p)*T
        if term.rank() > 1 or any(x < 0 for x in term.diagonal()):
            raise ArithmeticError("positive rank-one term")
        correction += term
    check(R, mean_R+correction, "averaged two-path correction")
    if correction == zeros(n):
        raise ArithmeticError("trivial test")
    principal(K-L, 2, "two-coordinate derivative bound")


if __name__ == "__main__":
    run([(0, 1, 2), (2, 3, 4)])
    run([(0, 1, 2), (3, 4, 5)], [(2, 3)])
    run([(0, 1, 2), (2, 3, 4, 5)])
    run([(0, 1, 2), (2, 3, 4), (4, 5, 6)])
    print("All four cactus examples passed, each with nonzero correction.")
