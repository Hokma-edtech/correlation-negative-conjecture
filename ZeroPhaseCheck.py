"""Exact tests of the projected Gram identity and the cactus wedge formula."""
from itertools import product
from sympy import Matrix, Rational as Q, SparseMatrix, eye, zeros
from CliffordCheck import generators, require
from LadderCheck import invert
from RailCheck import count


def targets(edges, n, v, i):
    M, C = count(edges+[(v, i, Q(1))], [0]*n)
    q = 1-M[v, i]
    require(0 < q < 1 and C[v, i] == q*q, "separation")
    ab = M[:, v]+C[:, v]/q
    h = ((2-q)*ab-M[:, v]-M[:, i])/(2*q)
    H = C[:, v]*C[i, :]+C[:, i]*C[v, :]-q*q*C
    R = H/q**4-2*h*h.T/(1-q)
    require(R.is_positive_semidefinite, "projected matrix")
    return M, C, q, h, R


def rung(tree, v):
    h = len(tree)+1
    i, n, d = v+h, 2*h, 1 << h
    edges = tree+[(a+h, b+h) for a, b in tree]+[(j, j+h) for j in range(h)]
    theta = [Q(k+1, k+3) if e != (v, i) else 0 for k, e in enumerate(edges)]
    cov = eye(h)
    for k, (a, b) in enumerate(tree):
        for j in range(b):
            cov[b, j] = cov[j, b] = cov[a, j]*theta[k]*theta[k+h-1]
    gram = Matrix(h, h, lambda a, b:
                  1 if a == b else theta[a-h]*theta[b-h]*cov[a, b])
    blocks = generators(gram)
    unit = SparseMatrix.eye(d)
    D = [[int(a == b)*unit for b in range(n)] for a in range(n)]
    weights = []
    for (a, b), t in zip(edges, theta):
        if t:
            w = t*t/(1-t*t)
            weights.append((a, b, w))
            D[a][a] += w*unit
            D[b][b] += w*unit
            D[a][b] = D[b][a] = -w/t*(blocks[a] if b == a+h else unit)
    U = invert(D)
    M, C, q, hvec, R = targets(weights, n, v, i)
    A = blocks[v]

    def B(j, k):
        return U[j][v]*A*U[i][k]+U[j][i]*A*U[v][k]

    # Use the adjoint in the rational exterior basis. Before the endpoint
    # basis change the new generator A is symmetric and the projection
    # direction multiplied by sqrt(1-q) is A U_iv.
    W = [B(v, j)*B(j, i)*A/q for j in range(n)]
    F = A*U[i][v]
    require(F*F == -(1-q)*unit, "projection direction")
    Z = []
    for j in range(n):
        require(W[j]+A*B(i, j)*B(j, v)/q == 0*unit, "skew")
        require((F*W[j]).trace() == d*q*hvec[j], "projection coefficient")
        Z.append(W[j]+q*hvec[j]*F/(1-q))
    for j, k in product(range(n), repeat=2):
        require((U[j][k]*U[k][j]).trace() == d*M[j, k], "connection")
        require((B(j, k)*B(k, j)).trace() == d*C[j, k], "response")
        require(-2*(Z[j]*Z[k]).trace() == d*q*q*R[j, k], "projected Gram")


def cactus(cycles):
    # Consecutive triangles with one pendant edge and one common field
    # for all the phases. The tree path between the probes meets every cycle.
    n, v, i = 2*cycles+2, 0, 2*cycles
    edges = [(2*j, 2*j+1) for j in range(cycles)]
    edges += [(2*j+1, 2*j+2) for j in range(cycles)]+[(1, n-1)]
    edges += [(2*j, 2*j+2) for j in range(cycles)]
    M, C, q, _, R = targets([(a, b, Q(1, 3)) for a, b in edges], n, v, i)
    wedges, imaginary = zeros(n), zeros(n)
    # Model the complex number sqrt(-7) by a rational matrix.
    I = SparseMatrix.eye(2)
    T = SparseMatrix([[0, -7], [1, 0]])
    for signs in product((-1, 1), repeat=cycles):
        D = [[int(a == b)*I for b in range(n)] for a in range(n)]
        twists = [0]*(len(edges)-cycles)+list(signs)
        for (a, b), t in zip(edges, twists):
            D[a][a] += Q(1, 3)*I
            D[b][b] += Q(1, 3)*I
            D[a][b] = -Q(2, 3)*((I+3*t*T)/8 if t else I)
            D[b][a] = -Q(2, 3)*((I-3*t*T)/8 if t else I)
        U = invert(D)
        imag = zeros(n, 1)
        for j, k in product(range(n), repeat=2):
            require(U[j][k]*U[k][j] == M[j, k]*I, "phase norm")
            t = U[j][v]*U[k][i]-U[j][i]*U[k][v]
            wedges[j, k] += t[0, 0]**2+7*t[1, 0]**2
        for j in range(n):
            imag[j] = (U[v][j]*U[j][i]*U[i][v])[1, 0]
        imaginary += 7*imag*imag.T
    require(wedges == (2**cycles)*C, "wedge")
    require(2*imaginary == (2**cycles)*q*q*(1-q)*R, "cycle projection")
    require(R.rank() == cycles, "cycle rank")
    for j in range(cycles):
        for k in range(cycles):
            require((R[2*j+1, 2*k+1] != 0) == (j == k), "disjoint supports")


if __name__ == "__main__":
    trees = [[(0, 1)], [(0, 1), (1, 2)], [(0, 1), (0, 2), (0, 3)]]
    for tree in trees:
        for v in range(len(tree)+1):
            rung(tree, v)
    for c in (1, 2, 3):
        cactus(c)
    print("Verified the projected Gram identity on 9 rung choices in 3 weighted products.")
    print("Verified the wedge identity and projected ranks 1, 2, 3 on three cacti.")
