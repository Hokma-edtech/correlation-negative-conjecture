"""Exact comparison of the block resolvent and forest sums, at every root.

The Clifford generators act in a rational exterior basis whose squared
norms are products of the pivots of the Gram matrix. Changing this basis
preserves traces. The determinant and derivative checks use no floating point.
"""
from itertools import combinations, product
from math import prod
from sympy import Matrix, Rational as Q, SparseMatrix, diag, eye, zeros


def require(condition, name):
    if not condition:
        raise ArithmeticError(name)


def generators(gram):
    """Gamma(u_i), using an orthogonal basis for the Gram data."""
    n = gram.rows
    L, pivots = gram.LDLdecomposition(hermitian=False)
    d = 1 << n
    basis = []
    for j in range(n):
        bit = 1 << j
        require(pivots[j, j] > 0, "pivot")
        entries = {}
        for mask in range(d):
            sign = (-1)**((mask & (bit-1)).bit_count())
            entries[mask ^ bit, mask] = sign * (pivots[j, j] if mask & bit else 1)
        basis.append(SparseMatrix(d, d, entries))
    out = [sum((L[i, j]*basis[j] for j in range(i+1)), SparseMatrix.zeros(d))
           for i in range(n)]
    for i, j in product(range(n), repeat=2):
        require(out[i]*out[j] + out[j]*out[i] == 2*gram[i, j]*eye(d), "Clifford")
    return out


def enumerate_forests(edges, marks):
    n = len(marks)
    Z, N = 0, zeros(n)
    extra = [zeros(n) for _ in marks]
    moments = {}
    for chosen in product((False, True), repeat=len(edges)):
        labels = list(range(n))
        wt = Q(1)
        for take, (i, j, w) in zip(chosen, edges):
            if take:
                a, b = labels[i], labels[j]
                if a == b:
                    break
                labels = [a if x == b else x for x in labels]
                wt *= w
        else:
            factors = {c: Q(1) for c in labels}
            for c, r in zip(labels, marks):
                factors[c] += r
            wt *= prod(factors.values())
            def entry(i, j):
                return 1/factors[labels[i]] if labels[i] == labels[j] else 0
            X = Matrix(n, n, entry)
            Z += wt
            N += wt*X
            for b in range(n):
                extra[b] += wt * (X[:, b]*X[b, :] - X[b, b]*X)
            for k in range(1, 4):
                for indices in combinations(range(n), k):
                    if len({labels[i] for i in indices}) == k:
                        moments[indices] = moments.get(indices, 0) + wt*prod(X[i, i] for i in indices)
    N /= Z
    def z(*indices):
        return moments.get(tuple(sorted(indices)), 0) / Z
    def half(b, i, j):
        return (z(b, i, j)-z(b, i)*z(j)-z(b, j)*z(i)-z(i, j)*z(b)+2*z(b)*z(i)*z(j))/2
    K = [extra[b]/Z+N[b, b]*N for b in range(n)]
    L = [Matrix(n, n, lambda i, j: half(b, i, j)) for b in range(n)]
    return N, K, L


def check(size, forest, offset):
    # Vertex 0 is a feedback vertex. In the comparison b is arbitrary.
    n = size+1
    D = eye(size)
    edges = []
    for k, (i, j) in enumerate(forest):
        t = Q(k+offset, k+offset+2)
        w = t*t/(1-t*t)
        D[i, i] += w
        D[j, j] += w
        D[i, j] = D[j, i] = -t/(1-t*t)
        edges.append((i+1, j+1, w))
    p = [Q(i+2, i+offset) for i in range(size)]
    marks = [Q(i+offset, 2*i+3) for i in range(n)]
    edges += [(0, i+1, p[i]) for i in range(size)]
    P = diag(*p)
    W = P+P*D.inv()*P
    blocks = generators(W)
    d = 1 << size
    I = SparseMatrix.eye(d)
    def data(r):
        A = D+P+diag(*r[1:])
        G = A.inv()
        T = [sum((G[i, j]*blocks[j] for j in range(size)), SparseMatrix.zeros(d))
             for i in range(size)]
        g = 1+sum(p)+r[0]-(G*W).trace()
        require(g > 0, "Schur complement")
        Y = [[I/g]+[B/g for B in T]]
        Y += [[T[i]/g]+[G[i, j]*I+T[i]*T[j]/g for j in range(size)] for i in range(size)]
        B = [[(1+sum(p)+r[0])*I]+[-C for C in blocks]]
        B += [[-blocks[i]]+[A[i, j]*I for j in range(size)] for i in range(size)]
        for i, j in product(range(n), repeat=2):
            require(sum((B[i][k]*Y[k][j] for k in range(n)), start=SparseMatrix.zeros(d))
                    == int(i == j)*I, "inverse")
        return Y
    U, G = data([0]*n), data(marks)
    N, K, L = enumerate_forests(edges, marks)
    for i, j in product(range(n), repeat=2):
        require((U[j][i]*G[i][j]).trace() == d*N[i, j], "M")
        for b in range(n):
            V = G[i][b]*G[b][j]
            require((U[j][i]*V).trace() == d*K[b][i, j], "K")
            require((G[j][i]*V).trace() == d*L[b][i, j], "L")
    return n


if __name__ == "__main__":
    cases = [(2, [(0, 1)], 1), (3, [(0, 1), (1, 2)], 2),
             (4, [(0, 1), (1, 2), (1, 3)], 3),
             (4, [(0, 1), (1, 2), (2, 3)], 4)]
    roots = sum(check(*case) for case in cases)
    print(f"Verified Clifford relations and both inverses in {len(cases)} weighted graphs.")
    print(f"Verified the marked matrix and both derivative forms at all {roots} choices of root.")
