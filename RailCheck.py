"""Exact checks of the two Clifford families at a cut.

To stay in rational arithmetic, rescale the coordinates opposite the
cut by the norms of the two reference vectors. Only squared norms
then occur in the block precision and the final traces.
"""
from itertools import product
from math import prod
from sympy import Matrix, Rational as Q, SparseMatrix, diag, eye, zeros
from CliffordCheck import generators, require
from LadderCheck import invert


def count(edges, marks):
    """Enumerate the constant and linear terms in the new edge."""
    n = len(marks)
    z = [0, 0]
    m = [zeros(n), zeros(n)]
    for chosen in product((0, 1), repeat=len(edges)):
        labels = list(range(n))
        weight = 1
        for take, (i, j, w) in zip(chosen, edges):
            weight *= int(w.p if take else w.q)
            if take:
                a, b = labels[i], labels[j]
                if a == b:
                    break
                labels = [a if x == b else x for x in labels]
        else:
            k = chosen[-1]
            factors = {a: 1 for a in labels}
            for a, r in zip(labels, marks):
                factors[a] += r
            weight *= prod(factors.values())
            z[k] += weight
            for i in range(n):
                value = weight//factors[labels[i]]
                for j in range(n):
                    if labels[j] == labels[i]:
                        m[k][i, j] += value
    return m[0]/z[0], (m[1]*z[0]-m[0]*z[1])/(z[0]**2)


def side(tree, start, marked, marks):
    """Compute the reference vector before aligning the two families."""
    h = len(tree)+1
    edges = tree+[(i+h, j+h) for i, j in tree]+[(i, i+h) for i in range(h)]
    theta = [Q(k+start, k+start+2) for k in range(len(edges))]
    cov = eye(h)
    for k, (parent, child) in enumerate(tree):
        for i in range(child):
            val = cov[parent, i]*theta[k]*theta[k+h-1]
            cov[child, i] = cov[i, child] = val
    gram = Matrix(h, h, lambda i, j:
                  1 if i == j else theta[i-h]*theta[j-h]*cov[i, j])
    gen = generators(gram)
    d = 1 << h
    I = SparseMatrix.eye(d)
    D = [[int(i == j)*I for j in range(2*h)] for i in range(2*h)]
    data = []
    for (i, j), t in zip(edges, theta):
        w, s = t*t/(1-t*t), t/(1-t*t)
        data.append((i, j, w, s))
        D[i][i] += w*I
        D[j][j] += w*I
        D[i][j] = D[j][i] = -s*(gen[i] if j == i+h else I)
    if marked:
        for i in range(2*h):
            D[i][i] += marks[i]*I
    X = invert(D)[0][h]
    inner = Matrix([(X*G).trace()/d for G in gen])
    scale = (X*X).trace()/d
    require(X*X == scale*I and scale > 0, "reference vector")
    coeff = inner/scale
    residual = gram/scale-coeff*coeff.T
    return data, scale, coeff, residual


def skew(gram):
    """Exterior generators for a semidefinite Gram matrix."""
    idx = list(gram.rref()[1])
    core = gram.extract(idx, idx)
    weights = gram[:, idx]*core.inv()
    require(weights*core*weights.T == gram, "Gram compression")
    basis = generators(core)
    d = 1 << len(idx)
    # Negate the contraction part, retaining exterior multiplication.
    def signed(A):
        return SparseMatrix(d, d, {(i, j): a if i.bit_count() > j.bit_count() else -a
                                    for (i, j), a in A.todok().items()})
    basis = [signed(A) for A in basis]
    out = [sum((weights[i, j]*b for j, b in enumerate(basis)), SparseMatrix.zeros(d))
           for i in range(gram.rows)]
    for i, j in product(range(gram.rows), repeat=2):
        require(out[i]*out[j]+out[j]*out[i] == -2*gram[i, j]*eye(d), "skew")
    return out


def check(left, right):
    l, h = len(left)+1, len(right)+1
    n = 2*(l+h)-1
    u, v, w = 0, 2*l, l
    marks = [1+(2*i+1) % 5 for i in range(n)]
    ids = [list(range(2*l)), list(range(v, v+h))+[w]+list(range(v+h, n))]
    X = side(left, 1, False, [marks[i] for i in ids[0]])
    Y = side(right, 4, True, [marks[i] for i in ids[1]])
    vectors = skew(diag(X[-1], Y[-1], eye(1)))
    J = vectors[-1]
    d = J.rows
    I = SparseMatrix.eye(d)
    scale = [Q(1)]*n
    for data, subset in zip([X, Y], ids):
        for i in subset[:len(subset)//2]:
            scale[i] = data[1]
    D = [[int(i == j)*scale[i]*I for j in range(n)] for i in range(n)]
    edges = []
    for data, subset, offset in zip([X, Y], ids, [0, l]):
        for i, j, activity, s in data[0]:
            a, b = subset[i], subset[j]
            edges.append((a, b, activity))
            D[a][a] += scale[a]*activity*I
            D[b][b] += scale[b]*activity*I
            if j-i == len(subset)//2:
                H = data[2][i]*I
                Z = vectors[offset+i]
                D[a][b] = -s*scale[a]*(H+Z)
                D[b][a] = -s*scale[a]*(H-Z)
            else:
                D[a][b] = D[b][a] = -s*scale[a]*I
    U = invert(D)
    for i in range(n):
        D[i][i] += marks[i]*scale[i]*I
    G = invert(D)
    require(U[u][w] == I, "left alignment")
    require(G[w][v] == G[w][v][0, 0]*I, "right alignment")
    M, T = count(edges+[(u, v, Q(1))], marks)
    pair = [(u, v, J), (v, u, -J)]
    def tangent(B, i, j):
        return B[i][u]*J*B[v][j]-B[i][v]*J*B[u][j]
    def gap(i, j):
        return U[i][j]-G[i][j]
    kappa = []
    for a, b, A in pair:
        for z in (u, v):
            block = sum((A*gap(b, c)*B*gap(e, z) for c, e, B in pair),
                        SparseMatrix.zeros(d))
            if a == z:
                kappa.append(block[0, 0])
                require(block == kappa[-1]*I, "compression diagonal")
            else:
                require(block == 0*I, "compression off diagonal")
    require(kappa[0] == kappa[1] and kappa[0] > 0, "common magnitude")
    for i, j in product(range(n), repeat=2):
        require(scale[i]*scale[j]*(U[j][i]*G[i][j]).trace() == d*M[i, j], "M")
        first = (tangent(U, j, i)*tangent(G, i, j)).trace()
        if i == j:
            require(first == 0, "diagonal trace")
        correction = sum((G[i][a]*A*gap(b, c)*B*G[e][j]
                          for a, b, A in pair for c, e, B in pair), SparseMatrix.zeros(d))
        predicted = first-(U[j][i]*correction).trace()
        require(scale[i]*scale[j]*scale[u]*scale[v]*predicted == d*T[i, j], "edge derivative")
    energy = -T-diag(*(T[i, i]/marks[i] for i in range(n)))
    require(energy*Matrix(marks) == zeros(n, 1), "kernel")
    require(energy.is_positive_semidefinite, "energy")
    return n*n


if __name__ == "__main__":
    two = [(0, 1)]
    chain = [(0, 1), (1, 2)]
    fork = [(0, 1), (0, 2)]
    cases = [([], []), ([], two), (two, []), (two, two), (chain, two), (two, fork)]
    entries = sum(check(*case) for case in cases)
    print(f"Verified {entries} matrix entries and their edge derivatives in {len(cases)} glued graphs.")
    print("Both alignments, compression squares, diagonal cancellations and energy signs agree exactly.")
