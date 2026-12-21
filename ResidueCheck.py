"""Check the pole identity and the single negative term by forest enumeration."""
from itertools import combinations
from math import prod
from sympy import Matrix, Rational, diag, eye, zeros
from SubstitutionCheck import enumerate_graph, check


def polynomial(n, edges, marks, directions=()):
    """Value, matrix derivative and unnormalized second derivatives.

    Products omit selected components. This also works when some shifted
    component factors vanish at the negative real argument.
    """
    Z, first = 0, zeros(n)
    second = [zeros(n) for _ in directions]
    for labels, wt, _ in enumerate_graph(n, edges):
        ids = sorted(set(labels))
        V = [Matrix([int(j == c) for j in labels]) for c in ids]
        d = [1 + v.dot(marks) for v in V]
        Z += wt * prod(d)
        for i, v in enumerate(V):
            first += wt * prod(d[:i]+d[i+1:]) * v*v.T
        for i, j in combinations(range(len(V)), 2):
            a, b = V[i], V[j]
            h = wt * prod(t for k, t in enumerate(d) if k not in (i, j))
            for k, W in enumerate(directions):
                second[k] += h * (a.dot(W*a)*b*b.T + b.dot(W*b)*a*a.T
                                  - a.dot(W*b)*(a*b.T+b*a.T))
    N = first/Z
    return Z, N, [(W*N).trace()*N - B/Z for W, B in zip(directions, second)]


def verify(n, edges, m):
    # v=0 and i=1 are the two endpoints. The edge 01 is initially absent.
    Z, M, _ = polynomial(n, edges, m)
    Z1, M1, _ = polynomial(n, edges+[(0, 1, 1)], m)
    q = (Z1-Z)/Z
    T = (M1-M)*(Z1/Z)
    p = zeros(n-1, 1)
    H = []
    for i, j, w in edges:
        if i == 0:
            p[j-1] += w
        else:
            H.append((i-1, j-1, w))
    r, E = m[1:, :], eye(n-1)[:, 0]
    s, c = 1/q, 1/(q*(1+sum(p)))
    d = p-s*E
    W = diag(*d)+d*d.T
    u = p-sum(p)*c*E
    positive = u*u.T
    for j, w in enumerate(p):
        l = eye(n-1)[:, j] - c*E
        positive += w*l*l.T
    check(positive-s*(1-c)*E*E.T == W, "weight decomposition")
    _, N0, _ = polynomial(n-1, H, r+p)
    _, N, (K, L, J) = polynomial(n-1, H, r+d, [W, positive, E*E.T])
    check(q > N0[0, 0], "strict adjacent sign")
    check(1+m[0]+r.dot(N*d) == 0, "pole location")
    check(-T[1:, 1:] == M[0, 0]*(q-N0[0, 0])*K, "residue identity")
    check(K == L-s*(1-c)*J, "rank-one correction")
    check(L.is_positive_semidefinite and J.is_positive_semidefinite, "stable tests")
    corrected = K+diag(*[K[j, j]/r[j] for j in range(n-1)])
    check(corrected.is_positive_semidefinite, "example sign")
    if c >= 1:
        check(K.is_positive_semidefinite, "sufficient condition")
    return int(bool(c >= 1)), int(not K.is_positive_semidefinite)


if __name__ == "__main__":
    examples = [
        (4, [(0, 2, 1), (0, 3, 1), (1, 2, 1)]),
        (4, [(0, 3, 1), (1, 2, 3), (1, 3, 7), (2, 3, 4)]),
        (5, [(0, 2, 1), (0, 3, 2), (1, 2, 4), (2, 3, 1), (3, 4, 2), (1, 4, 3)]),
        (5, [(i, j, 1+i+j) for i, j in combinations(range(5), 2) if j != 1]),
    ]
    good = needed = 0
    for n, edges in examples:
        for m in (Matrix.ones(n, 1), Matrix([50, 40]+[1]*(n-2)),
                  Matrix([Rational(i+1, 7) for i in range(n)])):
            a, b = verify(n, edges, m)
            good += a
            needed += b
    print(f"Verified {len(examples)*3} real-shift residues and corrected forms.")
    print(f"The sufficient bound passed in {good} cases. The bare form failed in {needed}.")
