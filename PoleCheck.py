"""An exact matrix certificate for a crossed edge of a three-path graph."""
from sympy import Matrix, diag, eye, zeros
from itertools import product


def check(condition, name):
    if not condition:
        raise ArithmeticError(name)


def coefficients(n, edges, neighbours, i, j):
    # Unit tree edges, unit mark at each tree vertex, unit pole contacts.
    # Use S^{-1} U S with S_ii = sqrt(2)^colour(i) so all matrices
    # are rational. Multiply the skew direction by sqrt(2) when i,j
    # have opposite colours, then divide the second coefficient by 2.
    colour = {0: 0}
    while len(colour) < n:
        old = len(colour)
        for v, w in edges:
            if v in colour:
                colour[w] = 1 - colour[v]
            if w in colour:
                colour[v] = 1 - colour[w]
        check(old < len(colour), "connected tree")
    D = eye(n)
    for v, w in edges:
        for l, k in ((v, w), (w, v)):
            D[l, l] += 1
            D[l, k] = -2**colour[k]
    E = zeros(n)
    scale = 1
    if colour[i] == colour[j]:
        E[i, j], E[j, i] = 1, -1
    else:
        E[i, j], E[j, i] = 2**colour[j], -2**colour[i]
        scale = 2
    U = D.inv()
    p = Matrix([int(v in neighbours) for v in range(n)])
    r = Matrix.ones(n, 1)
    P = diag(*p)
    G = (D + P + eye(n)).inv()
    X, Y = U*E*U, G*E*G
    H = G*E*(U-G)*E*G
    L = P + P*U*P
    T0, T1, T2 = G*P*U, Y*P*U + G*P*X, H*P*U - Y*P*X
    F0 = G*L*G
    F1 = Y*L*G + G*L*Y + G*P*X*P*G
    F2 = H*L*G + G*L*H - Y*L*Y - Y*P*X*P*G - G*P*X*P*Y

    def pair(V, W):
        return V.T.multiply_elementwise(W)

    def outer(V, W):
        return V.diagonal().T*W.diagonal()

    N0 = pair(U, G)
    N2 = (pair(U, H) - pair(X, Y))/scale
    K0 = pair(U, F0) - pair(T0, T0) + outer(T0, T0)
    K2 = (pair(U, F2) - pair(X, F1) - pair(T0, T2) - pair(T2, T0)
          + pair(T1, T1) + outer(T0, T2) + outer(T2, T0) - outer(T1, T1))/scale

    def cost(V):
        return V + diag(*V.diagonal())

    g = 1 + sum(p) - ((P+p*p.T)*N0).trace()
    k = -((P+p*p.T)*N2).trace()
    A, B, C = -cost(N2), cost(K2), cost(K0)
    S, L = g*g*A - g*B + k*C, 2*g*A - B
    check(S*r == zeros(n, 1), "constant direction")
    check((r.T*A*r)[0] == k and (r.T*C*r)[0] == g*(g-1), "normalizations")
    check(g > 1 and k > 0, "positive parameters")
    V = Matrix.hstack(*(A*r).T.nullspace())
    check(V.shape == (n, n-1), "dimension")
    return g, k, L, S, A, [V.T*M*V for M in (S, S+L-(k/g**2)*C*r*r.T*C, A+L, A)]


def pivots(M):
    check(M == M.T, "symmetry")
    values = []
    while M.rows:
        values.append(M[0, 0])
        check(values[-1] != 0, "nonzero pivot")
        M = M[1:, 1:] - M[1:, :1]*M[:1, 1:]/M[0, 0]
    return values



def direct(n,edges,neighbours,i,j,t):
    n=n+1
    graph=[(i,j)]+edges+[(n-1,k) for k in neighbours]
    r=[1]*(n-1)+[t]
    Z,N=[0,0],[zeros(n-1),zeros(n-1)]
    for bits in product((False,True), repeat=len(graph)):
        labels=list(range(n))
        for take,(v,w) in zip(bits,graph):
            if take:
                if labels[v]==labels[w]:
                    break
                labels=[labels[v] if x==labels[w] else x for x in labels]
        else:
            m=[1]*n
            for l,s in zip(labels,r):m[l]+=s
            wt=1
            for s in m:wt*=s
            h=int(bits[0]);Z[h]+=wt
            for v in range(n-1):
                for w in range(n-1):
                    if labels[v]==labels[w]:N[h][v,w]+=wt//m[labels[v]]
    V=(Z[1]*N[0]-Z[0]*N[1])/Z[0]**2
    return V+diag(*V.diagonal())

if __name__ == "__main__":
    edges = [(0, 6), (6, 1), (1, 7), (7, 5), (5, 3), (3, 2), (4, 8), (8, 5)]
    g, k, L, S, A, matrices = coefficients(9, edges, [0, 2, 4], 1, 3)
    check(L.det() < 0, "indefinite linear coefficient")
    print(f"g0 = {g}, k = {k}. The original linear coefficient has negative determinant.")
    for h, M in enumerate(matrices):
        values = pivots(M)
        check(min(values) > 0, f"positive pivots at degree {h}")
        print(f"Degree {h}, {len(values)} positive pivots. Smallest is {min(values)}.")
    for t in [0, 1, 3]:
        value = direct(9, edges, [0, 2, 4], 1, 3, t)
        check((g+t)**2 * value == S+t*L+t**2*A, "independent enumeration")
    print("All three matrix comparisons with direct enumeration passed.")
