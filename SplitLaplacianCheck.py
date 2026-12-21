"""Exact check of the derivative, pinning and Laplacian identities."""
from itertools import combinations
from math import prod
from sympy import Matrix, Rational, diag, zeros


def check(condition, name):
    if not condition:
        raise ArithmeticError(name)


def forests(n, edges):
    for k in range(n):
        for subset in combinations(edges, k):
            labels, weight = list(range(n)), 1
            for i, j, w in subset:
                if labels[i] == labels[j]:
                    break
                labels = [labels[i] if v == labels[j] else v for v in labels]
                weight *= w
            else:
                yield weight, labels


def response(n, edges, p, l):
    # Vertices n and n+1 are v and i. Enumerate each forest once
    # and record both outcomes when the edge can be inserted.
    graph = list(edges)
    graph += [(n, j, w) for j, w in enumerate(p) if w]
    graph += [(n+1, j, w) for j, w in enumerate(l) if w]
    total = [0, 0]
    corr = [zeros(n+2), zeros(n+2)]
    for w, labels in forests(n+2, graph):
        for a in range(2):
            if a:
                if labels[n] == labels[n+1]:
                    break
                labels = [labels[n] if v == labels[n+1] else v for v in labels]
            total[a] += w
            for j, v in enumerate(labels):
                for k, u in enumerate(labels):
                    if u == v:
                        corr[a][j, k] += w
    q = Rational(total[1], total[0])
    C = (corr[1]-q*corr[0])/total[0]
    c, d = C[:n, n], C[:n, n+1]
    return q, c*d.T+d*c.T-q**2*C[:n, :n]


def marked(n, edges, m, probe, lam):
    # Each component contributes the affine factor d=1+m(C)
    # with derivative z(C). F is its indicator block divided by d.
    rows = []
    for w, labels in forests(n, edges):
        a = Matrix([[int(u == v) for u in labels] for v in sorted(set(labels))])
        d = [1+v for v in a*m]
        F = a.T*diag(*[1/v for v in d])*a
        rows.append((w*prod(d), F))
    total = sum(w for w, F in rows)
    N = sum((w*F for w, F in rows), zeros(n))/total

    def variation(z):
        Z = diag(*z)
        D1, D2, K = zeros(n), zeros(n), zeros(n)
        for w, F in rows:
            L = F*Z
            h = L.trace()
            D1 += w*((F-N)*h-L*F)
            D2 += w*((F-N)*(h**2-(L*L).trace())/2-h*L*F+L*L*F)
            K += w*(F*z*z.T*F-(z.T*F*z)[0]*(F-N))
        D1 /= total
        D2 = D2/total-(N*Z).trace()*D1
        return D1, D2, K/total

    first, half, K = variation(probe)
    B = half+2*lam*first+lam**2*N-K+N*probe*probe.T*N
    diag_response = []
    for i in range(n):
        y = probe.copy()
        y[i] -= lam/N[i, i]
        _, L, Ky = variation(y)
        diag_response.append(Ky[i, i]-L[i, i])
    check(B*m == Matrix(diag_response), "shifted pinning identity")
    Lap = diag(*[(B*m)[i]/m[i] for i in range(n)])-B
    return N, first, B, Lap


def test(edges, p, l, z, lam):
    n = len(p)
    p, l, z = map(Matrix, (p, l, z))
    q, H = response(n, edges, p, l)
    m = p+l
    N, first, B, Lap = marked(n, edges, m, z, lam)
    u, du = (p.T*N*l)[0], (p.T*first*l)[0]
    check(q*(1+u) == 1, "connection odds")
    check((z.T*H*z)[0] == 2*q**4*((p.T*B*l)[0]-2*lam*du-lam**2*u+du**2),
          "endpoint deletion")
    diag_sum = sum(p[i]*l[i]*(B*m)[i]/m[i] for i in range(n))
    check((p.T*B*l)[0] == (p.T*Lap*p)[0]+diag_sum, "split identity")
    return B, Lap


if __name__ == "__main__":
    examples = [
        ([(0, 1, 1), (1, 2, 1)], [1, 0, 1], [0, 1, 0], [-1, -1, 1], 0),
        ([], [1, 2, 0], [0, 0, 3], [1, 2, -1], -2),
        ([(0, 1, 2), (1, 2, 4), (0, 2, 1)], [3, 5, 0], [0, 1, 7],
         [1, -2, 4], Rational(1, 2)),
        ([(i, j, 1+i+2*j) for i, j in combinations(range(4), 2)],
         [2, 0, 1, 3], [0, 2, 4, 0], [1, 2, -3, 1], Rational(-2, 3)),
    ]
    for k, data in enumerate(examples):
        B, Lap = test(*data)
        if k == 0:
            print("Path example B =", B)
            print("Path example Laplacian =", Lap)
    print(f"All four identities hold on {len(examples)} examples.")
