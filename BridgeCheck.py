"""Check the minimum-kernel decomposition using exact path data."""
from math import prod
from sympy import Matrix, Rational as Q, diag, zeros, ones

from ParallelCheck import check, path, positive


def verify(angles, marks, totals):
    _, _, (x, y, d, h), (U, V, a, b), (XX, YY, CC, DD) = path(angles, marks)
    X, Y, D = totals
    M = X+Y
    g = (X*Y+D)/(1+M)
    ell, A, B = g-D, Y-g, X-g
    K = A*x+B*y-M*d
    q = K/(M+2)
    L = A*XX+B*YY-(1+g)*CC+DD
    n, t = len(marks), prod(angles)
    T, omega = t**(-2)-1, d/h
    l = Matrix([prod(angles[:i+1]) for i in range(n)])
    u = Matrix([j**(-2)-1 for j in l])
    sigma = Matrix([T/j-1 for j in u])
    E, F = diag(*(i**(-2) for i in l))*U, V
    p = Matrix([f/e for f, e in zip(F, E)])
    r = diag(*sigma)*p
    mu = diag(*(m*i*i for m, i in zip(marks, l)))
    W = Matrix([[A, g+omega], [g+omega, B*(1+T)]])
    eta = (1+g+D)/(M+2)+(h-d)*ell/K
    check(0 < q < ell and positive(W), "budget and Gram positivity")
    C = Matrix.hstack(ones(n, 1), -p)
    N = Matrix(n, n, lambda i, j: min(sigma[i], sigma[j]))
    basis = Matrix.hstack(F, E)
    jumps = diag(*u)*mu*basis
    H = jumps.T*N*jumps
    H0 = Matrix([[t*t*(T*y-omega), omega], [omega, T*x-omega]])
    check(H0 == H+T*basis.T*mu*basis, "integrated Gram identity")
    residual = ones(n, 1)-r
    check((N*jumps).multiply_elementwise(C)*ones(2, 1) == residual, "moment")
    check(q*(W.det()-eta*(W.adjugate()*H0).trace()) ==
          T*((1+g+D)*q*(ell-q)+q*(D-d)**2+(ell-q)*d**2), "budget identity")
    check(eta*(W.inv()*H).trace() < 1, "strict Gram bound")
    normal = diag(*(1/(v*j) for v, j in zip(U, u)))
    adj = diag(*[(A*(U[i]/l[i])**2+B*(V[i]*l[i]/t)**2
                  -2*(g+omega)*U[i]*V[i])/marks[i] for i in range(n)])
    first = (1+Y)*ones(n, 1)+(1+X)*r
    second = N.multiply_elementwise(C*W*C.T)
    check(T*normal*(L-adj-ell/K*(b-a)*(b-a).T)*normal ==
          first*first.T/(M+2)+second-eta*residual*residual.T, "local decomposition")


def run(seed, lengths):
    paths = []
    X = Y = D = Q(0)
    for k, size in enumerate(lengths):
        angles = [Q(1+(i+3*k+seed) % 6, 8+(2*i+seed) % 4) for i in range(size)]
        marks = Matrix([Q(1+(i+seed) % 5, 3+(k+seed) % 3) for i in range(size-1)])
        _, _, (x, y, d, _), _, _ = path(angles, marks)
        X, Y, D = X+x, Y+y, D+d
        paths.append((angles, marks))
    for angles, marks in paths:
        verify(angles, marks, (X, Y, D))


if __name__ == "__main__":
    examples = [(2, 2), (2, 3), (3, 4), (2, 3, 4), (5, 6, 7), (2, 4, 5, 8)]
    for seed, lengths in enumerate(examples):
        run(seed, lengths)
    print(f"Verified all {sum(map(len, examples))} path decompositions in {len(examples)} bundles.")
    print("Verified moments, Gram identities and bounds, determinant budgets and local matrices.")
