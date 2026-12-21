"""Rational certificate for matrix stability of the modified partition table.

All determinants and coefficient comparisons use exact arithmetic.
The graph is enumerated after suppressing the three paths.
"""
from sympy import Matrix, Poly, Rational, expand, eye, linsolve, symbols, zeros

from DirectPairCheck import E, F, join, table


def counts():
    masses = table(6, [(0, 4, 3), (1, 4, 3), (2, 5, 3), (3, 5, 3), (4, 5, 1)])
    for edge, weight in [((0, 2), 11), ((1, 3), 11), ((1, 2), 1106),
                         (E, 10000), (F, 10000)]:
        for state, mass in list(masses.items()):
            new = join(state, edge)
            if new is not None:
                masses[new] = masses.get(new, 0) + mass*weight
    masses[0, 0, 0, 0] += 3724
    assert len(masses) == 15 and masses[0, 1, 2, 3] == 62
    return {key: Rational(value, 62) for key, value in masses.items()}


def polynomial(X):
    masses = counts()
    M = X - eye(4)
    for state, value in masses.items():
        if len(set(state)) == 3:
            i, j = next((i, j) for i in range(4) for j in range(i)
                        if state[i] == state[j])
            v = eye(4)[:, i] - eye(4)[:, j]
            M -= value * v * v.T
    out = 0
    for state, value in masses.items():
        C = Matrix([[int(i == k) for i in state] for k in sorted(set(state))])
        out += value*(eye(C.rows) + C*M*C.T).det(method="berkowitz")
    return expand(out)


def verify_cubic(Q, X, index):
    Y = X.minor_submatrix(index, index)
    residual = expand(Q.diff(X[index, index]) - Y.det())
    constant = residual.subs({v: 0 for v in Y.free_symbols})
    W = Matrix(3, 3, lambda i, j: -residual.diff(Y[i, j]) / (1 if i == j else 2))
    assert expand(residual + (W*Y).trace() - constant) == 0
    a, b = [(42491, 4251671), (207, 42491)][index]
    assert 3844*W == Matrix([[38444032, -216, -216], [-216, a, -135], [-216, -135, b]])
    assert constant == Rational(1787330, 29791)
    assert W == W.T and all(W[:i, :i].det() > 0 for i in range(1, 4))
    assert 4*W.det() > constant**2
    print("Derivative", index, "volume margin", 4*W.det() - constant**2)


def verify_gram(target, vector, variables):
    n = len(vector)
    G = zeros(n)
    coefficients = {}
    for i, v in enumerate(vector):
        for j, u in enumerate(vector[:i+1]):
            entry = symbols(f"g{i}_{j}")
            G[i, j] = G[j, i] = entry
            for mon, value in Poly(v*u, *variables).terms():
                coefficients[mon] = (coefficients.get(mon, 0)
                                     + (1 if i == j else 2)*value*entry)
    for mon, value in Poly(target, *variables).terms():
        coefficients[mon] = coefficients.get(mon, 0) - value

    zeroes = [(0, i) for i in range(5, 14)] + [
        (2, 4), (2, 13), (3, 13), (4, 13), (12, 9), (10, 8)]
    unknowns = sorted(G.free_symbols, key=str)
    equations = list(coefficients.values()) + [G[i, j] for i, j in zeroes]
    solution, = linsolve(equations, unknowns)
    G = G.xreplace(dict(zip(unknowns, solution)))
    assert not G.free_symbols and G == G.T
    assert all(G[i, j] == 0 for i, j in zeroes)
    v = Matrix(vector)
    assert expand((v.T*G*v)[0] - target) == 0
    minors = [G[:i, :i].det() for i in range(1, n+1)]
    assert min(minors) > 0
    assert [int(100*a//b) for a, b in zip(minors, [1]+minors)] == [
        181764022, 1000104, 44, 18065, 1150696, 11054780, 1106169522,
        53698, 11031934, 110604, 1105, 932, 4, 1000097]
    print("Exact Gram identity and", n, "positive leading principal minors.")


def check():
    a, b, c, d, e, f, p, q, r, s = symbols("a b c d e f p q r s")
    X = Matrix([[a, b, p, q], [b, c, r, s], [p, r, d, e], [q, s, e, f]])
    Q = polynomial(X)
    for index in (0, 1):
        verify_cubic(Q, X, index)
    H, R = X[2:, 2:], X[:2, 2:]
    h = H.det() - 10000 - Rational(1008, 961)
    U = Matrix([[Q.diff(c), -Q.diff(b)/2],
                [-Q.diff(b)/2, Q.diff(a)]]).subs({a: 0, b: 0, c: 0})
    V = Q.subs({a: 0, b: 0, c: 0})
    assert expand(Q - h*(a*c-b*b) - a*U[1, 1] - c*U[0, 0] + 2*b*U[0, 1] - V) == 0
    target = expand(U.det() - h*V)
    assert expand(Q.diff(a)*Q.diff(c) - Q*Q.diff(a, c)
                  - (h*b + U[0, 1])**2 - target) == 0
    vector = [1, h, d, e, f, p, q, r, s, *list(R*H.adjugate()), R.det()]
    verify_gram(target, vector, (d, e, f, p, q, r, s))


if __name__ == "__main__":
    check()
