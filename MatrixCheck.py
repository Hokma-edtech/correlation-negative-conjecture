"""Exact algebra checks for the matrix stability obstruction.

Runs with Python 3.10+ and SymPy. The analytic argument uses Hurwitz's
theorem and the multiaffine real stability criterion as in the paper.
"""
from itertools import combinations
import sympy as S

Q = S.Rational


def check(expr, label):
    if S.expand(expr) != 0:
        raise ArithmeticError(label)


def partition(links):
    out = list(range(4))
    for i, j in links:
        x, y = out[i], out[j]
        if x == y:
            return None
        out = [x if t == y else t for t in out]
    return tuple(out.index(t) for t in out)


def table():
    edges = list(combinations(range(4), 2))
    weights = {e: Q(1) if e in ((0, 1), (2, 3)) else Q(1, 8) for e in edges}
    T = {}
    for k in range(4):
        for links in combinations(edges, k):
            r = partition(links)
            if r is not None:
                T[r] = T.get(r, 0) + S.prod(weights[e] for e in links)
    if len(T) != 15:
        raise ArithmeticError("partition count")
    check(T[0, 0, 0, 0] - Q(81, 128), "original one-block mass")
    T[0, 0, 0, 0] += Q(3, 32)
    n = sum(T.values())
    A = sum(w for r,w in T.items() if r[0] != r[1])
    B = sum(w for r,w in T.items() if r[2] != r[3])
    u = sum(w for r,w in T.items() if len(set(r)) >= 3
            and r[0] != r[1] and r[2] != r[3])
    check(n*u/(A*B) - Q(2427, 2401), "obstruction ratio")
    return T


def trivariate():
    x, y, z = S.symbols("x y z")
    a, b, c, d, e, f, g, h = S.symbols("a b c d e f g h")
    P = a + b*x + c*y + d*z + e*x*y + f*x*z + g*y*z + h*x*y*z
    def diff(F, i, j):
        return S.expand(F.diff(i)*F.diff(j) - F*F.diff(i,j))
    D, E = diff(P,x,y), diff(P,x,z)
    check(S.discriminant(D,z) - S.discriminant(E,y), "equal discriminants")
    check(E.coeff(y,2) - diff(P.diff(y),x,z), "leading coefficient")
    print("Trivariate discriminant propagation verified.")


def verify():
    T = table()
    x, y, t, s, c, d = S.symbols("x y t s c d")
    # The columns of O are sqrt(2) times the orthonormal contrast and sum vectors.
    O = S.Matrix([[1,0,1,0],[-1,0,1,0],[0,1,0,1],[0,-1,0,1]])
    M = O*S.diag(x,y,S.Matrix([[2*t,2*c],[2*c,2*s]]))*O.T/2
    f = 0
    for r, wt in T.items():
        C = S.Matrix([[int(a == b) for b in r] for a in sorted(set(r))])
        f += wt*(S.eye(C.rows)+C*M*C.T).det(method="berkowitz")
    f = S.expand(f)
    v = S.Matrix([1,t,s,c,d])
    A4 = S.Matrix([[809,2452,2452,1432,5344],[392,784,1008,416,1664],
                   [392,1008,784,416,1664],[176,320,320,128,512]])
    D,B,C,A = A4*v
    check(128*f - (D+B*x+C*y+A*x*y).subs(d,t*s-c*c), "matrix expansion")
    G = S.Matrix([[705,376,376,-920,32],[376,352,320,-832,512],
                  [376,320,352,-832,512],[-920,-832,-832,2560,-1024],
                  [32,512,512,-1024,2048]])
    check(1024*(f.diff(x)*f.diff(y)-f*f.diff(x,y))-
          (v.T*G*v)[0].subs(d,t*s-c*c), "matrix Rayleigh form")
    if [G[:i,:i].det() for i in range(1,6)] != [
            705,106784,6112256,3052339200,298634444800]:
        raise ArithmeticError("leading principal minors")
    print("All 15 states and the positive definite Gram matrix verified.")
    X,Y,p,r,q = S.symbols("X Y p r q")
    fc = f.subs({x:X-Q(13,4),y:Y-Q(13,4),t:(p-Q(5,4))/2,
                 s:(q-Q(5,4))/2,c:(r+Q(1,4))/2})
    H = p*q-r**2-Q(1,8)
    check(fc.diff(X)-Y*H+p+q/8,"first contrast")
    check(fc.diff(Y)-X*H+q+p/8,"second contrast")
    z,w,u1,u2,b1,b2 = S.symbols("z w u1 u2 b1 b2")
    # V in basis (a,b) has diagonal u1+z, u2+w and off-diagonal r.
    Hbasis = (u1+z)*(u2+w)-r**2-Q(1,8)
    check(Hbasis.diff(z)*Hbasis.diff(w)-Hbasis*Hbasis.diff(z,w)-r**2-Q(1,8),
          "determinant difference")
    for coeff in (b1*b1+b2*b2/8,b2*b2+b1*b1/8):
        const, slope = S.symbols("const slope")
        cubic = Y*Hbasis-(const+slope*z+coeff*w)
        check(S.expand(cubic.diff(Y)*cubic.diff(z)-
                       cubic*cubic.diff(Y,z)).coeff(w,2)-coeff,
              "positive leading coefficient")
    print("Centered contrast derivatives and their leading coefficients verified.")
    trivariate()


if __name__ == "__main__":
    verify()
