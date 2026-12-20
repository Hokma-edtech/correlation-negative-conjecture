"""General symmetric perturbation. All identities use exact arithmetic."""
from itertools import combinations
from sympy import Rational as Q, Matrix, prod, symbols, expand, diag, eye, Poly, discriminant


def zero(expr, label):
    if expand(expr) != 0:
        raise ArithmeticError(label)


def require(ok, label):
    if not ok:
        raise ArithmeticError(label)


def forest_table(a,b,e):
    edges = list(combinations(range(4),2))
    wt = {ij: a if ij in ((0,1),(2,3)) else b for ij in edges}
    mass = {}
    for k in range(4):
        for links in combinations(edges,k):
            roots = list(range(4))
            for i,j in links:
                left,right = roots[i], roots[j]
                if left == right:
                    break
                roots = [left if x == right else x for x in roots]
            else:
                pat = tuple(roots.index(x) for x in roots)
                mass[pat] = mass.get(pat,0) + prod(wt[ij] for ij in links)
    require(len(mass)==15,"partition count")
    mass[0,0,0,0] += e
    n = sum(mass.values())
    A = sum(w for r,w in mass.items() if r[0]!=r[1])
    B = sum(w for r,w in mass.items() if r[2]!=r[3])
    u = sum(w for r,w in mass.items() if len(set(r))>=3 and r[0]!=r[1] and r[2]!=r[3])
    zero(A-B,"symmetry")
    zero(A-((1+2*b)**2+a*(1+4*b)),"A")
    zero(u*n-A*B-(1+4*b)*e+2*b*b*(1+2*b),"excess")
    return mass


def formula():
    x,y,p,q,r,a,b,e = symbols("x y p q r a b e")
    # Direct reconstruction on all 15 states in the contrast basis.
    T = forest_table(a,b,e)
    O = Matrix([[1,0,1,0],[-1,0,1,0],[0,1,0,1],[0,-1,0,1]])
    L = Matrix([[a+2*b,-a,-b,-b],[-a,a+2*b,-b,-b],
                [-b,-b,a+2*b,-a],[-b,-b,-a,a+2*b]])
    V = Matrix([[p,r],[r,q]])
    M = O*diag(x,y,V)*O.T/2-eye(4)-L
    P=0
    for pat,wt in T.items():
        C = Matrix([[int(i==j) for i in pat] for j in sorted(set(pat))])
        P += wt*(eye(C.rows)+C*M*C.T).det(method="berkowitz")
    d = p*q-r*r
    f = x*y*(d-b)-x*(a*p+b*q)-y*(a*q+b*p)-b*d+2*e*(p+q+2*r)+a*a+2*b*b-3*e
    zero(P-f,"block formula")
    D = f.diff(x)*f.diff(y) - f*f.diff(x,y)
    u = (p+q)/2
    v = d-b
    # Keep denominators in the last coefficient cleared using 4*a*b.
    squares = (4*a*b*u-2*e*v)**2 + 4*a*b*(a-b)**2*r*r - 16*a*b*e*r*v
    zero(4*a*b*D - squares + 4*e**2*v*v - 4*a*b*(b*v*v+(3*e-2*a*b)*v+b*(a-b)**2),
         "first completed square")
    # Equivalent denominator-free version of the two completed squares.
    coef = a*b*(a-b)**2
    H = a*b*b*(a-b)**2-e*e*(a+b)**2
    zero(coef*D - (a-b)**2*(2*a*b*u-e*v)**2 - a*b*((a-b)**2*r-2*e*v)**2
         - H*v*v - coef*(3*e-2*a*b)*v - coef*b*(a-b)**2,
         "two completed squares")
    s = symbols("s")
    poly = H*s**2 + coef*(3*e-2*a*b)*s + coef*b*(a-b)**2
    margin = 4*a*(a-b)**2*b**2 - a*(3*e-2*a*b)**2 - 4*e**2*(a+b)**2
    zero(discriminant(poly,s)+coef*b*(a-b)**2*margin,"discriminant")
    print("Symmetric perturbation, block formula and completed squares verified.")


def check_examples():
    for a,b,e in ((Q(1),Q(1,8),Q(3,32)),(Q(9,8),Q(3,23),Q(5,46))):
        ratio=1+((1+4*b)*e-2*b*b*(1+2*b))/((1+2*b)**2+a*(1+4*b))**2
        gap=4*(a-b)**2*b**2-(3*e-2*a*b)**2-4*e**2*(a+b)**2/a
        require(gap>0 and ratio>1,"stability margin or ratio")
        if a==1:
            require(ratio==Q(2427,2401),"first example")
        else:
            require(ratio>Q(90,89),"second example")
        print("a, b, epsilon =",a,b,e,"margin =",gap,"ratio =",ratio)


def propagation():
    x,y,z,w = symbols("x y z w")
    a,b,c,d,e,f,g,h = symbols("a b c d e f g h")
    P = a+b*x+c*y+d*z+e*x*y+f*x*z+g*y*z+h*x*y*z
    def diff(F,i,j):
        return expand(F.diff(i)*F.diff(j)-F*F.diff(i,j))
    D,E = diff(P,x,y),diff(P,x,z)
    zero(discriminant(D,z)-discriminant(E,y),"trivariate discriminants")
    zero(E.coeff(y,2)-diff(P.diff(y),x,z),"leading Rayleigh coefficient")
    u,v,k,m,n = symbols("u v k m n")
    H=(u+z)*(v+w)-k**2-b
    zero(diff(H,z,w)-k**2-b,"determinant difference")
    linear = a + m*z + n*w
    zero(diff(y*H-linear,y,z).coeff(w,2)-n,"positive leading coefficient")
    print("Propagation identities verified.")


if __name__=="__main__":
    formula()
    check_examples()
    propagation()
