"""Symbolic identities for gluing aligned double stars and three-terminal pieces.
Run with Python 3 and SymPy. All coefficients are exact.
"""
from itertools import combinations, product
import sympy as S

def check(lhs, rhs, label):
    if S.cancel(lhs-rhs) != 0:
        raise ArithmeticError(label)

def local(single):
    # h = reciprocal of the weight of the middle edge, h = 0 for a single hub.
    a,b,c,d,h = S.symbols("a b c d h", positive=True)
    if single:
        h = S.Integer(0)
    U,V = a+b,c+d
    D = 1+U+V+h*(1+U)*(1+V)
    alpha,beta = V*(1+h*(1+U))/D, U*(1+h*(1+V))/D
    gamma = 1-alpha-beta
    s = U*V/D
    r = (a/U,b/U)
    z = (c/V,d/V)
    R,C = r[0]*r[1],z[0]*z[1]
    P = a*b*c*d/D**2
    L = h*P
    K = P*gamma+L*(1+2*s)/2
    check(alpha*beta, s*(gamma+h*(1+s)), "product")
    check(gamma+h*s, (1+h)/D, "residual")
    check(1-alpha,(1+U)*(1+h)/D,"row fraction")
    check(1-beta,(1+V)*(1+h)/D,"column fraction")
    check(s*s*R*C,P,"opposite products")
    x,y,w,z1 = a*c/D,a*d/D,b*d/D,b*c/D
    m,n = a*b*(1+h*(1+V))/D,c*d*(1+h*(1+U))/D
    F = [alpha*s*ri*C for ri in r]
    G = [beta*s*zi*R for zi in z]
    # K4 baseline, with optional triple connections.
    check(a*b*c*d*h/D-m*n,-P-L,"aligned double pair")
    check(-x*w,-P,"crossed double pair")
    check(-y*z1,-P,"crossed double pair")
    for i,row in enumerate((a,b)):
        X,Y = row*c/D,row*d/D
        check(row*c*d/D-X*Y-n*(X+Y)-F[i],P,"row triple")
    for i,col in enumerate((c,d)):
        X,Y = col*a/D,col*b/D
        check(col*a*b/D-X*Y-m*(X+Y)-G[i],P,"column triple")
    # For K4 the only triples of edges that are not trees are triangles.
    tree = sum(S.prod(t) for t in combinations((m,n,x,y,z1,w),3))
    tree -= m*(x*z1+y*w)+n*(x*y+z1*w)
    formal = F[0]*(m+z1+w)+F[1]*(m+x+y)+G[0]*(n+y+w)+G[1]*(n+x+z1)
    check(a*b*c*d/D-tree-formal,2*K-P-L*s,"all four")
    print("Single hub verified." if single else "Aligned double star verified.")

def gluing():
    # Residual on partitions with at most two blocks.
    P,L,K,s,v = S.symbols("P L K s v")
    defects = {"0011":-P-L,"0101":-P,"0110":-P,
               "0111":P,"0100":P,"0010":P,"0001":P,"0000":2*K-P-L*s}
    check(sum(defects.values()), 2*K-L*(1+s),"empty external state")
    for i,j in combinations(range(4),2):
        weight = sum(m for pi,m in defects.items() if pi[i]!=pi[j])
        check(weight, -L if i<2<=j else 0,"one external join")
    check(sum(defects.values())-L*v, 2*K-L*(1+s+v),"total residual")
    print("Gluing residual verified.")

def global_difference():
    # Aggregate K4 baseline, row triples F, column triples G, total defects K,L.
    a,b,x,y,z,w,f0,f1,g0,g1,K,L = S.symbols("a b x y z w f0 f1 g0 g1 K L")
    r0,r1,c0,c1 = x+y,z+w,x+z,y+w
    u = 1+r0+r1
    edges=(a,b,x,y,z,w)
    tree = sum(S.prod(t) for t in combinations(edges,3))-a*(x*z+y*w)-b*(x*y+z*w)
    n = 1+sum(edges)+sum(S.prod(t) for t in combinations(edges,2))+tree
    n += f0*(1+a+r1)+f1*(1+a+r0)+g0*(1+b+c1)+g1*(1+b+c0)+2*K-L*u
    A = u*(1+b)+c0*c1+f0+f1
    B = u*(1+a)+r0*r1+g0+g1
    rhs = (x*w-y*z)**2+x*w*(1+x+w)+y*z*(1+y+z)
    rhs -= f0*r1*(1+r1)+f1*r0*(1+r0)+g0*c1*(1+c1)+g1*c0*(1+c0)
    rhs += (f0+f1)*(g0+g1)+L*u**2-2*K*u
    check(A*B-u*n,rhs,"global difference")
    print("Global Rayleigh difference verified.")

def decomposition():
    # R and C are variances of the two Bernoulli coordinates.
    s,h,a,b,R,C,T = S.symbols("s h alpha beta R C T")
    gamma = 1-a-b
    eta = gamma+s*h
    P = s*s*R*C
    L = h*P
    K = P*gamma+L*(1+2*s)/2
    # T is the sum of all cross masses. The weighted variance bound contributes
    # P*eta*T^2/s. Its tangent at T=s leaves L*(T-s) for mixed pairs.
    own = 2*P*gamma+a*b*P
    lhs = own+P*eta*T**2/s+L*(1+2*T)-2*K*(1+T)
    rhs = P*eta*(T-s)**2/s+L*(T-s)+P*(a*b-s*(gamma+h*(1+s)))
    check(lhs,rhs,"tangent and pure quadratic")
    r,c,r1,c1,a1,b1,h1,s1 = S.symbols("r c r1 c1 a1 b1 h1 s1")
    R,C,R1,C1 = r*(1-r),c*(1-c),r1*(1-r1),c1*(1-c1)
    D = r*(1-r1)+r1*(1-r)
    H = c*(1-c1)+c1*(1-c)
    check(D,R+R1+(r-r1)**2,"row overlap")
    check(H,C+C1+(c-c1)**2,"column overlap")
    # Mixed coefficient, divided by s*s1.
    mixed = (D*H-D*(a*C+a1*C1)-H*(b*R+b1*R1)
             +a*C*b1*R1+a1*C1*b*R+s*h*R*C+s1*h1*R1*C1)
    factored = ((D-b*R-b1*R1)*(H-a*C-a1*C1)
                -(a*b-s*h)*R*C-(a1*b1-s1*h1)*R1*C1)
    check(mixed,factored,"mixed factorization")
    check((1-a)*(1-b)-(a*b-s*h),eta,"mixed diagonal")
    print("Tangent, self and mixed identities verified.")

def variance():
    r,c = S.symbols("r c")
    rows,cols = (r,1-r),(c,1-c)
    z = S.symbols("x y z w")
    T = sum(z)
    X = (z[0]+z[1],z[2]+z[3])
    Y = (z[0]+z[2],z[1]+z[3])
    R2 = sum(X[i]**2/rows[i] for i in range(2))
    C2 = sum(Y[j]**2/cols[j] for j in range(2))
    total,residual = 0,0
    for i,j in product(range(2),repeat=2):
        mass=rows[i]*cols[j]
        val=z[2*i+j]
        total += val**2/mass
        residual += mass*(val/mass-X[i]/rows[i]-Y[j]/cols[j]+T)**2
    check(total-R2-C2+T**2,residual,"weighted interaction")
    check(R2-T**2,(X[0]-r*T)**2/(r*(1-r)),"row variance")
    check(C2-T**2,(Y[0]-c*T)**2/(c*(1-c)),"column variance")
    print("Weighted variance identities verified.")

if __name__ == "__main__":
    local(True)
    local(False)
    gluing()
    global_difference()
    decomposition()
    variance()
