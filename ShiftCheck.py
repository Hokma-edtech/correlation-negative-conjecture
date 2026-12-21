"""Exact certificates for the comparison after completing one square."""
from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations
from math import comb
from sympy import Poly, symbols, expand, Rational

from NineCheck import PAIRS, forest_dp, graph

t, u = symbols("t u")


def four():
    # Tag the two variable activities and give them unit weights in the count.
    rows = [(0,F(1,2),0),(0,1,F(1,32)),(F(1,16),0,F(1,32)),(F(1,2),8,0)]
    return [(k+3,j,w) for k,row in enumerate(rows) for j,w in enumerate(row)] + [
        (3,4,1),(3,5,1),(4,6,F(17,14))]


def tables():
    tags = {(3,4):1,(4,1):2,(3,5):4}
    data = defaultdict(lambda: defaultdict(F))
    order = [0,3,1,2,4]
    for (state, mask), mass in forest_dp(7, four(), tags).items():
        pairs = [k+1 for k,(i,j) in enumerate(PAIRS) if state[i]==state[j]]
        idx = 4 if len(pairs)==3 else sum(pairs)
        deg = 7-len(set(state))-(mask&1)
        # Multiply by 2(2+u), with B2=(1+u)/2 and AC=3/(32(2+u)).
        q = Poly(1,t,u)
        q *= 1+u if mask&2 else 2
        q *= F(3,32) if mask&4 else 2+u
        for (_,k),c in q.terms():
            data[mask&1,idx][deg,k] += mass*c
    return [[Poly.from_dict(data[b,idx], (t,u)) for idx in order] for b in range(2)]


def compare():
    U,V=tables()
    n,x,y,z,r=U
    X=U[1:4]
    a,b,c,d,e,f,g,h,i,j=[U[i]*V[j]-V[i]*U[j] for i,j in combinations(range(5),2)]
    v=[a,b,c]
    q=a*b+a*c+b*c
    N=a*(d+c)+e*(a+c)+f*(a+b)
    T=a*N+(a+b)*(a*g+e*f)
    upper=[a,b,-c,-e,-f,a+c,b+c,q,N,T]
    F0=sum(v)+d
    L0=sum(U)
    B=[sum(v)-p for p in v]
    A=[sum(X)+n-p for p in X]
    I=[F0*(n+X[l])-v[l]*L0 for l in range(3)]
    C=[F0*A[l]-B[l]*L0 for l in range(3)]
    I1=[[B[l]*(n+X[m])-v[m]*A[l]+(n*F0 if l==m else 0)
         for m in range(3)] for l in range(3)]
    C1=[[B[l]*A[m]-B[m]*A[l]+(n*F0 if l!=m else 0)
         for m in range(3)] for l in range(3)]
    lower=[q]
    for i in range(3):
        j,k=(i+1)%3,(i+2)%3
        lower.extend([B[i],F0-B[i],I[i],C[i],C1[j][i]+C1[k][i]-n*B[i]])
        for j in range(3):
            if j!=i:
                lower.append(C1[j][i])
            if i!=j and i+j==1:
                w=I1[j][i]
                lower.extend([n*C[j]*q-(v[i]+v[j])*w*w,C1[i][j]-2*w,I1[i][i]-w])
            else:
                lower.append(I1[j][i])

    def certify(ps, high):
        stats=[]
        for j,p in enumerate(ps):
            m=p.degree(t)
            val=defaultdict(int)
            for (a,b),c in p.terms():
                for k in range((a if high else m-a)+1):
                    if high:
                        val[k,b]+=c*comb(a,k)*2**(a-k)
                    else:
                        val[a+k,b]+=c*comb(m-a,k)*2**a
            assert min(val.values())>=0
            assert any(v>0 for (i,l),v in val.items() if l==0 and (not high or i==0))
            stats.append(sum(int(bool(v>0)) for v in val.values()))
        return stats
    high=certify(upper,True)
    low=certify(lower,False)
    assert high==[32,32,32,36,36,32,32,104,111,239]
    assert len(low)==35 and sum(low)==2432
    print("Upper interval: 10 polynomials,",sum(high),"positive coefficients.")
    print("Lower interval: 35 polynomials,",sum(low),"positive coefficients.")
    for p in [-N,-(x*(b+c)+y*c),a,b,-c,-e,-f]:
        check=p.eval(t,1).transform(Poly(u,u),Poly(u+1,u))
        assert check.degree()==p.eval(t,1).degree() and min(check.all_coeffs())>0
    print("Both earlier sufficient conditions fail at scale 1 for 0 <= u <= 1.")


def order_test():
    U,V=tables()
    right=graph(((0,0,3),(2,2,0),2,4,0),3)
    table=[[0]*5 for _ in range(2)]
    for (state,mark),mass in forest_dp(6,right,{(3,4):1}).items():
        pairs=[k+1 for k,(i,j) in enumerate(PAIRS) if state[i]==state[j]]
        idx=4 if len(pairs)==3 else sum(pairs)
        index=[0,3,1,2,4].index(idx)
        table[mark][index]+=mass*t**(6-len(set(state))-mark)
    O,P=[[Poly(p,t,u) for p in row] for row in table]
    def compatible(A,B):
        return (A[0]*sum(B)+B[0]*sum(A[1:])+
                sum(A[i]*B[j]+A[j]*B[i]for i,j in combinations([1,2,3],2)))
    delta=compatible(U,P)*compatible(V,O)-compatible(U,O)*compatible(V,P)
    lead=3*(102925611456*u**3+1092879480212*u**2+
            3817675232924*u+4398338341277)*Rational(1,25690112)
    assert delta.degree(t)==14
    assert expand(delta.as_expr().coeff(t,14)-lead)==0
    edges=four()+graph(((0,0,3),(2,2,0),2,4,0),7)
    for removed in range(10):
        reached={int(removed==0)}
        for _ in range(9):
            for i,j,w in edges:
                if w and removed not in (i,j) and (i in reached or j in reached):
                    reached.update((i,j))
        assert len(reached)==9
    print("One ten-vertex block with degree 14 and positive leading term for all u >= 0.")


def verify_expansion():
    p=symbols("p0:3")
    v=symbols("v0:3")
    h=symbols("h0:3")
    F0,L0,r=symbols("F0 L0 r")
    s=1-r
    y=(1,-r,-s)
    A=[1+sum(p)-val for val in p]
    B=[sum(v)-val for val in v]
    Fh=F0+sum(B[i]*h[i] for i in range(3))
    Lh=L0+sum(A[i]*h[i] for i in range(3))+sum(h[i]*h[j] for i,j in combinations(range(3),2))
    G=Fh*(1+sum((p[i]+h[i])*y[i]**2 for i in range(3)))-Lh*sum(v[i]*y[i]**2 for i in range(3))
    C=[F0*A[i]-L0*B[i] for i in range(3)]
    I=F0*(1+p[0])-L0*v[0]
    def M(i,j):
        return B[i]*A[j]-B[j]*A[i]+(F0 if i!=j else 0)
    def J(i):
        return B[i]*(1+p[0])-A[i]*v[0]+(F0 if i==0 else 0)
    X=r*h[1]+h[0]
    Y=s*h[2]+h[0]
    rhs=(s**2*C[1]+r**2*C[2]+2*s*r*I+
         sum(h[i]*(s**2*M(i,1)+r**2*M(i,2)+2*s*r*J(i)) for i in range(3))+
         B[1]*X**2+B[2]*Y**2-2*v[0]*X*Y)
    assert expand(G-rhs)==0
    print("The rank-one expansion is a polynomial identity.")


if __name__=="__main__":
    verify_expansion()
    compare()
    order_test()
