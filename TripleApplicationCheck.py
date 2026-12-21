"""Independent forest counts for the triple replacement and the two sign cases."""
from fractions import Fraction as F
from itertools import combinations
from NineCheck import forest_dp


def arm(u, X, Y, s, r, q, excess):
    a, b, c = u, u+1, u+2
    p = ((1+s)*q+s*(sum(Y)+excess))/(r-s)
    edges = [(a,b,1), (a,c,p), (b,c,q)]
    for i,(x,y) in enumerate(zip(X,Y)):
        edges.extend(((a,i,x), (b,i,r*x+s*y), (c,i,y)))
    return edges, p


def pair(n, edges, e, f):
    result = [F(0)]*4
    for (_,mask), mass in forest_dp(n,edges,{e:1,f:2}).items():
        result[mask] += mass
    return result


def check(X, Y, s, r, q, excess, direct):
    # Compute the input from all edges, without a terminal reduction.
    left,p = arm(7, X,Y,s,r,q,excess)
    other,_ = arm(4, [2,0,1,0], [0,1,0,2], F(1), F(3), F(1), F(0))
    exterior = other + [(i,j,w) for (i,j),w in zip(combinations(range(4),2),direct)]
    N,M,n,m = pair(10, exterior+left, (7,8), (4,5))
    delta = M*n-N*m
    T,y,z = 1+s,sum(Y),p+q
    k = T*T*z+T*s*y-s*s
    b = max(k,0)
    G = r*r*p+q+s*s*(1-excess)**2
    J = G-2*s*s*y+min(k,0)*(1+y+z)
    assert J>0
    rows = [(1+r)*x+s*t for x,t in zip(X,Y)]
    # Sum independently for each forest partition of the exterior.
    sums = [[F(0)]*7 for _ in range(2)]
    for (state,bit),mass in forest_dp(7,exterior,{(4,5):1}).items():
        classes = [{i for i in range(4) if state[i]==j} for j in set(state[:4])]
        def group(v):
            return [sum(v[i] for i in C) for C in classes]
        X0,Y0,Z = map(group,[X,Y,rows])
        V = [1+i+j for i,j in zip(Z,Y0)]
        U = F(1)
        for a in V:
            U *= a
        def deriv(v):
            return sum(i/j for i,j in zip(v,V))
        D = U*deriv(Y0)
        def centres(u,w,v):
            H = [a+(1-u)*c for a,c in zip(Z,Y0)]
            L = [u*c for c in Y0]
            val = U*(1+w+sum(a*c/d for a,c,d in zip(H,L,V)))
            return val, val*deriv(v)+U*sum(
                i*c*(1+c)/d**2 for i,c,d in zip(v,L,V))
        M0,DX = centres(1,z,X0)
        A,_ = centres(T,0,Y0)
        B,Q = centres(T,b,Y0)
        for j,val in enumerate([M0,U,D,DX,A,B,Q]):
            sums[bit][j] += mass*val
    assert (M,m)==tuple(row[0] for row in sums)
    def bracket(i,j):
        return sums[0][j]*sums[1][i]-sums[0][i]*sums[1][j]
    ell,g,dx,fq = (bracket(0,j) for j in (1,2,3,6))
    assert min(ell,dx,bracket(1,2),bracket(4,1),bracket(5,6))>=0
    assert 0<=s*g<=T*(1+y+z)*ell
    assert T*(1+r)**2*delta == (T*r*(1+r)*dx+T*G*ell
        +2*T*s*s*excess*g+s*fq+s*(k-b)*g)
    assert (1+r)**2*delta>=r*(1+r)*dx+J*ell>0
    print(f"excess={excess}, kappa={k}, Rayleigh difference={delta}")
    return k


if __name__ == "__main__":
    D = [F(i,i+1) for i in range(1,7)]
    assert check([1,0,2,0],[0,2,0,1], F(1),F(3),F(2),F(0),D)>0
    assert check([1,0,0,2],[0,F(1,80),F(1,80),0],
                 F(1),F(2),F(0),F(0),D)<0
    assert check([1,0,2,0],[0,F(1,16),0,0],
                 F(1),F(2),F(0),F(1,16),[0]*6)<0
    assert check([1,0,2,0],[0,F(1,6),0,0],
                 F(1),F(2),F(0),F(0),D)==0
