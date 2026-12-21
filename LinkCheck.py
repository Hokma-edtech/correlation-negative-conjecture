"""Exact checks of the harmonic link reduction by forest enumeration."""
from fractions import Fraction as F
from itertools import combinations
from NineCheck import forest_dp


def bracket(a,b):
    return b[0]*a[1]-a[0]*b[1]


def check(X,Y,Z,r,s,t,w,extra):
    n=len(X)
    R,T,V=1+r,1+s,1+t
    cx=s*sum(Y)+(s-t)*w
    dx=t*sum(Z)+(t-s)*w
    p,q=max(F(0),F(cx,r-s)),max(F(0),-F(cx,T))
    P=max(F(0),F(dx,r-t))+V*extra
    Q=max(F(0),-F(dx,V))+(r-t)*extra
    assert r*p-q==s*(p+q+sum(Y)+w)-t*w
    assert r*P-Q==t*(P+Q+sum(Z)+w)-s*w
    assert p*q==0
    pi=F(T,R)
    a,b,c,d=range(n,n+4)
    J=[(i,j,1+(i+2*j)%5) for i,j in combinations(range(n),2)]
    J[0]=(0,1,1)
    marks={(0,1):1}
    edges=J+[(a,d,P),(b,d,Q),(c,d,w)]
    for i,(x,y,z) in enumerate(zip(X,Y,Z)):
        edges.extend([(a,i,x),(b,i,r*x+s*y+t*z),(c,i,y),(d,i,z)])
    zero=lambda: [F(0),F(0)]
    A=zero()
    arows=[zero() for _ in range(7)]
    for (state,bit),mass in forest_dp(n,J,marks).items():
        trees=[{i for i in range(n) if state[i]==j} for j in sorted(set(state))]
        def group(L):return [sum(L[i] for i in tree) for tree in trees]
        x,y,z=map(group,[X,Y,Z])
        L=[R*u+T*v+t*g for u,v,g in zip(x,y,z)]
        W=[1+u+v for u,v in zip(L,z)]
        U=mass
        for g in W: U*=g
        beta=1+P+Q+w+sum(F(u*v,g) for u,v,g in zip(L,z,W))
        v=sum(F(i,j) for i,j in zip(z,W))
        J0=w+sum(F(i*j,k) for i,j,k in zip(y,z,W))
        def deriv(H):
            return U*(beta*sum(F(i,j) for i,j in zip(H,W))+
                      sum(F(g*i*(1+i),j*j) for g,i,j in zip(H,z,W)))
        I=sum(F(i,j) for i,j in zip(y,W))
        a0=I+(w+sum(F(i*j*(1+j),k*k) for i,j,k in zip(y,z,W)))/beta
        b0=((1-v)*J0+sum(F(i*j*j,k*k) for i,j,k in zip(y,z,W)))/beta
        h=(T-s*a0+t*b0)/R
        assert 0<=h<=1
        assert b0<=J0/beta<=min(1,a0)
        if s>=t: assert T*J0-V*beta<=t*v-V<=0
        lo=T-F(n*s,T)+s*V*v/T-(s-t+t*v)*J0/beta
        assert R*h>=lo>=0
        vals=[deriv(x),deriv(y),deriv(z),U,U*v,
              U*(v*v-sum(F(i*i,j*j) for i,j in zip(z,W))),U*beta*h]
        for H,k in zip(arows,vals): H[bit]+=k
        A[bit]+=beta*U
    AX,AY,AZ,U,DU,EU,AH=arows
    G=r*r*P+Q+s*s*w+t*t
    rhs=[r*R*x+s*T*y+t*V*z+G*l+t*t*(e-2*g)
         for x,y,z,l,g,e in zip(AX,AY,AZ,U,DU,EU)]
    deltas=[]
    for inc in (0,1,2):
        H=edges+[(a,c,p+pi*inc),(b,c,q+(1-pi)*inc)]
        N,M,D,A0,AJ,AL=[zero() for _ in range(6)]
        for (state,bit),mass in forest_dp(n+4,H,marks).items():
            i,j,k=state[a],state[b],state[c]
            N[bit]+=mass
            if i!=j:M[bit]+=mass
            D[bit]+=mass*(pi*(i!=k)+(1-pi)*(j!=k))
            if i!=j and i!=k and j!=k:A0[bit]+=mass
            if i==k and i!=j:AJ[bit]+=mass
            if j==k and i!=j:AL[bit]+=mass
        assert A0==A
        assert [pi*z-j for z,j in zip(M,AJ)]==AH
        deltas.append(bracket(N,M))
        if inc:continue
        theta=pi*(1-pi)
        c0=deltas[0]
        c1=bracket(N,A)+bracket(D,M)
        c2=bracket(D,A)-theta*bracket(M,A)
        assert c2*R*R==bracket(A,rhs)
        E=N[0]/M[0]+theta*M[0]/A[0]-D[0]/A[0]
        assert E>=0 and bracket(M,A)>=0
        assert c1==A[0]/M[0]*c0+M[0]/A[0]*c2+E*bracket(M,A)
    assert all(v==c0+i*c1+i*i*c2 for i,v in enumerate(deltas))
    assert min(c0,c1,c2)>=0
    print('Contacts',n,'s',s,'t',t,'w',w,'missing',('ac' if p==0 else 'bc'),
          'h',AH[0]/A[0],'C2',c2)


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    for s,t,w in [(1,2,1),(1,2,50),(1,1,3),(0,1,2)]:
        check([1,2,3,0],[3,2,0,1],[0,1,3,1],4,s,t,w,1)
    for s,t,w in [(3,1,5),(2,1,30),(1,0,100)]:
        check([4,1,1],[1,2,0],[0,1,2],5,s,t,w,0)
    check([0,0,0],[500,500,500],[0,0,0],2,1,F(1,100),1000000,0)
