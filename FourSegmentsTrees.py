"""Compare the exterior product calculation to independent tree and component counts."""
from FourSegmentsCheck import table,kernel,F,PAIRS,TERMINALS
from functools import lru_cache


def det(M):
    q=1
    for k in range(len(M)-1):
        p=M[k][k]
        if not p:return 0  # the matrices are positive semidefinite
        for i in range(k+1,len(M)):
            for j in range(k+1,len(M)):
                n=M[i][j]*p-M[i][k]*M[k][j]
                assert n%q==0
                M[i][j]=n//q
        q=p
    return M[-1][-1] if M else 1


def forests(E):
    W=[[0]*11 for _ in range(11)]
    for u,v,t in E:
        assert int(t)==t
        W[u][v]+=int(t)
        W[v][u]+=int(t)

    def tree(mask):
        S=[i for i in range(11) if mask>>i&1]
        return det([[sum(W[i][l] for l in S) if i==j else -W[i][j]
                     for j in S[:-1]] for i in S[:-1]])

    T=[tree(q) for q in range(2048)]
    @lru_cache(None)
    def count(mask):
        if mask==0:return 1
        bit=mask&-mask
        rest=mask^bit
        s=rest
        total=T[bit]*count(rest)
        while s:
            total+=T[bit|s]*count(rest^s)
            s=(s-1)&rest
        return total
    return count(2047)


def run(cross):
    D=[2,3,5]
    edges=[(i,j,r) for (i,j),r in zip(TERMINALS,D)]
    def cap(c,Y,Z,scale,s,t):
        m=[1,1,1,8,8]
        x=[F(r,2)+F(s*g+t*h,scale) for r,g,h in zip(m,[-a for a in Y]+[28,-1],[-a for a in Z]+[-1,28])]
        assert all(0<v<r for v,r in zip(x,m))
        edges.append((c,c+1,scale))
        for i in range(3):
            edges.extend([(c,i,scale*Y[i]),(c+1,i,scale*Z[i])])
        for i,r,v in zip([0,1,2,c,c+1],m,x):
            edges.extend([(c+2,i,v*scale),(c+3,i,(r-v)*scale)])
        h,(U,V)=table(m,Y,Z,1,x)
        def evalrow(B):
            return [sum(row[i]*scale**d for d,row in enumerate(B))//h for i in range(5)]
        A,B=evalrow(U),evalrow(V)
        return [A[i]*B[j]-A[j]*B[i] for i,j in PAIRS]
    X=cap(3,[1,7,11],[11,7,1],100,1,2)
    Y=cap(7,[7,1,11] if cross else [1,7,11],[7,11,1] if cross else [11,7,1],120,2,-1)
    pred=sum(sum(X[i]*Y[j]*v for i,j,v in terms)*2**a*3**b*5**c for (a,b,c),terms in kernel().items())
    e,f=(5,6,1),(9,10,1)
    n,p,q,r=[forests(edges+step) for step in [[],[e],[f],[e,f]]]
    assert pred==p*q-n*r>0
    print("Kirchhoff comparison on 11 vertices", "crossed" if cross else "aligned",pred)


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    run(False)
    run(True)
