"""Audit the two-profile gluing identities by independent finite-graph enumeration.

Run with Python 3.10+ and its standard library. The tests are examples, not a
proof over all real parameters. No floating-point arithmetic is used.
"""
import itertools
from fractions import Fraction as Q
from random import Random
from collections import defaultdict

def check(cond):
    if not cond:
        raise ArithmeticError("Profile test failed")

def enum(n, edges, h=0, mask=None, weight=1, dx=0, dy=0):
    if mask is None:
        mask = tuple(range(n))
    if h == len(edges):
        yield mask,weight,dx,dy
        return
    yield from enum(n,edges,h+1,mask,weight,dx,dy)
    i,j,w,x,y = edges[h]
    if w and mask[i] != mask[j]:
        p = tuple(mask[i] if label==mask[j] else label for label in mask)
        yield from enum(n,edges,h+1,p,weight*w,dx+x,dy+y)

def table(n,edges):
    a = defaultdict(int)
    for p,w,_,_ in enum(n,edges):
        a[tuple(p[:4].index(label) for label in p[:4])] += w
    D = a[0,1,2,3]
    return {p:Q(w,D) for p,w in a.items()},D

def merged(n,edges):
    D,W = ([0]*4 for i in range(2))
    for p,w,x,y in enum(n,edges):
        for i,c in enumerate((1,x,y,x*y)):
            W[i] += w*c
            if p[0]!=p[1]:
                D[i]+=w*c
    return D,W

pairs = list(itertools.combinations(range(4),2))
def row(p,i,j):
    return tuple(p[i] if x==p[j] else x for x in p)

def delta(a):
    n = sum(a.values())
    A = sum(w for p,w in a.items() if p[0]!=p[1])
    B = sum(w for p,w in a.items() if p[2]!=p[3])
    u = sum(w for p,w in a.items() if p[0]!=p[1] and row(p,0,1)[2]!=row(p,0,1)[3])
    return A*B-u*n

def coords(a):
    def val(*groups):
        p=list(range(4))
        for group in groups:
            for j in group:
                p[j]=min(group)
        return a.get(tuple(p),0)
    X={(i,j):val((i,j)) for i,j in pairs}
    T=[]
    E=[]
    for missing in range(4):
        i,j,k = [x for x in range(4) if x!=missing]
        b,c,d=X[i,j],X[i,k],X[j,k]
        T.append(val((i,j,k))-b*c-b*d-c*d)
    for j in (1,2,3):
        k,l=[x for x in (1,2,3) if x!=j]
        E.append(val((0,j),(k,l))-X[0,j]*X[k,l])
    K=val(range(4))
    K-=sum(X[b]*X[c]*X[d] for b,c,d in itertools.combinations(pairs,3) if len(set(b+c+d))==4)
    K-=sum((T[i]+T[j]+sum(E)-E[min(z,5-z)])*X[i,j] for z,(i,j) in enumerate(pairs))
    check(E[1]==E[2])
    return [X[s] for s in pairs[1:5]],[t+E[1] for t in T],E[1]-E[0],K+E[0]-E[1]-E[2]

def ray(v):
    return v[1]*v[2]-v[0]*v[3]

def audit(data):
    logs=[]
    merged_parts=[]
    edges=[]
    start=4
    for r,h,A,B,graph in data:
        n=len(A)
        arms=[A,B]
        inside=[(i+4,j+4,w,0,0) for i,j,w in graph]
        split=inside+[(i,v+4,arms[i//2][v]*m,0,0) for v in range(n) for i,m in enumerate((r,1-r,h,1-h))]
        reduced = [(i+2,j+2,w,0,0) for i,j,w in graph]+[
            (i,v+2,arms[i][v],1-i,i) for v in range(n) for i in range(2)]
        tab,d=table(n+4,split)
        D,W=merged(n+2,reduced)
        check(d==D[0])
        x,g,L,k=coords(tab)
        m=Q(W[0],d)-1
        mx=(W[1]-(1+m)*D[1])/d
        my=(W[2]-(1+m)*D[2])/d
        mxy=(W[3]-(1+m)*D[3]-mx*D[2]-my*D[1])/d
        Z=Q(ray(D),d*d)
        R,C=r*(1-r),h*(1-h)
        check(x==[m*r*h,m*r*(1-h),m*(1-r)*h,m*(1-r)*(1-h)])
        check(g==[C*(1-r)*(m-my),C*r*(m-my),R*(1-h)*(m-mx),R*h*(m-mx)])
        check(L==R*C*(Z+m-mx-my))
        check(k==R*C*(mxy-Z))
        check(delta(tab)==R*C*ray(W)/d**2)
        check(Z>=0 and 0<=mx<=m and 0<=my<=m)
        merged_parts.append((m,D,W,R,C))
        logs.append((x,g,L,k))
        edges += [(i if i<4 else i+start-4,j if j<4 else j+start-4,w,0,0) for i,j,w,_,_ in split]
        start+=n
    tab,d=table(start,edges)
    x,g,L,k=coords(tab)
    check(x==[sum(l[0][i] for l in logs) for i in range(4)])
    check(g==[sum(l[1][i] for l in logs) for i in range(4)])
    check(L==sum(l[2] for l in logs) and k==sum(l[3] for l in logs))
    m=sum(x)
    if m:
        p,q=(x[0]+x[1])/m,(x[0]+x[2])/m
        V1=m*p*(1-p)-g[2]-g[3]
        V2=m*q*(1-q)-g[0]-g[1]
        c=x[0]-m*p*q
        b=sum(v*(1-i-p)**2*(1-j-q)**2 for (i,j),v in zip(itertools.product(range(2),repeat=2),x))
        b+=L-g[0]*p**2-g[1]*(1-p)**2-g[2]*q**2-g[3]*(1-q)**2
        check(delta(tab)==V1*V2+(1+m)*(m*b+(2+m)*c*c-k))
    rhs=sum(R*C*ray([w+(m-s)*d0 for w,d0 in zip(W,D)])/D[0]**2 for s,D,W,R,C in merged_parts)
    check(delta(tab)>=rhs>=0)

if __name__=='__main__':
    rng=Random(20261220)
    def piece(n):
        return (Q(rng.randrange(6),5),Q(rng.randrange(8),7),
                [rng.randrange(5) for _ in range(n)],[rng.randrange(5) for _ in range(n)],
                [(i,j,rng.randrange(5)) for i,j in itertools.combinations(range(n),2)])
    for _ in range(8):
        audit([piece(3)])
        audit([piece(2),piece(2)])
        audit([piece(1),piece(1),piece(2)])
    print("All 24 exact enumeration tests passed.")
