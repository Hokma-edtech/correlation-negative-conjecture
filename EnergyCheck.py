"""Exercise the split identities with exact arithmetic and component counts."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, permutations
from math import prod


@lru_cache(None)
def total(n, edges):
    table = {tuple(range(n)): 1}
    for i, j, value in edges:
        if not value:
            continue
        new = table.copy()
        for state, weight in table.items():
            lo, hi = sorted((state[i], state[j]))
            if lo != hi:
                key = tuple(lo if k == hi else k for k in state)
                new[key] = new.get(key, 0) + weight*value
        table = new
    return sum(table.values())


def reduce(n, edges, merges=()):
    labels = list(range(n))
    for i,j in merges:
        a,b = labels[i],labels[j]
        if a==b:
            return 0
        labels = [a if k==b else k for k in labels]
    remap = {a:i for i,a in enumerate(sorted(set(labels)))}
    labels = [remap[k] for k in labels]
    new = {}
    for i,j,w in edges:
        a,b = sorted((labels[i],labels[j]))
        if a!=b:
            new[a,b] = new.get((a,b),0) + w
    return total(len(remap),tuple(sorted((a,b,w) for (a,b),w in new.items() if w)))


def diff(graph,e,f):
    return (reduce(*graph,(e,))*reduce(*graph,(f,)) -
            reduce(*graph)*reduce(*graph,(e,f)))


def attach(graph,rows):
    n,edges=graph
    return n+len(rows),edges+[(i,n+j,x) for j,row in enumerate(rows)
                               for i,x in enumerate(row) if x]


def test_one(n,m,z):
    J=[(i,j,1+(2*i+5*j)%7) for i,j in combinations(range(n),2)]
    H=attach((n,J),[m])
    G=attach((n,J),[[w*a for w,a in zip(m,z)],[w*(1-a) for w,a in zip(m,z)]])
    f=(0,1)
    polar=diff(G,(n,n+1),f)-sum(w*a*(1-a)*diff(H,(i,n),f)
                                  for i,(w,a) in enumerate(zip(m,z)))
    weights={(i,j):w for i,j,w in J}
    paths=0
    for k in range(2,n+1):
        for path in permutations(range(n),k):
            P=[tuple(sorted(e)) for e in zip(path,path[1:])]
            if f not in P or path[0]>path[-1]:
                continue
            i,j=path[0],path[-1]
            paths+=m[i]*m[j]*(z[i]-z[j])**2*prod(weights[p] for p in P if p!=f)*reduce(
                *H,[(n,x) for x in path])**2
    assert polar>=paths
    print('One split, vertices',n+2,'projected difference',polar,'path bound',paths)


def data(rows,v):
    m=tuple(map(sum,zip(*rows)))
    x=tuple(sum(w*t for w,t in zip(col,v)) for col in zip(*rows))
    split=(x,tuple(w-a for w,a in zip(m,x)))
    tau=tuple(sum(w*t*t for w,t in zip(col,v))-F(a*a,b)
              for col,a,b in zip(zip(*rows),x,m))
    correction=tuple(a-F(a*a,b) for a,b in zip(x,m))
    cuts=[(m,)]+[(row,tuple(w-a for w,a in zip(m,row))) for row in rows]
    return m,split,tau,correction,cuts


def energy(vals,v):
    return sum(F((v[i]-v[j])**2,2)*(vals[i+1]+vals[j+1]-vals[4-i-j]-vals[0])
               for i,j in combinations(range(3),2))


def test_two(n,v,w):
    rows1=[[1+(i+3*j)%7 for i in range(n)] for j in range(3)]
    rows2=[[1+(2*i+j)%4 for i in range(n)] for j in range(3)]
    left,length,tau,corr,cuts=data(rows1,v)
    right,width,sig,cost,parts=data(rows2,w)
    base=(n,[(i,j,1+(i+2*j)%4) for i,j in combinations(range(n),2)])
    table=[[reduce(*attach(base,a+b)) for b in parts] for a in cuts]
    E=[energy(col,v) for col in zip(*table)]
    expected=E[0]*energy(table[0],w)-table[0][0]*energy(E,w)
    G=attach(base,length+width)
    A=attach(base,(left,)+width)
    B=attach(base,length+(right,))
    M=attach(base,(left,right))
    p,q,r,s=range(n,n+4)
    D=diff(G,(p,q),(r,s))
    C=[[diff(M,(p,i),(q,j)) for j in range(n)] for i in range(n)]
    X=[diff(A,(p,i),(q,r))-sum(c*d for c,d in zip(cost,row)) for i,row in enumerate(C)]
    Y=[diff(B,(p,q),(r,j))-sum(c*d for c,d in zip(corr,col)) for j,col in enumerate(zip(*C))]
    polar=D-sum(c*x for c,x in zip(corr,X))-sum(c*x for c,x in zip(cost,Y))-sum(
        c*d*x for c,row in zip(corr,C) for d,x in zip(cost,row))
    assert min(polar,*X,*Y,*(x for row in C for x in row))>=0
    actual=polar+sum(c*x for c,x in zip(tau,X))+sum(c*x for c,x in zip(sig,Y))+sum(
        c*d*x for c,row in zip(tau,C) for d,x in zip(sig,row))
    assert actual==expected
    print('Two splits, vertices',n+4,'projected difference',polar,'energy determinant',actual)


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    for n in [4,6,7]:
        test_one(n,list(range(2,n+2)),[i%5-2 for i in range(n)])
    for n in [3,4,5]:
        test_two(n,[-2,2,4],[3,-1,2])
