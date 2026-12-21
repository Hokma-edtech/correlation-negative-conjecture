"""Exact Bernstein test for two marked four-vertex supports.
State 0 is discrete, 1,2,3 are pair states, 4 is connected.
"""
from collections import defaultdict, Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import lcm, gcd
from functools import cmp_to_key

if not __debug__:
    raise RuntimeError('Checks require assertions')

PAIRS=list(combinations(range(5),2))
TERMINALS=list(combinations(range(3),2))


def hull_normals(m, y, z, w):
    """Positive m. Use one direction per normal modulo reversal."""
    g=[(-u,-v) for u,v in zip(y,z)]+[(m[-2]+sum(y)+w,-w),(-w,m[-1]+sum(z)+w)]
    P=[(F(u,r),F(v,r)) for (u,v),r in zip(g,m)]
    N=set()
    def dot(p,n): return p[0]*n[0]+p[1]*n[1]
    for (x,v),(X,V) in combinations(P,2):
        dx,dy=X-x,V-v
        if not (dx or dy): continue
        n=(-dy,dx) if dx>0 or (dx==0 and dy<0) else (dy,-dx)
        f=[dot(p,n) for p in P]
        if dot((x,v),n) in [min(f),max(f)]:
            N.add((n[0]/n[1],F(1)) if n[1] else (F(1),F(0)))
    def cmp(a,b): return b[0]*a[1]-a[0]*b[1]
    def extreme(n):
        q=[dot(p,n) for p in P]
        return tuple(r*(v-min(q))/(max(q)-min(q)) for r,v in zip(m,q))
    X=list(map(extreme,sorted(N,key=cmp_to_key(cmp))))
    X.append(tuple(r-v for r,v in zip(m,X[0])))
    for a,b in zip(X,X[1:]):
        assert any(u==v==0 for u,v in zip(a,b))
        assert any(u==v==r for u,v,r in zip(a,b,m))
    return X


def table(m,y,z,w,x):
    # Integer DP. Multiply all masses by the same constant den^6.
    den=lcm(*(F(u).denominator for u in x))
    edges=[(3,4,w)]
    for i in range(3):
        edges+=[(3,i,y[i]),(4,i,z[i])]
    for i,(r,t) in enumerate(zip(m,x)):
        edges.extend([(5,i,t),(6,i,r-t)])
    D={(tuple(range(7)),0):1}
    for i,j,u in edges+[(5,6,1)]:
        if not u:continue
        weight=int(u*den)
        mark=int((i,j)==(5,6))
        assert u*den==weight
        E=D.copy()
        for (p,t),v in D.items():
            l,h=sorted((p[i],p[j]))
            if l==h:continue
            key=(tuple(l if a==h else a for a in p),t|mark)
            E[key]=E.get(key,0)+v*weight
        D=E
    T=[[[0]*5 for _ in range(7)] for _ in range(2)]
    for (p,t),v in D.items():
        d=7-len(set(p))
        a=[k+1 for k,(i,j) in enumerate(TERMINALS) if p[i]==p[j]]
        T[t][d-t][4 if len(a)==3 else sum(a)]+=v*den**(6-d)
    return den**6,T


def wedges(G):
    m=G[0]
    X=hull_normals(*G)
    print("Unoriented segments",len(X)-1)
    assert len(X)-1==5
    cache={}
    def wedge(x):
        if x not in cache:
            h,(U,V)=table(*G,x)
            vals=[[0]*len(PAIRS) for _ in range(12)]
            for i,j in product(range(7),range(6)):
                for p,(a,b) in enumerate(PAIRS):
                    vals[i+j][p]+=U[i][a]*V[j][b]-U[i][b]*V[j][a]
            cache[x]=[tuple(F(n,h*h) for n in t) for t in vals]
        return cache[x]
    def enter(a,b):
        v=wedge(a)
        if a==b: W=v
        else:
            u=wedge(b)
            t=wedge(tuple(F(l+r,2) for l,r in zip(a,b)))
            W=[tuple(4*q-l-r for q,l,r in zip(*row)) for row in zip(t,v,u)]
        full=[]
        den=lcm(*(t.denominator for row in W for t in row))
        g=gcd(*(int(t*den) for row in W for t in row))
        if not g:return
        for d,row in enumerate(W):
            rr=tuple(int(t*den) for t in row)
            if any(rr):
                full.append((d,tuple(t//g for t in rr)))
        yield tuple(full)
    empty=(0,)*len(m)
    S=set()
    for p,q in zip(X,X[1:]):
        vertices=[empty,tuple(m),p,q]
        for i in range(4):
            for j in range(i,4):
                S.update(enter(vertices[i],vertices[j]))
    print("Distinct positive rays of polynomial exterior products",len(S))
    assert len(S)==21
    return sorted(S)


def kernel():
    # Coefficients of the gluing matrix for the 3 direct edges.
    A={}
    for mask in range(7):
        t=4 if mask.bit_count()==2 else mask.bit_length()
        p=tuple((mask>>k)&1 for k in range(3))
        def valid(i,j,k):
            h=[u for u in [i,j,k] if u]
            return int(len(h)<=1 or (len(h)==2 and 4 not in h and h[0]!=h[1]))
        A[p]=[[valid(i,j,t) for j in range(5)] for i in range(5)]
    T=Counter()
    for p,X in A.items():
        for q,Y in A.items():
            r=tuple(a+b for a,b in zip(p,q))
            for i,(a,b) in enumerate(PAIRS):
                for j,(c,d) in enumerate(PAIRS):
                    T[r,i,j]+=X[a][d]*Y[b][c]-X[a][c]*Y[b][d]
    M=defaultdict(list)
    for (r,i,j),v in T.items():
        if v:M[r].append((i,j,v))
    return M


def test(S,H):
    M=kernel()
    triples=set()
    counts=Counter()
    maxuse=0
    for A,B in product(S,H):
        P={(a,b,t):sum(w*x[i]*y[j] for i,j,w in terms)
                for a,x in A for b,y in B for t,terms in M.items()}
        uses=Counter()
        neg=[]
        for (a,b,t),c in P.items():
            if c>=0: continue
            counts[t]+=1
            pos=[i for i,z in enumerate(t) if z]
            assert all(t[i]==1 for i in pos)
            if len(pos)==1:
                d,e=((1,0) if a>b else (0,1))
                x=(a+d,b+e,(0,0,0))
                y=(a-d,b-e,tuple(2*r for r in t))
            else:
                i,j=pos
                x=(a,b,tuple(2*int(k==i) for k in range(3)))
                y=(a,b,tuple(2*int(k==j) for k in range(3)))
            assert P[x]>0 and P[y]>0
            neg.append((x,y,-c))
            uses[x]+=1
            uses[y]+=1
        for x,y,c in neg:
            maxuse=max(maxuse,uses[x],uses[y])
            a,b,d=P[x]*uses[y],c*uses[x]*uses[y],P[y]*uses[x]
            g=gcd(a,b,d)
            triples.add((min(a,d)//g,b//g,max(a,d)//g))
    print('Negative terms',sum(counts.values()),sorted(counts.items()))
    assert all(4*a*d>=b*b for a,b,d in triples)
    print("Maximum multiplicity",maxuse,"primitive triples",len(triples))
    return triples


def module(T):
    rows=['import FourSegments','','/-! Generated by FourSegmentsCheck.py. -/',
          'namespace FourSegmentsData','open FourSegments ForestMixture',
          'set_option maxRecDepth 4096','set_option maxHeartbeats 1500000','']
    size=36
    chunks=[]
    for i in range(0,len(T),size):
        name=f'block{i//size:02}'
        chunks.append(name)
        rows.append(f'def {name} : List Triple := [')
        rows.append(',\n'.join(f'  ⟨{a}, {b}, {d}⟩' for a,b,d in T[i:i+size])+']')
        rows.extend([f'theorem {name}_ok : {name}.all test = true := by decide +kernel',''])
    rows.append('def blocks : List (List Triple) := [')
    for i in range(0,len(chunks),6):
        rows.append('  '+', '.join(chunks[i:i+6])+(',' if i+6<len(chunks) else ']'))
    rows.extend(['','theorem checked : blocks.all (fun l => l.all test) = true := by',
                 '  simp only [blocks, List.all_cons, List.all_nil, Bool.and_true,'])
    for i in range(0,len(chunks),5):
        rows.append('    '+', '.join(n+'_ok' for n in chunks[i:i+5])+(',' if i+5<len(chunks) else ']'))
    rows.append("""
theorem count : (blocks.map List.length).sum = 1073 := by decide +kernel

theorem nonnegative {l : List Triple} (hl : l ∈ blocks)
    {t : Triple} (ht : t ∈ l) (x y : Nat) : 0 ≤ form t.a (-t.b) t.c x y :=
  integer_form t (List.all_eq_true.mp (List.all_eq_true.mp checked l hl) t ht) x y

end FourSegmentsData
""")
    return '\n'.join(rows)


if __name__=='__main__':
    from pathlib import Path
    import sys
    S=wedges(([1,1,1,8,8],[1,7,11],[11,7,1],1))
    H=wedges(([1,1,1,8,8],[7,1,11],[7,11,1],1))
    T=test(S,S)|test(S,H)
    assert len(T)==1073
    output=module(sorted(T))
    if sys.argv[1:]==['--generate']:
        Path('FourSegmentsData.lean').write_text(output)
    else:
        assert sys.argv[1:]==[]
        assert output==Path(__file__).with_name('FourSegmentsData.lean').read_text()
    print(len(T),'distinct primitive triples agree with Lean.')
