"""Coefficient checks for lifting the three fixed edges on nine vertices."""
from collections import Counter
from itertools import combinations, permutations, product


def edge(i,j):
    return (min(i,j),max(i,j))


def plus(*terms):
    t=Counter()
    for p in terms:
        t.update(p)
    return {k:v for k,v in t.items() if v}


def multiply(p,*edges,scale=1):
    return {tuple(sorted(k+edges)):scale*v for k,v in p.items()}


def cycles(active):
    """Orient 01, then arrange 23,45 and all remaining singleton blocks."""
    for order in permutations([2,4,*active]):
        for a,b in product([1,-1],repeat=2):
            sign=a*b*(1 if order.index(2)<order.index(4) else -1)
            def block(x):
                if x>=6:
                    return (x,)
                return (x,x+1)[::(a if x==2 else b)]
            pieces=[(0,1)]+[block(x) for x in order]
            E=[edge(x[-1],y[0]) for x,y in zip(pieces,pieces[1:]+pieces[:1])]
            yield sign,E


def sums(active,connected=()):
    p=Counter()
    for sign,E in cycles(active):
        internal={e for e in E if e[0]>=6}
        if internal==set(connected):
            p[tuple(sorted(set(E)-internal))]+=sign
    return plus(p)


def replace(p,k):
    result=[Counter() for _ in range(max(map(len,p))+1)]
    for e,v in p.items():
        for d,H in enumerate(result):
            for S in combinations(e,d):
                m=[a for a in e if a not in S]+[edge(x,k) for a in S for x in a]
                H[tuple(sorted(m))]+=v
    return [plus(t) for t in result]

def check(i,j,k):
    a,b,c=edge(j,k),edge(i,k),edge(i,j)
    F=sums([])
    X,Y,Z=(sums([r]) for r in (i,j,k))
    U,H,I=(sums(list(p),[p]) for p in (c,a,b))
    V,L,M=(sums(list(p)) for p in (c,a,b))
    W,K,N=(sums([i,j,k],[p]) for p in (c,a,b))
    R=sums([i,j,k])
    assert sums([i,j,k],[a,b])==U
    t=multiply
    expected=[
        (F,Z,{}),
        (X,plus(M,t(I,b)),t(Z,b,b)),
        (Y,plus(L,t(H,a)),t(Z,a,a)),
        (U,plus(W,t(H,b),t(I,a)),t(Z,a,b,scale=2)),
        (V,plus(R,t(N,b),t(K,a)),plus(t(L,b,b),t(M,a,a),t(W,a,b,scale=-1)))]
    for P in expected:
        actual=replace(P[0],k)
        for d in range(3):
            assert P[d]==actual[d],(d,len(P[d]),len(actual[d]))
        assert not any(actual[3:])
    return [list(map(len,p)) for p in expected]


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError("Run without -O to enable all checks")
    for p in permutations((6,7,8)):
        sizes=check(*p)
    print('Cycle substitutions agree for all six orders.')
    print('Term counts by degree',sizes)
