"""Check the rank-one transition against all subsets of a 3 by 3 cut.
Additional independent forest and electrical calculations use whole graphs.
"""
from collections import Counter
from itertools import product, combinations
from HighActivityCheck import merge, check, leading_electrical

states = [(0,1,2), (0,0,2), (0,1,0), (0,1,1), (0,0,0)]


def transition(old):
    # Retain the six exponents of x_i,y_j separately.
    counts = [Counter() for _ in states]
    edges = list(product(range(3), repeat=2))
    for mask in range(512):
        lab = old+(3,4,5)
        exponents = [0]*6
        for k,(i,j) in enumerate(edges):
            if (mask >> k) & 1:
                lab = merge(lab,(i,3+j))
                if lab is None:
                    break
                exponents[i] += 1
                exponents[3+j] += 1
        if lab is not None:
            part = tuple(lab[3:].index(i) for i in lab[3:])
            counts[states.index(part)][tuple(exponents)] += 1
    return counts


def symbolic():
    from sympy import symbols, Poly
    x, y, z, u, v, w = vars6 = symbols("x y z u v w")
    h = u+v+w
    entries = 0
    for st,abc in zip(states,[(x,y,z),(x+y,z,0),(x+z,y,0),(y+z,x,0),(x+y+z,0,0)]):
        i,j,k = abc
        s,p,q = i+j+k,i*j+j*k+i*k,i*j*k
        a = (1+i*h)*(1+j*h)*(1+k*h)
        b = s*s-2*p+(s*p-3*q)*h+s*q*h*h
        c = s**3-3*s*p+3*q+(s*s*p-5*s*q)*h+s*s*q*h*h
        for direct, entry in zip(transition(st),(a,u*v*b,u*w*b,v*w*b,u*v*w*c)):
            assert Poly(entry,*vars6).as_dict() == dict(direct)
            entries += len(direct)
    print("Rank-one bipartite transfer | 5 input states | 512 subsets per state |",
          entries, "nonzero coefficients | all 25 entries agree")


def example():
    # All four masses by cardinality, independently of the transfer formula.
    e, f = (0,1), (8,9)
    states = {tuple(range(10)): 1}
    for lo,mid,hi in [(0,2,5),(2,5,8),(5,8,10)]:
        for edge in product(range(lo,mid),range(mid,hi)):
            nxt = Counter(states)
            for lab, mass in states.items():
                joined = merge(lab,edge)
                if joined is not None:
                    nxt[joined] += mass
            states = nxt
    z,a,b,c = (Counter() for _ in range(4))
    for lab, mass in states.items():
        n = 10-len(set(lab))
        z[n] += mass
        with_e = merge(lab,e)
        if with_e is not None:
            a[n] += mass
            if merge(with_e,f) is not None:
                c[n] += mass
        if merge(lab,f) is not None:
            b[n] += mass
    coeff = [sum(a[j]*b[k-j]-z[j]*c[k-j] for j in range(10)) for k in range(19)]
    assert coeff == [0]*6+[72*m for m in (1,24,255,1540,5736,13326,18100,11250)]+[0]*5
    print("Ten-vertex example | nonzero coefficients in degrees 6 to 13 |", coeff[6:14])


def layers(widths, complete=False):
    start = 0
    previous = []
    edges = {}
    for k, width in enumerate(widths):
        current = list(range(start,start+width))
        for i in previous:
            for j in current:
                edges[i,j] = (1+i%3)*(2+j%4) if complete else 1
        if complete or k in (0,len(widths)-1):
            for i,j in combinations(current,2):
                edges[i,j] = i+j+1 if complete else 1
        previous = current
        start += width
    e, f = (0,1), (start-2,start-1)
    order = check(start,edges,e,f,"Widths "+"-".join(map(str,widths)))
    assert order == len(widths)-1
    assert leading_electrical(start,edges,f,e)[0] == order


if __name__ == "__main__":
    symbolic()
    example()
    for widths in ([2,3,2],[2,3,3,2],[2,3,2,3,2],[2,4,2]):
        layers(widths)
    layers([2,3,3,2],complete=True)
