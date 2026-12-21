"""Exact coefficient proof for the fourteen-dimensional form in Eight.tex.

Requires Python 3.10+ and a C++17 compiler. Each concurrent prime uses
about 130 MB. Set NINE_JOBS to adjust the default of four workers.
"""

import math
import os
import subprocess
import tempfile
from array import array
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from math import comb

if not __debug__:
    raise RuntimeError("Run without -O to enable all certificate checks")

# Expand the unitriangular change of basis over integer Laurent polynomials.
from collections import Counter
from fractions import Fraction
N=14
zero=(0,)*6
class Poly(dict):
 def __init__(self,q=0):
  if isinstance(q,int):q={zero:q} if q else {}
  super().__init__((k,v)for k,v in q.items() if v)
 def __add__(a,b):
  if isinstance(b,Row):return b+a
  c=Counter(a);c.update(Poly(b));return Poly(c)
 __radd__=__add__
 def __neg__(a):return Poly({k:-v for k,v in a.items()})
 def __sub__(a,b):return a+-b
 def __rsub__(a,b):return -a+b
 def __mul__(a,b):
  if isinstance(b,Row):return b*a
  c=Counter()
  h=Poly(b)
  for k,v in a.items():
   for u,w in h.items():c[tuple(i+j for i,j in zip(k,u))]+=v*w
  return Poly(c)
 __rmul__=__mul__
class Row(list):
 def __add__(a,b):return Row(x+y for x,y in zip(a,b))
 def __neg__(a):return Row(-x for x in a)
 def __sub__(a,b):return a+-b
 def __mul__(a,b):return Row(x*b for x in a)
 __rmul__=__mul__
def var(i,sign=1):return Poly({tuple(sign*int(k==i)for k in range(6)):1})
m=[var(i)for i in range(3)];p=[var(i,-1)for i in range(3)];w=[var(i+3)for i in range(3)]
M=[[Poly() for _ in range(N)]for _ in range(N)]
def sq(t,v):
 for i,x in enumerate(v):
  if not x:continue
  for j,y in enumerate(v):
   if y:M[i][j]+=x*y*t
def ab(t,v,u):
 for i,x in enumerate(v):
  if not x:continue
  for j,y in enumerate(u):
   if y:
    h=x*y*t
    M[i][j]+=h;M[j][i]+=h
def psi(t,f,x,y,u,v):
 sq(t,u);ab(2*t,f,v);ab(-2*t,x,y)
B=[Row(Poly(int(i==j))for j in range(N))for i in range(N)]
for i in range(3):
 j,h=(i+1)%3,(i+2)%3
 for r,c in [(1+i,0),(7+j,1+h),(7+h,1+j),(10+i,4+i),(13,7+i)]:B[r]=B[r]-m[i]*B[c]
F=B[0];X=B[1:4];U=B[4:7];V=B[7:10];W=B[10:13];R=B[13]
d=[m[i]+1+w[(i+1)%3]+w[(i+2)%3]for i in range(3)]
D=[d[(i+1)%3]*d[(i+2)%3]-w[i]*(w[i]+1)for i in range(3)]
D0=d[0]*d[1]*d[2]-2*w[0]*w[1]*w[2]-sum(w[i]*(w[i]+1)*d[i]for i in range(3))
H=D0*F+R
for k in range(3):
 i,j=(k+1)%3,(k+2)%3
 H=H+D[k]*X[k]+(w[k]*d[k]+w[i]*w[j])*U[k]+d[k]*V[k]+w[k]*W[k]
sq(12,H)
for k in range(3):
 i,j=(k+1)%3,(k+2)%3
 f=d[k]*F+X[k];x=d[k]*X[i]+V[j]+w[j]*U[j];y=d[k]*X[j]+V[i]+w[i]*U[i]
 u=d[k]*U[k]+W[k]+w[j]*U[i]+w[i]*U[j];v=d[k]*V[k]+R+w[j]*W[j]+w[i]*W[i]
 psi(6*w[k],f,x,y,u,v)
 ab(12*w[k],X[k],w[i]*w[j]*U[k]-w[i]*w[i]*X[i]-w[j]*w[j]*X[j])
 ab(12*w[k],F,w[j]*w[j]*V[i]+w[i]*w[i]*V[j]-w[i]*w[j]*W[k])
 psi(6*w[i]*w[j],F,X[i],X[j],U[k],V[k])
 ef=2*X[k];ex=2*V[j]+w[j]*U[j];ey=2*V[i]+w[i]*U[i]
 eu=2*W[k]+w[j]*U[i]+w[i]*U[j];ev=2*R+w[j]*W[j]+w[i]*W[i]
 psi(3*w[k]*p[k],ef,ex,ey,eu,ev)
 sq(6*p[k],D[k]*ef+d[j]*ex+d[i]*ey+w[k]*eu+ev)
 sq(3*p[i]*p[j],4*(d[k]*V[k]+R)+2*(w[i]*W[i]+w[j]*W[j])+w[i]*w[j]*U[k]+w[k]*(d[k]*U[k]+W[k]))
 for l in [i,j]:
  h=i+j-l
  sq(3*w[k]*p[l],d[k]*U[k]+W[k]+w[l]*U[h])
  sq(3*w[k]*p[l]*p[k],2*W[k]+w[l]*U[h])
  sq(3*w[i]*w[j]*p[l],U[k])
sq(6*p[0]*p[1]*p[2],8*R+2*(w[0]*W[0]+w[1]*W[1]+w[2]*W[2]))
rows=[sum(abs(c)for p in r for c in p.values())for r in M]
print('Row norms',rows)

assert math.prod(rows)<2**190
for k in range(3):
 i,j=(k+1)%3,(k+2)%3
 A={0,1+i,1+j,4+k,7+k};B={7+k,10+i,10+j,13}
 for r in range(N):
  for s in range(N):
   for u in M[r][s]:
    assert -int(r not in A and s not in A)<=u[k]<=int(r in A and s in A)
    assert 0<=u[k+3]<=2-int(r in B)-int(s in B)
A=[[Fraction(sum(P.values()))for P in row]for row in M]
d=1
for k in range(N):
 assert A[k][k]>0
 d*=A[k][k]
 for i in range(k+1,N):
  for j in range(k+1,N):A[i][j]-=A[i][k]*A[k][j]/A[k][k]
print('All pivots positive. Determinant at unit weights',d)

PRIMES = tuple(10**9 + r for r in (7, 9, 21, 33, 87, 93, 97))
SIZE = comb(315 + 2, 3)
SOURCE = Path(__file__).resolve().with_name("NineGrid.cpp")


def grid(tmp, prime):
    dest = tmp / f"grid{prime}"
    subprocess.run([os.environ.get("CXX", "c++"), "-std=c++17", "-O2",
                    f"-DPRIME={prime}", str(SOURCE), "-o", str(dest)], check=True)
    subprocess.run([str(dest)], cwd=tmp, check=True)


def coefficients(tmp):
    modulus = math.prod(PRIMES)
    assert modulus > 2**191
    residues, factors = [], []
    for prime in PRIMES:
        assert all(prime % k for k in range(2, math.isqrt(prime) + 1))
        vals = array("i")
        assert vals.itemsize == 4
        with open(tmp / f"det{prime}.dat", "rb") as f:
            vals.fromfile(f, SIZE)
            assert not f.read()
        residues.append(vals)
        a = modulus // prime
        factors.append(a * pow(a, -1, prime))

    # Grid labels are 21 times the m exponent plus the w exponent.
    data = {}
    index = 0
    total = nonzero = negatives = 0
    for i in range(315):
        for j in range(i + 1):
            for k in range(j + 1):
                if any(r[index] for r in residues):
                    c = sum(r[index] * t for r,t in zip(residues, factors)) % modulus
                    if c > modulus // 2:
                        c -= modulus
                    assert 0 < abs(c) < 2**190
                    data[i,j,k] = c
                    size = 1 if i == k else 3 if i == j or j == k else 6
                    nonzero += size
                    negatives += size * (c < 0)
                    total += size * c
                index += 1
    assert index == SIZE and total == d
    print("Nonzero coefficients", nonzero, "in", len(data), "orbits")
    print("Negative coefficients", negatives, "in", sum(c < 0 for c in data.values()), "orbits")
    assert (nonzero, negatives, len(data)) == (6343618, 630, 1068576)
    return data


def verify(data):
    groups = set()
    positive_outside = False
    for (i,j,k), c in data.items():
        a,b,h = i//21, j//21, k//21
        if c < 0:
            assert a >= 6 and b <= 3
            groups.add((a,b,h,i%21,j%21+k%21))
        if c > 0 and a < 6:
            positive_outside = True
    assert positive_outside
    count = sum(3 if b == h else 6 for a,b,h,u,n in groups)
    assert (len(groups),count) == (114,438)
    for a,b,h,u,n in groups:
        coeff = []
        for r in range(n+1):
            if r > 20 or n-r > 20:
                coeff.append(0)
                continue
            key = tuple(sorted((21*a+u,21*b+r,21*h+n-r),reverse=True))
            coeff.append(data.get(key,0))
        for block in (coeff,coeff[::-1]):
            for r in range(n+1):
                assert sum(comb(i,r)*block[i] for i in range(r,n+1)) >= 0
    print("Both orders passed for", count, "binary groups in", len(groups), "orbits.")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as folder:
        directory = Path(folder)
        with ThreadPoolExecutor(max_workers=int(os.environ.get("NINE_JOBS","4"))) as pool:
            list(pool.map(lambda p: grid(directory,p), PRIMES))
        data = coefficients(directory)
        verify(data)
        from NineBinaryData import generate
        assert generate(data) == SOURCE.with_name("NineBinaryData.lean").read_text()
        print("Lean input matches every coefficient of the 114 representatives.")
