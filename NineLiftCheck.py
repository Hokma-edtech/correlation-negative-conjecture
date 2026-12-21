"""Prepare the degree-twelve coefficient list for NineRemainder.cpp.

Run with one argument, a temporary output filename.
Uses the eight-vertex cycle generator in EightCyclesCheck.py.
"""
from collections import Counter
from itertools import combinations
import sys

from EightCyclesCheck import add, clean, cycles, residual, times, unit, require


def bare(h):
    a, b = sorted(set(range(4, 8)) - set(h))
    F, X, Y, U, V = [Counter() for _ in range(5)]
    for path, sign in cycles(a, b, h):
        rem = list(residual(path))
        rem.remove(h)
        if a not in path and b not in path:
            target = F
        elif b not in path:
            target = X
        elif a not in path:
            target = Y
        elif (a, b) in rem:
            target = U
            rem.remove((a, b))
        else:
            target = V
        target[tuple(sorted(rem))] += sign
    return add(times(U, U), times(-4, X, Y), times(4, V, F))


def rank_one(p):
    # The coefficient of t^i after w_jk -> w_jk + t w_j8 w_k8.
    out = [Counter() for i in range(9)]
    for m, c in p.items():
        require(len(m) == 8)
        require(Counter(x for e in m for x in e) ==
                Counter({i: 2 for i in range(8)}))
        for i in range(9):
            for chosen in combinations(range(8), i):
                z = tuple(sorted(x for j, ij in enumerate(m)
                                 for x in ([(k, 8) for k in ij]
                                           if j in chosen else [ij])))
                out[i][z] += c
    return [clean(q) for q in out]


def high(out):
    # Degree twelve uses only the linear part of d = 1 + sum w_j8.
    A = Counter()
    d = add(*(unit((u, 8)) for u in range(8)))
    for i, q in enumerate(out[:3]):
        q = times(q, unit((4, 5), (6, 7)), *([d]*(2-i)))
        for m, c in q.items():
            require(len(m) == 12 and max(Counter(m).values()) <= 2)
            deg = Counter(x for e in m for x in e)
            if all(deg[x] >= (2 if x < 4 else 3) for x in range(9)):
                A[m] += c
    print("Fixed two pairs, coefficients retained:", len(clean(A)))
    T = Counter()
    for v in range(4, 9):
        a, b, c, d = sorted(set(range(4, 9)) - {v})
        for p in [(a, b, c, d), (a, c, b, d), (a, d, b, c)]:
            t = (0, 1, 2, 3) + p + (v,)
            M = {(i, j): 10*min(t[i], t[j]) + max(t[i], t[j])
                 for i, j in combinations(range(9), 2)}
            for m, c in A.items():
                T[tuple(sorted(M[e] for e in m))] += c
    return clean(T)


if __name__ == '__main__':
    require(len(sys.argv) == 2)
    psi = bare((6, 7))
    require(psi == bare((4, 5)))
    out = rank_one(psi)
    print("Rank-one expansion by degree:", [len(p) for p in out])
    require([len(p) for p in out] == [1320, 9696, 19584] + [0]*6)
    T = high(out)
    require(len(T) == 923880)
    with open(sys.argv[1], 'w') as f:
        for m, n in T.items():
            print(n, *m, file=f)
