"""Exhaustive integer tests of the four-vertex response determinant.

Vertex relabeling fixes the varying edge as 01 and the other pair as 23.
All other edges, INCLUDING 23, can have any of the indicated activities.
The packed entries are nonnegative integers bounded by the sum over all
edge sets. Each field is wide enough even without rejecting a single cycle.
"""
from itertools import combinations

PAIRS = ((0, 2), (0, 3), (1, 2), (1, 3), (2, 3))


def check(n, radix):
    edges = list(combinations(range(n), 2))[1:]  # omit 01
    size = radix**len(edges)
    shift = size.bit_length()
    mask = (1 << shift)-1
    table = [0]*size

    def visit(labels, start, index):
        v, i = labels[:2]
        code = 1 + ((v != i) << shift)
        for k, (j, l) in enumerate(PAIRS, 1):
            s, t = labels[j], labels[l]
            joined = s == t
            after = v != i and (joined or {s, t} == {v, i})
            code |= (joined+(after << shift)) << (2*k*shift)
        table[index] = code
        for h in range(start, len(edges)):
            j, k = edges[h]
            x, y = labels[j], labels[k]
            if x != y:
                visit([x if z == y else z for z in labels], h+1, index+radix**h)

    # List the acyclic monomials once. The index records their exponents.
    visit(list(range(n)), 0, 0)
    # Evaluate each affine variable at 0, ..., radix-1 in turn.
    stride = 1
    for _ in edges:
        for start in range(0, size, stride*radix):
            for row in range(start, start+stride):
                slope = table[row+stride]
                if radix == 2:
                    table[row+stride] += table[row]
                else:
                    for w in range(1, radix):
                        table[row+w*stride] = table[row]+w*slope
        stride *= radix
    # Independent check at four weight vectors by direct forest enumeration.
    from SubstitutionCheck import enumerate_graph
    for index in (0, size//3, size*3//5, size-1):
        chosen = [(x, y, index//(radix**j) % radix) for j, (x, y) in enumerate(edges)
                  if index//(radix**j) % radix]
        raw = [0]*12
        for labels, w, _ in enumerate_graph(n, chosen):
            x, y = labels[:2]
            merged = [x if t == y else t for t in labels]
            raw[0] += w
            raw[1] += w*(x != y)
            for k, (a, b) in enumerate(PAIRS, 1):
                raw[2*k] += w*(labels[a] == labels[b])
                raw[2*k+1] += w*(x != y and merged[a] == merged[b])
        if sum(v << (j*shift) for j, v in enumerate(raw)) != table[index]:
            raise ArithmeticError(("independent count", n, index))
    strict = 0
    for index, code in enumerate(table):
        total, sep = code & mask, (code >> shift) & mask
        code >>= 2*shift
        values = []
        for _ in PAIRS:
            before, after = code & mask, (code >> shift) & mask
            code >>= 2*shift
            values.append(total*after-sep*before)
        b, c, d, e, f = values
        det = (b*e+c*d-sep*sep*f)**2-4*b*c*d*e
        if not (total >= sep > 0 and min(values) >= 0 and det <= 0):
            raise ArithmeticError((n, radix, index, values, det))
        strict += det < 0
    print(f"n={n}, weights 0..{radix-1}: {size} tests, {strict} negative determinants, "
          f"{size-strict} zero")


if __name__ == '__main__':
    check(5, 4)
    check(6, 3)
    check(7, 2)
