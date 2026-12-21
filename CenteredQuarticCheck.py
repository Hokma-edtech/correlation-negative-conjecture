"""Integer tests of the centered coefficient and the two axes.

The variable disjoint pair is 02,13 and the marks are 01,23.
Both other cross activities 03,12 are included in the grid.
"""

from itertools import combinations


def counts(labels):
    """Sixteen addability tests, with 01,23,02,13 indexed by bits 0 to 3."""
    edges = [(0, 1), (2, 3), (0, 2), (1, 3)]
    for bits in range(16):
        v = labels[:4]
        for j, (i, k) in enumerate(edges):
            if bits >> j & 1:
                a, b = v[i], v[k]
                if a == b:
                    yield 0
                    break
                v = [a if s == b else s for s in v]
        else:
            yield 1
    yield int(len(set(labels[:4])) == 4)


def evaluate(entries):
    m = entries[-1]
    R = [[0]*3 for _ in range(3)]
    for i in range(4):
        for j in range(4):
            R[(i & 1)+(j & 1)][(i >> 1)+(j >> 1)] += (
                entries[4*i+1]*entries[4*j+2]-entries[4*i]*entries[4*j+3])
    (a, b, c), (d, e, f), (g, h, k) = R
    if not (k == m*m and f % m == 0 and h % m == 0):
        raise ArithmeticError("normalization")
    if not (a >= 0 and c >= 0 and g >= 0 and
            (b >= 0 or b*b <= 4*a*c) and (d >= 0 or d*d <= 4*a*g)):
        raise ArithmeticError("axis test")
    p2 = 4*(a*k+d*f+g*c)-e*e-2*b*h
    p3 = 4*(d*k+g*f)-2*e*h
    p4 = 4*g*k-h*h
    x = f//m  # twice the numerator of X0 over the discrete mass
    scaled = 2*m*m*p2-3*m*x*p3+3*x*x*p4
    if scaled < 0:
        raise ArithmeticError("centered coefficient")
    return scaled >= m**6


def check(n, radix):
    skip = {(0, 1), (2, 3), (0, 2), (1, 3)}
    edges = [e for e in combinations(range(n), 2) if e not in skip]
    size = radix**len(edges)
    shift = size.bit_length()
    mask = (1 << shift)-1
    table = [0]*size

    def visit(labels, start, index):
        table[index] = sum(v << (j*shift) for j, v in enumerate(counts(labels)))
        for h in range(start, len(edges)):
            j, k = edges[h]
            x, y = labels[j], labels[k]
            if x != y:
                visit([x if z == y else z for z in labels], h+1, index+radix**h)

    visit(list(range(n)), 0, 0)
    # Evaluate the affine variables. No count can exceed radix**len(edges).
    stride = 1
    for _ in edges:
        for start in range(0, size, stride*radix):
            for row in range(start, start+stride):
                slope = table[row+stride]
                for w in range(1, radix):
                    table[row+w*stride] = table[row]+w*slope
        stride *= radix
    large = 0
    for index, code in enumerate(table):
        entries = [(code >> (j*shift)) & mask for j in range(17)]
        try:
            large += evaluate(entries)
        except ArithmeticError as exc:
            raise ArithmeticError((n, radix, index, entries)) from exc
    print(f"n={n}, weights 0..{radix-1}, {size} axis and coefficient tests, "
          f"{large} with C >= 1/2.")


if __name__ == "__main__":
    check(5, 6)
    check(6, 3)
    check(7, 2)
