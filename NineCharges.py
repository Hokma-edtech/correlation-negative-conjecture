"""Check the signed contact identities and square budgets on K_9.

All arithmetic is integral. A monomial is a sorted tuple of edge labels.
The local calculation uses 01, 23 and 45 as distinguished edges. Every
possible third edge is checked when comparing signs and counting charges.
Run with Python 3, without any input files.
"""
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, permutations, product

E, F, H = (0, 1), (2, 3), (4, 5)
VERTICES = tuple(range(9))
FIXED = (E, F, H)
I, T = VERTICES[:6], VERTICES[6:]
EDGES = tuple(combinations(VERTICES, 2))
ANCHORS = tuple(combinations(VERTICES[4:], 2))


def require(test, message):
    if not test:
        raise ArithmeticError(message)


def edge(i, j):
    return min(i, j), max(i, j)


def others(k):
    return tuple(t for t in T if t != k)


def key(*edges):
    return tuple(sorted(edges))


def labels(h):
    return VERTICES[:4] + h + tuple(i for i in VERTICES[4:] if i not in h)


def relabel(m, lab):
    return key(*(edge(lab[i], lab[j]) for i, j in m))


def clean(p):
    return {m: c for m, c in p.items() if c}


def add(*parts):
    out = Counter()
    for p in parts:
        out.update(p)
    return clean(out)


def mul(*parts):
    out = {(): 1}
    for p in parts:
        if isinstance(p, int):
            p = {(): p}
        q = Counter()
        for a, u in out.items():
            for b, v in p.items():
                q[key(*a, *b)] += u*v
        out = clean(q)
    return out


def var(e):
    return {(e,): 1}


def subsets(seq, limit):
    for n in range(min(len(seq), limit) + 1):
        yield from combinations(seq, n)


def cycles(fixed, free):
    """Traverse the first edge forwards, inserting singleton vertices."""
    e, f, h = fixed
    for active in subsets(free, len(free)):
        blocks = [f, h] + [(v,) for v in active]
        for order in permutations(blocks):
            for r, s in product((1, -1), repeat=2):
                direction = {f: r, h: s}
                path = e + sum((b[::direction.get(b, 1)] for b in order), ())
                sign = r*s*(1 if order.index(f) < order.index(h) else -1)
                yield path, sign


def traversal(path):
    return tuple(zip(path, path[1:] + path[:1]))


def representative_sign(path, selected):
    """Apply the representative rule directly to the oriented cycle."""
    rank = {e: j for j, e in enumerate((E, F) + selected)}
    arcs = traversal(path)
    tags = [rank.get(edge(a, b)) for a, b in arcs]
    gap = tags.index(None)
    components = []
    for j in range(1, len(path)+1):
        p = (gap+j) % len(path)
        if tags[p] is None:
            continue
        if tags[p-1] is None:
            components.append([])
        a, b = arcs[p]
        components[-1].append((tags[p], 1 if a < b else -1))
    reps = [min(c) for c in components]
    require(len(reps) == 3, 'wrong number of representative paths')
    idx = next(i for i, r in enumerate(reps) if r[0] == 0)
    (a, x), (b, y), (c, z) = reps[idx:] + reps[:idx]
    return x*y*z*(1 if b < c else -1)


def separated(selected, anchors, count):
    """Are the anchors in distinct paths of a union of count paths?"""
    comp = list(VERTICES)
    degree = Counter()
    for i, j in (E, F) + selected:
        u, v = comp[i], comp[j]
        degree.update((i, j))
        if u == v or degree[i] > 2 or degree[j] > 2:
            return False
        comp = [u if x == v else x for x in comp]
    return (len({comp[x] for x in degree}) == count
            and len({comp[e[0]] for e in anchors}) == len(anchors))


@lru_cache(None)
def branches(used):
    """Enumerate extensions by forests after contracting the whole cycle."""
    candidate = [e for e in EDGES if not set(e).issubset(used)]
    result = []
    for sub in subsets(candidate, 9-len(used)):
        comp = [0 if i in used else i for i in VERTICES]
        for i, j in sub:
            u, v = comp[i], comp[j]
            if u == v:
                break
            comp = [u if x == v else x for x in comp]
        else:
            result.append(sub)
    return result


def five_index(active, i, j, rem):
    if i not in active:
        return 2 if j in active else 0
    if j not in active:
        return 1
    return 3 if edge(i, j) in rem else 4


def compressed(a, k):
    """Generate the five sums afresh after extending one distinguished edge."""
    i, j = others(k)
    pairs = tuple(tuple(k if v == a else v for v in e) for e in FIXED)
    out = [Counter() for _ in range(5)]
    omit = {edge(*e) for e in pairs}
    for path, sign in cycles(pairs, (i, j)):
        rem = {edge(*e) for e in traversal(path)} - omit
        n = five_index(path, i, j, rem)
        out[n][key(*(rem - {edge(i, j)}))] += sign
    return list(map(clean, out))


def enumerate_rows():
    """Build the B rows, the five-entry contact vectors and the 14 sums."""
    rows = defaultdict(Counter)
    vectors = defaultdict(lambda: [Counter() for _ in range(5)])
    bare = defaultdict(Counter)
    flips = {}
    signs = 0
    for path, sign in cycles(FIXED, T):
        active = frozenset(path)
        rem = {edge(*e) for e in traversal(path)} - set(FIXED)
        internal = {e for e in rem if e[0] in T}
        bare[active.intersection(T), frozenset(internal)][key(*(rem-internal))] += sign
        for a, k in rem:
            if a in I and k in T:
                i, j = others(k)
                n = five_index(active, i, j, rem)
                mon = key(*(rem - {(a, k), edge(i, j)}))
                vectors[a, k][n][mon] += sign

        # Only contacts and edges among the three extra vertices can
        # extend the three paths while keeping the fixed edges separate.
        candidates = sorted(e for e in rem if e[1] in T)
        extensions = branches(active)
        for extra in subsets(candidates, 3):
            s = key(H, *extra)
            if not separated(s, FIXED, 3):
                continue
            for h in ANCHORS:
                lab = labels(h)
                selected = relabel(s, lab)
                ratio = sign*representative_sign(tuple(lab[x] for x in path), selected)
                require(flips.setdefault((h, selected), ratio) == ratio,
                        'sign change depends on the cycle')
                signs += 1
            missing = rem - set(extra)
            for sub in extensions:
                rows[extra][key(*missing, *sub)] += sign

    for a, k in product(I, T):
        vectors[a, k] = list(map(clean, vectors[a, k]))
        require(vectors[a, k] == compressed(a, k), 'compressed contact sign')
    print('Sign comparisons:', signs, 'over', len(flips), 'anchor and set pairs')
    return ({s: clean(p) for s, p in rows.items()}, vectors,
            {s: clean(p) for s, p in bare.items()})


def check_identities(rows, vectors, bare):
    """Compare every weighted contact polynomial by its monomial coefficients."""
    def get(active=(), required=()):
        return bare[frozenset(active), frozenset(required)]

    groups = Counter()

    def weighted(required, at):
        # Distinct terminal indices are specified. Repeated endpoints
        # in I are allowed in the weight sum, with impossible rows zero.
        pieces = []
        for ends in product(I, repeat=len(at)):
            contacts = tuple(zip(ends, at))
            s = key(*required, *contacts)
            if s in rows:
                groups[s] += 1
            row = rows.get(s, {})
            pieces.append(mul(row, *(var(e) for e in contacts)))
        return add(*pieces)

    one = {(): 1}
    pairs = {k: others(k) for k in T}
    w = {k: var(pairs[k]) for k in T}
    d = {k: add(one, *(var(e) for e in EDGES if k in e)) for k in T}
    X = {k: get((k,)) for k in T}
    V = {k: get(pairs[k]) for k in T}
    U = {k: get(pairs[k], [pairs[k]]) for k in T}
    W = {k: get(T, [pairs[k]]) for k in T}
    R = get(T)
    D = {}
    dstar = add(mul(*d.values()), mul(-2, *w.values()),
                *(mul(-1, w[k], add(w[k], one), d[k]) for k in T))
    b_terms = [mul(dstar, get()), R]
    for k in T:
        i, j = pairs[k]
        D[k] = add(mul(d[i], d[j]), mul(-1, w[k], add(w[k], one)))
        require(get(T, [pairs[i], pairs[j]]) == U[k], 'middle-vertex suppression')
        b_terms.extend([mul(D[k], X[k]), mul(add(mul(w[k], d[k]), mul(w[i], w[j])), U[k]),
                        mul(d[k], V[k]), mul(w[k], W[k])])
    require(add(*b_terms) == rows[()], 'singleton row')

    require(weighted((), T) == add(mul(8, R), *(mul(2, w[k], W[k]) for k in T)),
            'three contacts')
    for k in T:
        i, j = pairs[k]
        for a in I:
            b = (a, k)
            f, x, y, u, v = vectors[b]
            t = add(mul(D[k], f), mul(d[j], x), mul(d[i], y), mul(w[k], u), v)
            require(t == rows[(b,)], 'contact with all forest extensions')
            target = mul(2, add(mul(d[j], x), mul(d[i], y), mul(w[k], u), mul(2, v)))
            pieces = []
            for r, z in product(I+(k,), (i, j)):
                g = edge(r, z)
                pieces.append(mul(var(g), rows.get(key(b, g), {})))
            require(add(*pieces) == target, 'second contact identity')

        vk = [mul(2, X[k]), add(mul(2, V[j]), mul(w[j], U[j])),
              add(mul(2, V[i]), mul(w[i], U[i])),
              add(mul(2, W[k]), mul(w[j], U[i]), mul(w[i], U[j])),
              add(mul(2, R), mul(w[j], W[j]), mul(w[i], W[i]))]
        for n in range(5):
            p = add(*(mul(var((a, k)), vectors[a, k][n]) for a in I))
            require(p == vk[n], 'weighted contact vector')
        J = add(mul(4, d[k], V[k]), mul(4, R), mul(2, w[i], W[i]),
                mul(2, w[j], W[j]), mul(w[i], w[j], U[k]),
                mul(w[k], d[k], U[k]), mul(w[k], W[k]))
        require(weighted((), (i, j)) == J, 'two contacts')
        for l, r in ((i, j), (j, i)):
            require(weighted((pairs[k],), (l,)) ==
                    add(mul(d[k], U[k]), W[k], mul(w[l], U[r])),
                    'one required edge and a contact')
            require(weighted((pairs[k],), (l, k)) ==
                    add(mul(2, W[k]), mul(w[l], U[r])),
                    'one required edge and two contacts')
            require(weighted((pairs[i], pairs[j]), (l,)) == U[k],
                    'required two-edge path and a contact')
    require(groups == Counter({s: 1 for s in rows if len(s) in (2, 3)}),
            'the additional square groups do not partition the available rows')
    print('All signed contact and forest extension identities agree.')
    print('Contact vectors:', len(vectors), 'singleton monomials:', len(rows[()]))


def check_budgets(rows):
    """Use eighths for the charges in 2 Delta and halves for 2 H."""
    charges = Counter()
    lifted = Counter()
    for h in ANCHORS:
        lab = labels(h)
        for k in T:
            i, j = others(k)
            lifted[relabel((H, (i, j)), lab)] += 2
            lifted[relabel((H, edge(i, k), edge(j, k)), lab)] += 2
            for a in I:
                b = (a, k)
                twice_alpha = 2 if a < 4 else 1
                lifted[relabel((H, (i, j), b), lab)] += twice_alpha
                charges[relabel((H, b), lab)] += 8*twice_alpha
                for r, z in product(I+(k,), (i, j)):
                    g = edge(r, z)
                    if key(b, g) in rows:
                        charges[relabel((H, b, g), lab)] += twice_alpha
        for extra in rows:
            if len(extra) in (2, 3):
                triple = len(extra) == 3 and all(a in I for a, b in extra)
                charges[relabel((H, *extra), lab)] += 8 if triple else 4

    background = tuple(e for e in EDGES if e not in (E, F))
    expected = {s for n in (2, 3) for s in combinations(background, n)
                if separated(s, (E, F), 4)}
    require(set(lifted) == expected and set(lifted.values()) == {4},
            'wrong four-path multiplicity')
    print('Four-path sets with coefficient two:', len(lifted))
    require(all(separated(s, (E, F), 3) for s in charges),
            'a charged square does not have three components')
    distribution = Counter((len(s), v) for s, v in charges.items())
    require(len(charges) == 3150 and max(charges.values()) <= 16, 'square budget exceeded')
    require(distribution == {(2, 16): 150, (3, 6): 240, (3, 8): 360,
                             (3, 14): 240, (3, 16): 60, (4, 4): 960,
                             (4, 8): 480, (4, 16): 660}, 'unexpected charge distribution')
    print('Charged sets of sizes 2, 3, 4:',
          [sum(len(s) == n for s in charges) for n in (2, 3, 4)])
    print('Total charged sets:', len(charges), 'maximum charge: 16/8')


if __name__ == '__main__':
    rows, vectors, bare = enumerate_rows()
    check_identities(rows, vectors, bare)
    check_budgets(rows)
