"""Check EKK Fig. 4 and the perfect representatives through six local qubits.

All calculations are exact over the binary field.  A diagram is (n, arms),
with arms[i] a tuple of independent row masks for f_i on n input bits.
The graph check uses the edge lists, not published class counts as input.
"""
from itertools import permutations
from collections import Counter
import json


def unit(n):
    return tuple(1 << i for i in range(n))


def parity(x):
    return x.bit_count() & 1


def apply(rows, x):
    return sum(parity(r & x) << i for i, r in enumerate(rows))


def transpose(rows, width):
    return tuple(apply(rows, bit) for bit in unit(width))


def rref(rows):
    pivots = {}
    for r in rows:
        for col in sorted(pivots, reverse=True):
            if r & (1 << col):
                r ^= pivots[col]
        if r:
            j = r.bit_length()-1
            for col in pivots:
                if pivots[col] & (1 << j):
                    pivots[col] ^= r
            pivots[j] = r
    return tuple(pivots[j] for j in sorted(pivots))


def ker(rows, width):
    m = rref(rows)
    piv = [1 << (r.bit_length()-1) for r in m]
    return tuple(b | sum(p for r, p in zip(m, piv) if b & r) for b in unit(width) if b not in piv)


def span(basis):
    out = [0]
    for x in basis:
        out.extend([x ^ y for y in out])
    return out


def flatten(arms):
    return tuple(x for w in arms for x in w)


def split(rows, widths):
    i = 0
    arms = []
    for w in widths:
        arms.append(tuple(rows[i:i+w]))
        i += w
    assert i == len(rows)
    return tuple(arms)


def full(X):
    n, arms = X
    assert len(arms) == 4
    assert all(len(rref(w)) == len(w) for w in arms)
    assert all(len(rref(flatten(arms[:i]+arms[i+1:]))) == n for i in range(4))
    return X


def dual(X):
    n, arms = X
    w = [len(b) for b in arms]
    checks = ker(transpose(flatten(arms), n), sum(w))
    return full((len(checks), split(transpose(checks, sum(w)), w)))


def hom(X, Y):
    n, arms = X
    m, target = Y
    eqs = []
    for a, b in zip(arms, target):
        for u in ker(a, n):
            for r in b:
                eqs.append(sum(u << (i*n) for i in range(m) if r & (1 << i)))
    return ker(eqs, n*m)


def decode(a, n):
    return tuple((a >> (i*n)) & ((1 << n)-1) for i in range(n))


def combination(rows, mask):
    z = 0
    for i, r in enumerate(rows):
        if mask >> i & 1:
            z ^= r
    return z


def iso(X, Y):
    n, arms = X
    m, target = Y
    if n != m or tuple(map(len, arms)) != tuple(map(len, target)):
        return None
    for h in span(hom(X, Y)):
        change = decode(h, n)
        if len(rref(change)) != n:
            continue
        witnesses = []
        for a, b in zip(arms, target):
            options = {combination(a, c): c for c in range(1 << len(a))}
            local = [options[combination(change, v)] for v in b]
            assert len(rref(local)) == len(a)
            for x in unit(n):
                assert apply(local, apply(a, x)) == apply(b, apply(change, x))
            witnesses.append(local)
        return {"central": list(change), "party_rows": witnesses}
    return None


def indecomposable(X):
    n, _ = X
    basis = hom(X, X)
    idem = []
    for h in span(basis):
        rows = decode(h, n)
        if all(combination(rows, r) == r for r in rows):
            idem.append(rows)
    assert set(idem) == {unit(n), (0,)*n}
    return len(basis)


def reflect_back(X):
    n, arms = X
    ks = [ker(w, n) for w in arms]
    total = sum(map(len, ks))
    pre = ker(transpose(flatten(ks), n), total)
    return full((len(pre), split(transpose(pre, total), list(map(len, ks)))))


def positive(d, N, j=0):
    assert d in (1, 2)
    X = (1, tuple((1,) if d == 1 and i == j else () for i in range(4)))
    while len(flatten(X[1])) < N:
        X = reflect_back(X)
    assert len(flatten(X[1])) == N == 2*X[0]-d
    return X


def pair(E, F):
    n = len(E)
    return full((n, tuple(rref(A) for B in (E, F)
                          for A in (B, tuple(r ^ (1 << i) for i, r in enumerate(B))))))


def chain(n, side):
    E = tuple(1 << i if (i+side) % 2 else 0 for i in range(n))
    F = []
    for i, r in enumerate(E):
        j = 1
        while j <= i:
            r ^= 1 << (i-j)
            j *= 2
        F.append(r)
    assert all(combination(F, r) == r for r in F)
    return pair(E, F)


def field_word(x, h):
    k = h.bit_length()-1
    while x >= (1 << k):
        x ^= h << (x.bit_length()-k-1)
    return x


def irreducibles(k):
    return tuple(h for h in range(2**k+1, 2**(k+1), 2)
                 if not any(field_word(h, g) == 0 for g in range(3, 1 << (k//2+1), 2)))


def field_code(h):
    """Two coordinates x,y and the two values x+y, x+t*y, with t mod h."""
    k = h.bit_length()-1
    data = unit(k)
    B = transpose([field_word(2*r, h) for r in data], k)
    return full((2*k, (data, tuple(r << k for r in data),
                       tuple(r | (r << k) for r in data),
                       tuple(x | (y << k) for x, y in zip(data, B)))))


def relabel(X, perm):
    return X[0], tuple(X[1][i] for i in perm)


ORDERS = tuple(permutations(range(4)))


def labelled_list(N):
    if N % 2:
        return [("positive_1", positive(1, N, j)) for j in range(4)]
    out = []
    if N % 4 == 0:
        out.append(("positive_2", positive(2, N)))
    for side in (0, 1):
        base = chain(N//2, side)
        for p in ORDERS:
            X = relabel(base, p)
            Y = dual(X)
            if not any(iso(X, Z) or iso(Y, Z) for _, Z in out):
                out.append(("chain", X))
    if N == 8:
        out.append(("irreducible_2", field_code(7)))
    return out


def graph_to_code(parties, edges):
    """Two-colour a graph. Hadamards on colour 1 produce a binary code state."""
    N = len(parties)
    nbr = [set() for _ in range(N)]
    for a, b in edges:
        assert 0 <= a < N and 0 <= b < N and a != b
        nbr[a].add(b)
        nbr[b].add(a)
    colors = {0: 0}
    work = [0]
    while work:
        a = work.pop()
        for b in nbr[a]:
            if b not in colors:
                colors[b] = 1-colors[a]
                work.append(b)
            assert colors[b] != colors[a]
    assert len(colors) == N
    left = [i for i in range(N) if not colors[i]]
    right = [i for i in range(N) if colors[i]]
    basis = dict(zip(left, unit(len(left))))
    cols = [basis[i] if i in basis else sum(basis[j] for j in nbr[i]) for i in range(N)]
    for x in range(1 << N):
        phase = sum((x >> a & 1)*(x >> b & 1) for a, b in edges) % 2
        z = sum(basis[j] for j in left if (x >> j) & 1)
        assert phase == sum(parity(z & cols[j]) for j in right if (x >> j) & 1) % 2
    return full((len(left), tuple(tuple(cols[i] for i, p in enumerate(parties) if p == j)
                                 for j in range(4)))), right


def figure():
    """EKK arXiv:2203.04202v2 p.14, Fig. 4. Use labels up to permutation.

    For n=8 exceptions, order the parties TL, TR, BR, BL, outside vertex first.
    A curved edge is 6--2. Crossings do not create vertices.
    """
    for N in range(2, 11):
        yield "path_%d" % N, tuple(i % 4 for i in range(N)), [(j, j+1) for j in range(N-1)]
    yield "star_4", (0, 1, 2, 3), [(0, 1), (0, 2), (0, 3)]
    parties = (0, 0, 1, 1, 2, 2, 3, 3)
    yield "eight_middle", parties, [(0, 2), (0, 3), (1, 2), (0, 6), (1, 7), (3, 5),
                                     (2, 4), (4, 6), (5, 7)]
    yield "eight_right", parties, [(0, 7), (1, 5), (3, 7), (3, 5), (2, 4), (2, 6), (4, 7)]


def compare():
    listings = {n: labelled_list(n) for n in range(2, 11)}
    for items in listings.values():
        for _, X in items:
            indecomposable(X)
            indecomposable(dual(X))
    identified = {}
    covered = set()
    total = 0
    for name, parties, edges in figure():
        N = len(parties)
        represented = set()
        X, right = graph_to_code(parties, edges)
        d0 = indecomposable(X)
        for perm in ORDERS:
            P = relabel(X, perm)
            Y = dual(P)
            matches = []
            for j, (family, Z) in enumerate(listings[N]):
                wit = iso(P, Z)
                if wit is not None:
                    matches.append((j, family, False, wit))
                elif (wit := iso(Y, Z)) is not None:
                    matches.append((j, family, True, wit))
            assert len(matches) == 1, (name, perm, matches)
            j, family, use_dual, wit = matches[0]
            represented.add((N, j))
            if perm == (0, 1, 2, 3):
                identified[name] = {"family": family, "hadamards": right, "use_dual": use_dual,
                                    "end_dimension": d0, "canonical_index": j, **wit}
            total += 1
        assert not covered.intersection(represented)
        covered.update(represented)
        identified[name]["labelled_orbit"] = len(represented)
    assert len(covered) == sum(map(len, listings.values()))
    return identified, total, {str(n): len(items) for n, items in listings.items()}


def primary_moduli(k):
    """The modulus h**a is represented by its coefficient bits in F_2[z]."""
    for r in range(2, k+1):
        if k % r:
            continue
        for h in irreducibles(r):
            power = 1
            for _ in range(k//r):
                power = combination(tuple(power << i for i in range(r+1)), h)
            assert power.bit_length() == k+1
            yield h, k//r, power


def ame_check(k):
    parameters = list(primary_moduli(k))
    seen = []
    for h, exponent, modulus in parameters:
        X = field_code(modulus)
        n, arms = X
        # Enumerate idempotents of the ordinary endomorphism ring. Check
        # all six projections to pairs of parties and the ordinary dual.
        assert indecomposable(X) == k and iso(X, dual(X))
        assert all(len(rref(a+b)) == n for i, a in enumerate(arms) for b in arms[i+1:])
        assert all(not hom(X, Y) for Y in seen)
        seen.append(X)
    return {"local_qubits": k, "count": len(seen),
            "parameters": [{"irreducible": h, "exponent": a, "modulus": m}
                           for h, a, m in parameters]}


def certificate():
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    table, total, counts = compare()
    classes = [ame_check(k) for k in range(2, 7)]
    assert [c["count"] for c in classes] == [1, 2, 4, 6, 12]
    return {"source": "https://arxiv.org/pdf/2203.04202v2#page=14",
            "scope": "Graph-to-code isomorphisms and finite examples. No general PLU or filtering certification.",
            "labelled_matches": total, "labelled_classes_by_qubit_count": counts,
            "representatives": table, "perfect_examples": classes}


if __name__ == "__main__":
    print(json.dumps(certificate(), indent=2))
