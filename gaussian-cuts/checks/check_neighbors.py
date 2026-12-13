"""Recompute the 16-party example by incidence counts and a zeta transform.

No workbench imports. All arithmetic is exact. This checks a finite witness
and its binary neighbors, not the universal entropy or spectral inequalities.
"""
import argparse
from collections import Counter, deque
from hashlib import sha256
from itertools import combinations
import json
from pathlib import Path

# The order here also specifies the bit positions in all subset masks.
NAMES = "x1 x2 x3 x4 y1 y2 y3 y4 a q12 q34 q13 q24 q23 c d".split()
N = len(NAMES)
FULL = (1 << N) - 1
LAM = (2, 22, 1, 13, 6, 18, 5, 9, 4, 16, 8, 7, 31, 19, 24, 11)
BASIS = ((36, 16, 14), (48, 18, 1), (8, 7, 2), (40, 4),
         (48, 28, 2), (16, 4, 3), (40, 12, 1), (34, 8),
         (19, 13), (48, 16), (40, 8), (36, 2),
         (34, 4), (7, 1), (32, 6), (44, 6))
CROSS = (8, 18, 18, 0, 7, 30, 22, 8, 6, 18, 12, 5, 4, 2, 1)


def dot(a, b):
    return (a & b).bit_count() % 2


def span(b):
    s = {0}
    for v in b:
        s.update([u ^ v for u in s])
    assert len(s) == 2**len(b)
    return s


U = [span(b) for b in BASIS]


def beta(u, v):
    z = 2 if (u & v & 8) else 0
    for (i, j), c in zip(combinations(range(6), 2), CROSS):
        if u & (1 << j) and v & (1 << i):
            z ^= c
    return z


def original(i, v):
    return int(i == 0 and v in (42, 58))


def verify_normal():
    assert beta(1, 2) ^ beta(2, 1) == 8
    for i, (lam, space) in enumerate(zip(LAM, U)):
        for u in space:
            for v in space:
                assert dot(lam, beta(u, v)) == original(i, u) ^ original(i, v) ^ original(i, u ^ v)
            for v in range(64):
                assert dot(lam, beta(u, v) ^ beta(v, u)) == 0


def profile(rhs):
    # One histogram entry per group element, indexed by all kernels containing it.
    counts = [0] * (1 << N)
    for v in range(64):
        active = [(1 << i, LAM[i], rhs(i, v)) for i in range(N) if v in U[i]]
        for z in range(32):
            idx = sum(bit for bit, lam, r in active if dot(z, lam) == r)
            counts[idx] += 1
    for i in range(N):
        bit = 1 << i
        for start in range(0, FULL + 1, 2*bit):
            for mask in range(start, start+bit):
                counts[mask] += counts[mask+bit]
    assert counts[0] == 2048 and counts[-1] == 1
    assert all(c > 0 and (c & (c-1)) == 0 for c in counts)
    f = [11 - (c.bit_length()-1) for c in counts]
    h = [f[s] + f[FULL ^ s] - 11 for s in range(FULL+1)]
    assert all(0 <= t <= 11 for t in h)
    return f, h


def mask(names):
    return sum(1 << NAMES.index(i) for i in set(names.split()))


def separate(h, small):
    c = Counter()

    def entropy(a, b, m=1):
        x, y = mask(a), mask(b)
        c[x | y] += m
        c[y] -= m

    def mutual(a, b, given):
        entropy(a, given)
        entropy(a, b + ' ' + given, -1)

    for i, j in ("12", "34", "13", "24", "23"):
        mutual(f"x{i} y{j}", f"y{i} x{j}", f"q{i}{j}")
    mutual("q12 q34", "q13 q24", "c")
    mutual("c q23", "x4 y1", "d")
    for j in range(2, 5):
        cond = f"x{j} y{j}"
        if small:
            mutual("a", "x1 y1", cond)
        else:
            entropy("a", cond)
    entropy("x1", "y1 a")
    entropy("x1", "d y4", -1)
    if not small:
        entropy("a", "x1 x2 x3 x4 y1 y2 y3 y4", -3)
    c = {s: t for s, t in c.items() if t}
    assert all(sum(t for s, t in c.items() if s & (1 << j)) == 0 for j in range(N))
    val = sum(t*h[s] for s, t in c.items())
    weight = sum(map(abs, c.values()))
    assert val == -1 and weight <= 44
    if not small:
        assert len(c) == 40 and weight == 44
    return dict(terms=len(c), max_size=max(s.bit_count() for s in c), l1=weight, value=val)


def main():
    if not __debug__:
        raise RuntimeError("Use Python without -O")
    verify_normal()
    f, h = profile(original)
    shared = {v: sum(1 << i for i in range(N) if v in U[i]) for v in range(1, 64)}
    triples = {v: s for v, s in shared.items() if s.bit_count() >= 2}
    assert len(triples) == len(set(triples.values())) == 18
    assert all(t.bit_count() == 3 for t in triples.values())
    assert triples[42] == mask("x1 y4 d")
    # A BFS rooted at the exceptional vector 42. For each edge choose a
    # linear form by exhaustive search through the 64 possible masks.
    forms = {42: (0,)*N}
    queue = deque([42])
    while queue:
        a = queue.popleft()
        for b in triples:
            common = triples[a] & triples[b]
            if not common or b in forms:
                continue
            i = (common & -common).bit_length()-1
            local = [v for v in triples if v in U[i]]
            p = next(p for p in range(64) if {v for v in local if dot(v, p)} == {a, b})
            new = list(forms[a])
            new[i] ^= p
            forms[b] = tuple(new)
            queue.append(b)
    assert len(forms) == 18

    neighbors = {}
    for v, t in triples.items():
        phi = forms[v]
        f2, h2 = profile(lambda i, x: dot(phi[i], x))
        sign = -1 if v == 42 else 1
        df = {i: y-x for i, (x, y) in enumerate(zip(f, f2)) if x != y}
        dh = {i: y-x for i, (x, y) in enumerate(zip(h, h2)) if x != y}
        assert df == {t: sign} and dh == {t: sign, FULL ^ t: sign}
        neighbors[str(v)] = dict(triple=t, delta=sign, forms=phi)
    # A merged pair cannot see a changed cut that separates its endpoints.
    coverage = [sum(((t >> i) ^ (t >> j)) & 1 for t in triples.values())
                for i, j in combinations(range(N), 2)]
    assert len(coverage) == 120 and min(coverage) > 0
    # Checking seven candidates suffices for all smaller subfamilies, since
    # one could always enlarge a successful smaller subfamily.
    pairs = list(combinations(range(N), 2))
    all_pairs = (1 << len(pairs))-1
    covers = {v: sum(1 << k for k, (i, j) in enumerate(pairs)
                     if ((t >> i) ^ (t >> j)) & 1) for v, t in triples.items()}

    def covers_all(sel):
        seen = 0
        for v in sel:
            seen |= covers[v]
        return seen == all_pairs

    choices = (1, 2, 6, 16, 30, 32, 34, 38)
    assert covers_all(choices)
    assert not any(covers_all(sel) for sel in combinations(triples, 7))
    success_count = sum(covers_all(sel) for sel in combinations(triples, 8))
    return dict(scope="finite incidence counts and coefficient checks only",
                cuts_including_complements=len(h), witness_sha256=sha256(bytes(h)).hexdigest(),
                directed=separate(h, False), small_sets=separate(h, True),
                distinct_neighbors=len(forms), verified_neighbor_entries=len(forms)*len(h),
                pairs=len(coverage), least_available_neighbors=min(coverage),
                covering_subfamily=choices, min_cover_among_18=8,
                eight_element_covers=success_count, certificates=neighbors)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", type=Path)
    args = parser.parse_args()
    out = json.dumps(main(), indent=2)
    if args.check and json.loads(args.check.read_text(encoding="utf-8-sig")) != json.loads(out):
        parser.error("Incorrect finite certificate")
    print(out)
