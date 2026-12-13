"""Exact finite checks for the five-party non-uniqueness construction.

No floating point or third-party packages. Row bit j is the coefficient of
column j over GF(2). Neither the PLU theorem nor novelty is certified by this.
"""
from __future__ import annotations

from collections import Counter
from itertools import product
import json


def parity(x):
    return x.bit_count() & 1


def apply(rows, x):
    return sum(parity(r & x) << i for i, r in enumerate(rows))


def eye(m):
    return tuple(1 << i for i in range(m))


P, H, M = (1,), (2, 1), (3, 7, 5)
PH = (1, 4, 2)


def sign_bit(form, labels):
    return sum(parity(labels[i-1] & apply(form, x)) for i, x in enumerate(labels)) % 2


def change_of_basis():
    perm = tuple(apply(M, x) for x in range(8))
    assert len(set(perm)) == 8
    reverse = [perm.index(x) for x in range(8)]
    for a, b in product(range(8), repeat=2):
        assert parity(perm[a] & perm[b]) == parity(a & apply(PH, b))
    count = 0
    for x in product(range(8), repeat=5):
        result = tuple(reverse[y] for y in x)
        ph = sign_bit(P, [y & 1 for y in result]) ^ sign_bit(H, [y >> 1 for y in result])
        assert ph == sign_bit(eye(3), x)
        count += 1
    return {"register_order": "least significant bit first", "source_to_target": reverse,
            "pairings_checked": 64, "all_signed_amplitudes": count}


def triple(form):
    """Trace out registers 3 and 4 directly using integer sign vectors and verify the three-party marginal."""
    q = 1 << len(form)
    states = list(product(range(q), repeat=3))
    outer = list(product(range(q), repeat=2))
    rows = []
    for state in states:
        rows.append(sum(sign_bit(form, state + rest) << k for k, rest in enumerate(outer)))
    for k, (a, b, c) in enumerate(states):
        for j, (x, y, z) in enumerate(states):
            gram = q*q - 2*(rows[k] ^ rows[j]).bit_count()
            predicted = (a == x and c == z) * q*q * (-1)**parity((b ^ y) & apply(form, a ^ c))
            assert gram == predicted
    return {"local_dimension": q, "gram_entries": len(states)**2, "trace_denominator": q**5}


def kernel(rows, width):
    """Eliminate homogeneous GF(2) equations with largest-bit pivots."""
    pivots = {}
    for r in rows:
        while r:
            j = r.bit_length()-1
            if j not in pivots:
                pivots[j] = r
                break
            r ^= pivots[j]
    free = []
    for col in range(width):
        if col in pivots:
            continue
        x = 1 << col
        for j in sorted(pivots):
            x |= parity(pivots[j] & x) << j
        assert not any(parity(x & r) for r in rows)
        free.append(x)
    return free


def subspace(basis):
    out = [0]
    for x in basis:
        out += [x ^ y for y in out]
    return out


def projection_counts(form, n):
    """Solve directly for all partywise E with E L contained in L and E*=E.

    Start from a general 2m-by-2m matrix at each site. Use the images of the
    generators of L to impose membership in L. No odd-cycle formula assumed.
    """
    m = len(form)
    p = 2*m
    width = n*p*p

    def coef(site, out_bit, in_bit):
        return 1 << ((site*p+out_bit)*p+in_bit)

    equations = []
    for gen in range(m*n):
        x = [(1 << (gen % m)) if i == gen//m else 0 for i in range(n)]
        z = [apply(form, x[i-1] ^ x[(i+1) % n]) for i in range(n)]
        exponents = [a | (b << m) for a, b in zip(x, z)]
        image = [[sum(coef(i, u, v) for v in range(p) if (t >> v) & 1)
                  for u in range(p)] for i, t in enumerate(exponents)]
        for i in range(n):
            for k, r in enumerate(form):
                row = image[i][k + m]
                for b in range(m):
                    if (r >> b) & 1:
                        row ^= image[i-1][b] ^ image[(i+1) % n][b]
                equations.append(row)
    dim = len(kernel(equations, width))
    for i in range(n):
        for a in range(p):
            for b in range(a):
                equations.append(coef(i, (a+m) % p, b) ^ coef(i, (b+m) % p, a))
    symmetric = kernel(equations, width)
    hist = Counter()
    for e in subspace(symmetric):
        blocks = [[(e >> ((i*p+j)*p)) & ((1 << p)-1) for j in range(p)] for i in range(n)]
        if not all(apply(b, apply(b, 1 << j)) == apply(b, 1 << j)
                   for b in blocks for j in range(p)):
            continue
        ranks = [p-len(kernel(b, p)) for b in blocks]
        assert len(set(ranks)) == 1 and not ranks[0] % 2
        hist[ranks[0]//2] += 1
    return {"n": n, "form": list(form), "ambient_bits": width,
            "endomorphism_dimension": dim, "self_adjoint_dimension": len(symmetric),
            "idempotents_by_local_qubit_rank": {str(k): hist[k] for k in sorted(hist)}}


def certificate():
    if not __debug__:
        raise RuntimeError("Do not use Python -O, all assertions must run")
    records = []
    for n in (5, 7, 9):
        for form in (P, H, eye(2), PH, eye(3), (2, 1, 8, 4), eye(4)):
            record = projection_counts(form, n)
            m = len(form)
            assert record["endomorphism_dimension"] == m*m
            assert record["self_adjoint_dimension"] == m*(m+1)//2
            hist = record["idempotents_by_local_qubit_rank"]
            assert (len(hist) == 2) == (form in (P, H))
            assert hist["0"] == hist[str(m)] == 1
            if form == PH:
                assert hist == {"0": 1, "1": 4, "2": 4, "3": 1}
            records.append(record)
    even = projection_counts(H, 6)
    assert even["idempotents_by_local_qubit_rank"].get("1", 0) > 0
    return {"scope": "Exact small PLC and reduced-density checks. No test of arbitrary unitaries or novelty.",
            "matrix_M_rows": M, "map": change_of_basis(),
            "direct_partial_traces": [triple(b) for b in (P, H, eye(2), PH, eye(3))],
            "projection_search": records, "even_cycle_control": even}


if __name__ == "__main__":
    result = json.dumps(certificate(), indent=2) + "\n"
    print(result, end="")
