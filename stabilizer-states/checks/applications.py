"""Finite checks for the path-wire construction and planar cut formulas.

Only integer arithmetic is used. No general rank lower bound is inferred by
sampling. Run with Python 3.11+ without the optimization flag.
"""
from __future__ import annotations

from collections import Counter
from itertools import product, combinations
import json


def dot(x, y, n):
    return sum(a*b for a, b in zip(x, y, strict=True)) % n


def path_construction(n, m):
    alphabet = tuple(product(range(n), repeat=m))
    outputs = Counter()
    # The local map at party 2 removes all terms except y = a.
    for a, b, c, d, e in product(alphabet, repeat=5):
        y = a
        fourth = tuple((u-v) % n for u, v in zip(d, y, strict=True))
        observed = (dot(a, b, n) + dot(b, c, n) +
                    dot(c, fourth, n) + dot(d, e, n)) % n
        out = (a, b, c, fourth, e)
        expected = sum(dot(out[j-1], out[j], n) for j in range(5)) % n
        assert observed == expected
        outputs[out] += 1
    assert len(outputs) == n**(5*m)
    assert set(outputs.values()) == {1}
    return len(outputs)


def cut_certificate(n, m):
    # Use integer ranks. In each term a wire contributes its dimension
    # exactly when the corresponding edge crosses the cut.
    def rank(mask, p):
        powers = (m, p, 2*m-p, m)
        return n**sum(powers[i] for i in range(4)
                      if ((mask >> i) ^ (mask >> (i+1))) & 1)

    def target(mask):
        k = mask.bit_count()
        return n**(m*min(k, 5-k))

    for a in range(32):
        assert max(rank(a, 0), rank(a, 2*m)) >= target(a)
    for p in range(2*m+1):
        assert min(rank(3, p), rank(24, p)) <= n**m < target(3)
    return 32


def orientation(x, i, j, k):
    # Coefficients of the determinant after x_i -> x_i + t(i,i^2).
    def sub(p, q):
        return p[0]-q[0], p[1]-q[1]

    def det(p, q):
        return p[0]*q[1] - p[1]*q[0]

    def perturbation(a):
        return a, a*a

    a, b = sub(x[j], x[i]), sub(x[k], x[i])
    c, d = sub(perturbation(j), perturbation(i)), sub(perturbation(k), perturbation(i))
    coeff = (det(a, b), det(a, d) + det(c, b), det(c, d))
    assert coeff[-1]
    return next(u for u in coeff if u) > 0


def chord_terms(x, rank):
    # Each entry (a,b) stands for sqrt(a) log_2(b) / 2.
    result = []
    for i, j in combinations(range(len(x)), 2):
        mask = sum(1 << k for k in range(len(x)) if k not in (i, j)
                   and orientation(x, i, j, k))
        a = sum((u-v)**2 for u, v in zip(x[i], x[j], strict=True))
        u = rank(mask | (1 << i))*rank(mask | (1 << j))
        v = rank(mask)*rank(mask | (1 << i) | (1 << j))
        assert u >= v > 0 and u % v == 0
        result.append((a, u//v))
    return result


def sign_check():
    alph = [[(j, a) for j in range(3) if j != i for a in range(8)]
            for i in range(3)]
    signs = Counter()
    rows = [[] for _ in range(16)]
    for x in product(*alph):
        count = sum(x[i][0] == j and x[j][0] == i and x[i][1] == x[j][1]
                    for i, j in combinations(range(3), 2))
        s = 1 - 2*count
        assert s in (-1, 1)
        signs[s] += 1
        rows[alph[0].index(x[0])].append(s)
    assert sum(a*b for a, b in zip(rows[0], rows[1], strict=True)) == 192
    # A rank certificate via a prime field gives a lower bound over C.
    r = 0
    prime = 1009
    for col in range(256):
        pivot = next((i for i in range(r, 16) if rows[i][col] % prime), None)
        if pivot is None:
            continue
        rows[pivot], rows[r] = rows[r], rows[pivot]
        inv = pow(rows[r][col], -1, prime)
        for i in range(r+1, 16):
            k = rows[i][col]*inv % prime
            rows[i] = [(a-k*b) % prime for a, b in zip(rows[i], rows[r], strict=True)]
        r += 1
        if r == 16:
            break
    assert r == 16
    return {"positive": signs[1], "negative": signs[-1], "first_rank_mod_1009": r}


def certificate():
    if not __debug__:
        raise RuntimeError("Do not disable Python assertions")
    path = []
    for n, m in ((2,1),(3,1),(4,1),(2,2),(2,3),(3,2)):
        path.append({"N": n, "m": m, "outputs": path_construction(n, m),
                     "cuts_checked": cut_certificate(n, m)})
    mixed = [1,4,4,2,2,4,4,1]
    triangle = chord_terms([(0,0),(3,0),(0,4)], lambda a: mixed[a])
    assert triangle == [(9,8),(16,2),(25,2)]
    # Collinear co-locations: exact price 4 log_2(N) at N=2.
    line = chord_terms([(i,0) for i in (0,0,1,2,2)],
                       lambda a: 2**min(a.bit_count(),5-a.bit_count()))
    assert all(b > 0 and b & (b-1) == 0 for a, b in line)
    assert sum({0:0,1:1,4:2}[a]*(b.bit_length()-1) for a, b in line) == 8
    return {"path": path, "mixed_triangle": triangle, "grouped_pentagon": line,
            "sign_tensor": sign_check()}


if __name__ == "__main__":
    print(json.dumps(certificate(), indent=2))
