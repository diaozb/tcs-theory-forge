"""Finite stress test for a mixed-layer subgroup code, standard library only.

G = GL(2,5). Embed G x C2 by (g,x) |-> (g, [g] modulo scalars, det(g), x).
Check both Latin properties, quotient compatibility, visible and invisible
coordinates and a nonlocal change of section on every ordered pair.
No numerical approximation and no evaluation of spectral prices.
"""
import argparse
from collections import defaultdict
from itertools import product
import json
from pathlib import Path

I = (1, 0, 0, 1)


def mul(g, h):
    a, b, c, d = g
    e, f, k, l = h
    return ((a*e+b*k) % 5, (a*f+b*l) % 5,
            (c*e+d*k) % 5, (c*f+d*l) % 5)


def scale(s, g):
    return tuple((s*t) % 5 for t in g)


def det(g):
    a, b, c, d = g
    return (a*d-b*c) % 5


def inv(g):
    a, b, c, d = g
    return scale(pow(det(g), -1, 5), (d, -b, -c, a))


def sign_class(g):
    return min(g, scale(-1, g))


def project(g):
    return min(scale(s, g) for s in (1, 2, 3, 4))


def latin(table, size):
    """Require all rows and all columns to give permutations."""
    rows, cols = defaultdict(set), defaultdict(set)
    for (a, b), out in table.items():
        rows[a].add(out)
        cols[b].add(out)
    assert len(table) == size**2
    assert set(rows) == set(cols) and len(rows) == size
    assert all(v == set(rows) for v in rows.values())
    assert all(v == set(cols) for v in cols.values())


def agree(table, a, b, out):
    assert table.setdefault((a, b), out) == out


def main():
    if not __debug__:
        raise RuntimeError("Use Python without -O")
    G = [g for g in product(range(5), repeat=4) if det(g)]
    assert len(G) == 480
    sign = {g: sign_class(g) for g in G}
    pg = {g: project(g) for g in G}
    iv = {g: inv(g) for g in G}
    assert all(mul(g, iv[g]) == mul(iv[g], g) == I for g in G)
    P = sorted(set(pg.values()))
    # M is PSL(2,5). Representatives lift to SL(2,5), with no need for
    # a multiplicative section. Every nonidentity involution lifts to order 4.
    lifts = {pg[g]: sign[g] for g in G if det(g) == 1}
    M = sorted(lifts)
    assert len(P) == 120 and len(M) == 60
    invol = [m for m in M if m != I and pg[mul(m, m)] == I]
    assert len(invol) == 15 and all(mul(lifts[m], lifts[m]) == scale(-1, I) for m in invol)
    # Check the simple normal layer directly by conjugacy class sizes.
    conjug = {g: tuple(pg[mul(mul(g, m), iv[g])] for m in M) for g in P}
    assert len(set(conjug.values())) == len(P)
    assert all(set(row) == set(M) for row in conjug.values())
    classes = {frozenset(conjug[g][i] for g in M) for i in range(len(M))}
    sizes = sorted(map(len, classes))
    assert sizes == [1, 12, 12, 15, 20]
    for bits in product((0, 1), repeat=len(sizes)-1):
        size = 1 + sum(n*b for n, b in zip(sizes[1:], bits))
        assert size in (1, len(M)) or len(M) % size != 0
    # p(g) = r^e k(g) in PGL, e=0 or 1 from the determinant square class.
    # k(g) is represented by a cyclic label for translations only.
    r = (2, 0, 0, 1)
    rank = {m: i for i, m in enumerate(M)}
    label, k = {}, {}
    fibers = defaultdict(set)
    for g in G:
        odd = det(g) in (2, 3)
        k[g] = pg[mul(iv[r], g)] if odd else pg[g]
        assert pg[mul(r if odd else I, k[g])] == pg[g]
        label[g] = rank[k[g]]
        assert label[g] == rank[pg[mul(iv[r], pg[g])] if odd else pg[g]]
        fibers[det(g)].add(label[g])
    assert len(fibers) == 4 and all(len(f) == 60 for f in fibers.values())
    assert len(set(sign.values())) == 240
    assert len({(sign[g], label[g]) for g in G}) == 240
    assert len({(det(g), label[g]) for g in G}) == 240
    p_table, q_table, det_table, p_lift, q_lift = {}, {}, {}, {}, {}
    full, sign_cases, bad_order, wrong_raw = {}, 0, 0, 0
    local_offset = {g: mul(iv[sign[g]], g) for g in G}
    minus = scale(-1, I)
    assert set(local_offset.values()) == {I, minus}
    # s_global([g],x) = (-1)^x s_local([g]). The g-coordinate cannot
    # see x. s_global differs from s_local at exactly half the cosets.
    global_s = {(q, x): (scale(-1, q) if x else q)
                for q in set(sign.values()) for x in (0, 1)}
    global_w = {(g, x): mul(iv[global_s[sign[g], x]], g)
                for g in G for x in (0, 1)}
    bit_table = {(x, y): x ^ y for x, y in product((0, 1), repeat=2)}
    latin(bit_table, 2)
    for a in G:
        for b in G:
            t = mul(b, iv[a])
            u = M[(label[b]-label[a]) % 60]
            h = lifts[pg[mul(iv[k[t]], u)]]
            d = mul(t, h)
            full[a, b] = d
            assert det(h) == 1 and det(d) == det(b)*pow(det(a), -1, 5) % 5
            assert label[d] == (label[b]-label[a]) % 60
            assert mul(mul(d, iv[h]), a) == b
            assert mul(mul(h, iv[d]), b) == a
            bad_order += mul(mul(d, a), iv[h]) != b
            wrong_raw += label[t] != label[d]
            # Dependence of each output on its two input coordinates only.
            # h projects to the identity at the determinant and bit sites.
            agree(p_table, pg[a], pg[b], pg[d])
            agree(p_lift, pg[a], pg[b], pg[h])
            agree(q_table, sign[a], sign[b], sign[d])
            agree(q_lift, sign[a], sign[b], h)
            agree(det_table, det(a), det(b), det(d))
            # The quotient by SL(2,5) uses F5*, and the next quotient
            # records its square class. Both remaining layers use division.
            assert pow(det(d), 2, 5) == pow(det(b)*det(a), 2, 5)
            link = mul(d, iv[h])
            rho = mul(mul(iv[sign[b]], link), sign[a])
            assert rho in (I, minus)
            assert mul(rho, local_offset[a]) == local_offset[b]
            for (x, y), z in bit_table.items():
                # Recompute with the nonlocal section instead of assuming
                # that the offset of either endpoint is locally available.
                gs_b, gs_a = global_s[sign[b], y], global_s[sign[a], x]
                rg = mul(mul(iv[gs_b], link), gs_a)
                assert rg == (scale(-1, rho) if z else rho)
                assert mul(rg, global_w[a, x]) == global_w[b, y]
                sign_cases += rg != rho
    for table, n in ((full, 480), (p_table, 120), (q_table, 240), (det_table, 4)):
        latin(table, n)
    # Latin maps on the bit factor and matrix factor give a Latin map on
    # their product. The nonlocal sign cancels between consecutive links.
    assert sign_cases == 2*len(full) and bad_order > 0 and wrong_raw > 0
    return {
        "scope": "GL(2,5) x C2, finite local difference and section identities only",
        "code_size": 2*len(G),
        "layer_orders": [2, 60, 2, 2, 2],
        "simple_layer_class_sizes": sizes,
        "involutions_lifting_to_order_four": len(invol),
        "matrix_pairs": len(full),
        "ordered_code_pairs": 4*len(full),
        "changed_link_signs": sign_cases,
        "control_wrong_factor_order_matrix_pairs": bad_order,
        "control_raw_difference_label_mismatches": wrong_raw,
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", type=Path)
    args = parser.parse_args()
    out = main()
    if args.check and json.loads(args.check.read_text(encoding="utf-8-sig")) != out:
        parser.error("Incorrect finite certificate")
    print(json.dumps(out, indent=2))
