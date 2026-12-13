"""Build or check exact tables from the 16-variable code in the linked draft.

Run alongside check_neighbors.py. This script checks all masks and the
particular pivot sequence, independently of the workbench's elimination.
By default it verifies the saved tables. --write regenerates the local CSVs.
"""
import argparse
import csv
import hashlib
import io
from itertools import combinations
from pathlib import Path
import re
from runpy import run_path

ROOT = Path(__file__).resolve().parent
code = run_path(str(ROOT/"check_neighbors.py"))
NAMES, LAM, BASIS, U, beta, dot = [code[k] for k in ("NAMES", "LAM", "BASIS", "U", "beta", "dot")]
CERT = ((8, 0, 12), (0, 12, 0), (0, 0, 0), (16, 0),
        (0, 0, 0), (0, 0, 0), (16, 0, 0), (20, 0), (12, 0),
        (0, 0), (0, 0), (24, 0), (24, 0), (0, 0), (0, 0), (16, 0))
STEPS = [(8, [34, 24, 46, 23, 26]), (16, [26, 16, 35, 23, 25, 56, 13, 12]),
         (1, [12, 36, 16, 13, 26, 14, 24]), (4, [12, 35, 26, 23]), (2, [56, 23, 25])]


def proof_check(path):
    h = (ROOT/"related_proof.sha256").read_text(encoding="ascii").strip()
    assert hashlib.sha256(path.read_bytes()).hexdigest() == h
    doc = path.read_text(encoding="utf8")
    block = doc.split("验证行掩码 |\n", 1)[1].splitlines()[1:17]
    assert len(block) == 16
    for i, line in enumerate(block):
        parts = [p.strip() for p in line.split("|")]
        assert re.sub("[^a-z0-9]", "", parts[1]) == NAMES[i] and int(parts[2]) == LAM[i]
        assert tuple(map(int, re.findall("[0-9]+", parts[3]))) == BASIS[i]
        assert tuple(map(int, re.findall("[0-9]+", parts[4]))) == CERT[i]
    cross = tuple(int(v) for line in doc.splitlines() if line.startswith(r"| \(c_{ij}")
                  for v in re.findall("[0-9]+", line))
    assert cross == code["CROSS"]
    assert "(s_1,s_2,s_3,s_4,s_5,s_6)=(0,0,0,2,0,0)" in doc
    assert r"i=x_1,\ v\in\{42,58\}" in doc
    for b, pivots in STEPS:
        assert r"\(" + ",".join(map(str, pivots)) + r"\)" in doc


def masks():
    yield ["bit", "name", "lambda", "basis", "R", "kernel_order"]
    for i, b in enumerate(BASIS):
        r = [sum(dot(LAM[i], beta(u, 1 << j)) << j for j in range(6)) for u in b]
        assert tuple(r) == CERT[i]
        for u, mask in zip(b, r):
            for w in range(64):
                assert dot(LAM[i], beta(u, w)) == dot(mask, w) == dot(LAM[i], beta(w, u))
        yield [i, NAMES[i], LAM[i], " ".join(map(str, b)), " ".join(map(str, r)), 16*len(U[i])]


def triples():
    yield ["vector", "mask", "names", "centers_xor", "exception"]
    count = 0
    for v in range(1, 64):
        idx = [i for i, space in enumerate(U) if v in space]
        if len(idx) < 2:
            continue
        assert len(idx) == 3
        a, b, c = idx
        assert LAM[a] ^ LAM[b] ^ LAM[c] == 0
        count += 1
        yield [v, sum(1 << i for i in idx), " ".join(NAMES[i] for i in idx), 0, int(v == 42)]
    assert count == 18


def subset_table():
    # U_i uses a 64-bit mask. The central orthogonal space uses 32 bits.
    v0 = [sum(1 << v for v in space) for space in U]
    z0 = [sum(1 << z for z in range(32) if dot(lam, z) == 0) for lam in LAM]
    vm, zm = [(1 << 64)-1], [(1 << 32)-1]
    f, h = code["profile"](code["original"])
    yield ["subset_mask", "mu", "r", "anomaly", "intersection_size", "f", "h"]
    for s in range(1 << 16):
        if s:
            low = s & -s
            i = low.bit_length()-1
            vm.append(vm[s ^ low] & v0[i])
            zm.append(zm[s ^ low] & z0[i])
        a, b = vm[s].bit_count(), zm[s].bit_count()
        assert a and b and not (a & (a-1) or b & (b-1))
        mu = a.bit_length()-1
        r = 5 - (b.bit_length()-1)
        extra = int(s == (1 | 128 | 32768))
        assert 6 - mu + r + extra == f[s]
        yield [s, mu, r, extra, 1 << (11-f[s]), f[s], h[s]]


def elimination():
    # Each row is a 75-bit word with column (central index, wedge index).
    loc = {(1 << k, 10*(i+1)+j+1): 15*k+l for k in range(5)
           for l, (i, j) in enumerate(combinations(range(6), 2))}
    rows = {}
    for i, basis in enumerate(BASIS):
        for u, v in combinations(basis, 2):
            coeff = 0
            for (central, pair), offset in loc.items():
                p, q = divmod(pair, 10)
                if not (LAM[i] & central):
                    continue
                value = ((u >> (p-1)) & (v >> (q-1))) ^ ((u >> (q-1)) & (v >> (p-1)))
                coeff |= (value & 1) << offset
            rows[i, u, v] = coeff, dot(LAM[i], beta(u, v))
    assert len(rows) == 28
    # Verify augmented rank and the support of the unique relation.
    basis = {}
    dependence = []
    keys = list(rows)
    for k, (r, rhs) in enumerate(rows.values()):
        tag = 1 << k
        while r:
            pivot = r.bit_length()
            if pivot not in basis:
                basis[pivot] = r, rhs, tag
                break
            b, val, bits = basis[pivot]
            r, rhs, tag = r ^ b, rhs ^ val, tag ^ bits
        if r == 0:
            dependence.append((rhs, tag))
    assert len(basis) == 27 and len(dependence) == 1
    value, bits = dependence[0]
    assert value == 1 and {key[0] for k, key in enumerate(keys) if bits >> k & 1} == set(range(16))
    # Remove d. Every named pivot should then meet exactly one remaining row.
    kept = {k: r for k, (r, _) in rows.items() if k[0] != 15}
    yield ["step", "central_bit", "wedge", "label", "u", "v", "rows_left"]
    step = 0
    for bit, pairs in STEPS:
        for pair in pairs:
            pivot = 1 << loc[bit, pair]
            hits = [k for k, r in kept.items() if r & pivot]
            assert len(hits) == 1, (bit, pair, hits)
            key, = hits
            del kept[key]
            step += 1
            i, u, v = key
            yield [step, bit, pair, NAMES[i], u, v, len(kept)]
    assert not kept and step == 27


def main():
    if not __debug__:
        raise RuntimeError("Use Python without -O")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="Regenerate the four CSVs in this directory")
    parser.add_argument("--proof", type=Path)
    args = parser.parse_args()
    if args.proof:
        proof_check(args.proof)
    code["verify_normal"]()
    for name, fn in (("kernels", masks), ("triples", triples),
                     ("subsets", subset_table), ("elimination", elimination)):
        fp = ROOT/(name+".csv")
        s = io.StringIO()
        csv.writer(s, lineterminator="\n").writerows(fn())
        data = s.getvalue().encode("utf-8")
        if args.write:
            fp.write_bytes(data)
        assert fp.read_bytes() == data
        print(fp.name, data.count(b"\n")-1, hashlib.sha256(data).hexdigest())


if __name__ == "__main__":
    main()
