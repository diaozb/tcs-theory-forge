"""Check the mixed-alphabet examples, phase correction and small congruences.

Only the Python standard library is used. The finite checks do not certify the general theorems.
"""
import itertools as it
import json
import math
from collections import Counter
from functools import lru_cache


def grid(moduli):
    return it.product(*(range(d) for d in moduli))


def add(u, v, moduli):
    return tuple((a+b) % d for a, b, d in zip(u, v, moduli, strict=True))


def reduce_unity(terms, n):
    """Coefficients modulo Phi_n(X). For n = 6,12,24,48 this is X^(2m) - X^m + 1."""
    assert n in (6, 12, 24, 48)
    m = n // 6
    co = [0] * n
    for exp, count in terms.items():
        co[exp % n] += count
    for k in reversed(range(2*m, n)):
        co[k-m] += co[k]
        co[k-2*m] -= co[k]
    return co[:2*m]


def gram_rank(amplitude, left, right, period, rank):
    """Check G^2 = (norm^2/rank) G directly for the smaller Gram matrix."""
    swapped = len(left) > len(right)
    if swapped:
        left, right = right, left
    rows = {a: {} for a in left}
    for (a, b), power in amplitude.items():
        if swapped:
            rows[b][a] = power
        else:
            rows[a][b] = power
    gram = {(i, j): Counter((a[k]-b[k]) % period for k in a.keys() & b.keys())
            for i, a in rows.items() for j, b in rows.items()}
    assert sum(gram[i, i][0] for i in rows) == len(amplitude)
    for i, j in it.product(rows, repeat=2):
        diff = Counter({e: -len(amplitude)*n for e, n in gram[i, j].items()})
        for k in rows:
            for a, ca in gram[i, k].items():
                for b, cb in gram[k, j].items():
                    diff[(a+b) % period] += rank*ca*cb
        assert not any(reduce_unity(diff, period))


def inspect(moduli, phase, expected_label, expected_singletons):
    """phase maps each support point to its exponent in mu_(2E)."""
    g = list(grid(moduli))
    dim, period = len(g), 2*math.lcm(*moduli)
    assert phase[(0,)*len(moduli)] == 0

    def character(freq, v):
        return sum(f*x*(period//d) for f, x, d in zip(freq, v, moduli, strict=True)) % period

    def polar(a, b):
        return (phase[add(a, b, moduli)] - phase[a] - phase[b]) % period

    labels = []
    for a in phase:
        for freq in g:
            powers = [(polar(a, b) - character(freq, b)) % period for b in phase]
            supported = not any(powers)
            assert supported == expected_label(a, freq)
            value = reduce_unity(Counter(powers), period)
            assert not any(value[1:]) and value[0] == (len(phase) if supported else 0)
            if supported:
                labels.append((a, freq))
    label_set = set(labels)
    assert len(label_set) == dim
    # Pauli product convention X_a Z_freq. The scalar exponent is phase[a].
    for (a, f), (b, t) in it.product(labels, repeat=2):
        u = add(a, b, moduli)
        assert (u, add(f, t, moduli)) in label_set
        assert character(f, b) == character(t, a) == polar(a, b)
        assert (phase[a] + phase[b] + character(f, b) - phase[u]) % period == 0

    indices = tuple(range(len(moduli)))
    result = []
    for s in range(1 << len(indices)):
        A = tuple(i for i in indices if s >> i & 1)
        B = tuple(i for i in indices if i not in A)
        def proj(a, mask):
            return tuple(a[i] for i in mask)
        def supported(a, mask):
            return not any(proj(a, mask))
        def projections(mask):
            return {(proj(a, mask), proj(f, mask)) for a, f in labels}
        # Count labels with support in A, then the two support kernels and cross characters.
        cnt = sum(supported(a, B) and supported(f, B) for a, f in labels)
        d = math.prod(moduli[i] for i in A)
        assert d % cnt == 0
        r = d // cnt
        D1, D2 = ([a for a in phase if supported(a, mask)] for mask in (B, A))
        blocks, remainder = divmod(len(phase), len(D1)*len(D2))
        assert remainder == 0
        chars = {tuple(polar(a, b) for b in D2) for a in D1}
        assert blocks*len(chars) == r
        assert len(projections(A))*len(projections(B)) == r*r*dim
        amps = {(proj(a, A), proj(a, B)): p for a, p in phase.items()}
        assert len(amps) == len(phase)
        gram_rank(amps, {a for a, b in amps}, {b for a, b in amps}, period, r)
        result.append([s, cnt, blocks, len(chars), r])
    assert [result[1 << i][-1] for i in indices] == expected_singletons
    return {"moduli": moduli, "phase_period": period, "support": len(phase),
            "fourier_support": len(labels), "labels_without_kernel_aliasing": len(label_set),
            "columns": ["cut_mask", "supported_Paulis", "unphased_rank", "cross_factor", "rank"],
            "cuts": result}


def four_square(characters):
    a, b, c, d = characters
    M = [(a, -b, -c, -d), (b, a, -d, c), (c, d, a, -b), (d, -c, b, a)]
    norm = a*a+b*b+c*c+d*d
    assert all(sum(x*y for x, y in zip(u, v)) == norm*(i == j)
               for i, u in enumerate(zip(*M)) for j, v in enumerate(zip(*M)))
    return M


def certificate():
    q1 = {(2*a, b, 3*((a+b) % 2)): (6*a*a+12*a*b) % 48 for a, b in grid([4, 4])}
    q3 = {(a, b, c): (a*a+6*a*b+4*a*c) % 12 for a, b, c in grid([6, 2, 3])}
    example1 = inspect([8, 4, 6], q1, lambda x, f:
        (f[0]+2*f[2]-x[0]//2-x[1]) % 4 == (f[1]+2*f[2]-x[0]//2) % 4 == 0, [4, 4, 2])
    assert [example1["cuts"][1 << i][2] for i in range(3)] == [2, 2, 2]
    example3 = inspect([6, 2, 3], q3, lambda x, f:
        f == ((x[0]+3*x[1]+2*x[2]) % 6, x[0] % 2, x[0] % 3), [6, 2, 3])

    anti = four_square([1, 2, 3, 3])
    mat = four_square([1, 1, 1, 0])
    sign = Counter()
    for x in grid([4]*4):
        y = [sum(v*w for v, w in zip(row, x)) % 4 for row in mat]
        eta = (sum(v*v for v in x)+sum(v*v for v in y)) % 8
        assert eta == 4*(sum(x) % 2)
        sign[eta] += 1
    assert sign == {0: 128, 4: 128}

    # The mod-four Gauss sum is only used when 4 divides N.
    gauss = []
    for unit in (1, -1):
        c = Counter(unit*(a*a+b*b) % 4 for a, b in grid([2, 2]))
        gauss.append([c[0]-c[2], c[1]-c[3]])
    assert gauss == [[0, 2], [0, -2]]

    table = {}
    for n, expected in zip(range(2, 7), [1, 2, 4, 1, 2]):
        one = next((a for a in range(n) if (a*a+1) % n == 0), None)
        two = next(((a, b) for a, b in grid([n]*2) if (a*a+b*b+1) % n == 0), None)
        k = 1 if one is not None else 2 if two is not None else 4
        assert k == expected
        row = {"one_square": one, "two_squares": two, "kappa_conjugation": k}
        if n % 2 == 0:
            assert not any(2*a % n == 1 for a in range(n))
            v2 = (n & -n).bit_length()-1
            parity = []
            for diag in [True, False]:
                eps = []
                for alpha in range(v2):
                    def test(x, y):
                        a, b = (x, y) if diag else (y, x)
                        return not (a % 2**alpha or b % 2**alpha) and (a*x+b*y) % 2**(alpha+1)
                    eps.append(int(any(test(x, y) for x, y in grid([2**v2]*2))))
                parity.append(eps)
            assert parity[0][0] == 1 and not any(parity[1])
            row["eps_I2_and_hyperbolic"] = parity
            row["gauss_mod4_I2_and_negative_I2"] = gauss if n % 4 == 0 else "not applicable"
        table[n] = row
    return {"mixed_8_4_6": example1, "quaternion_N24": anti, "correction_mod4_sign_exponents": dict(sign),
            "mixed_6_2_3": example3, "small_congruences": table, "arithmetic": "exact integer and cyclotomic"}


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without disabling assertions.")
    print(json.dumps(certificate(), indent=2))
