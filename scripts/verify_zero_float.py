"""Exact zero-float verifier for Smith (2015/2017) EZ-invariance conjecture.

Uses only Python integers and standard library modules (zero float operations).
"""
from __future__ import annotations

import hashlib
import itertools
import json
import math
from pathlib import Path


def std(seq: tuple[int, ...]) -> tuple[int, ...]:
    vals = sorted(set(seq))
    rk = {v: i + 1 for i, v in enumerate(vals)}
    return tuple(rk[v] for v in seq)


def dsum(a: tuple[int, ...], b: tuple[int, ...]) -> tuple[int, ...]:
    na = len(a)
    return a + tuple(x + na for x in b)


def dpow(a: tuple[int, ...], k: int) -> tuple[int, ...]:
    r: tuple[int, ...] = ()
    for _ in range(k):
        r = dsum(r, a)
    return r


def is_indecomp(p: tuple[int, ...]) -> bool:
    n = len(p)
    if n == 0:
        return False
    mx = 0
    for i in range(n - 1):
        if p[i] > mx:
            mx = p[i]
        if mx == i + 1:
            return False
    return True


def adjacencies(p: tuple[int, ...]) -> list[tuple[int, int]]:
    """Maximal contiguous runs of consecutively valued increasing or decreasing letters."""
    n = len(p)
    if n == 0:
        return []
    out: list[tuple[int, int]] = []
    i = 0
    while i < n:
        if i + 1 < n and abs(p[i + 1] - p[i]) == 1:
            d = p[i + 1] - p[i]
            j = i + 1
            while j + 1 < n and p[j + 1] - p[j] == d:
                j += 1
            out.append((i, j))
            i = j + 1
        else:
            out.append((i, i))
            i += 1
    return out


def e_hat_masks(sigma: tuple[int, ...], pi: tuple[int, ...]) -> list[int]:
    """Bitmasks of rightmost representatives in E_hat^{sigma, pi}."""
    k, n = len(sigma), len(pi)
    if k > n:
        return []
    adj = adjacencies(pi)
    pos_to_adj = [0] * n
    for ai, (l, r) in enumerate(adj):
        for pos in range(l, r + 1):
            pos_to_adj[pos] = ai
    classes: dict[tuple[int, ...], tuple[int, ...]] = {}
    for idxs in itertools.combinations(range(n), k):
        if std(tuple(pi[i] for i in idxs)) == sigma:
            cnt = [0] * len(adj)
            for i in idxs:
                cnt[pos_to_adj[i]] += 1
            key = tuple(cnt)
            if key not in classes or idxs > classes[key]:
                classes[key] = idxs
    return sorted({sum(1 << i for i in idxs) for idxs in classes.values()})


def ez_brute_covering(masks: list[int], n: int) -> int:
    """Direct definition: sum_{S subset masks, union S = [n]} (-1)^|S|."""
    full = (1 << n) - 1
    total = 0
    m = len(masks)
    for bits in range(1 << m):
        u = 0
        cnt = 0
        x = bits
        idx = 0
        while x:
            if x & 1:
                u |= masks[idx]
                cnt += 1
            x >>= 1
            idx += 1
        if u == full:
            total += -1 if (cnt & 1) else 1
    return total


def ez_hitting_dual(masks: list[int], n: int) -> int:
    """Hitting-set dual: sum_{z subset [n], forall A in masks: z & A != 0} (-1)^|z|."""
    if n == 0:
        return 1 if not masks else 0
    full = (1 << n) - 1
    if any(m == 0 for m in masks):
        return 0
    if not masks:
        return 0
    u = 0
    for m in masks:
        u |= m
    if u != full:
        return 0
    ms = sorted(set(masks), key=lambda x: x.bit_count())
    minimal: list[int] = []
    for m in ms:
        if not any((k & m) == k for k in minimal):
            minimal.append(m)
    size = 1 << n
    bad = bytearray(size)
    for m in minimal:
        bad[full ^ m] = 1
    for b in range(n):
        bit = 1 << b
        for s in range(size - 1, -1, -1):
            if bad[s] and (s & bit):
                bad[s ^ bit] = 1
    total = 0
    for z in range(size):
        if not bad[z]:
            total += -1 if (z.bit_count() & 1) else 1
    return total


def ez(sigma: tuple[int, ...], pi: tuple[int, ...]) -> int:
    if len(sigma) == 0 or len(sigma) > len(pi):
        return 0
    return ez_hitting_dual(e_hat_masks(sigma, pi), len(pi))


def ne_count(sigma: tuple[int, ...], pi: tuple[int, ...]) -> int:
    k, n = len(sigma), len(pi)
    if k > n:
        return 0
    tails: set[int] = set()
    for l, r in adjacencies(pi):
        for pos in range(l + 1, r + 1):
            tails.add(pos)
    cnt = 0
    for idxs in itertools.combinations(range(n), k):
        if tails.issubset(idxs) and std(tuple(pi[i] for i in idxs)) == sigma:
            cnt += 1
    return cnt


def mobius_direct(sigma: tuple[int, ...], pi: tuple[int, ...]) -> int:
    cache: dict[tuple[int, ...], int] = {}
    k0 = len(sigma)

    def has_pat(p: tuple[int, ...]) -> bool:
        return any(
            std(tuple(p[i] for i in idxs)) == sigma
            for idxs in itertools.combinations(range(len(p)), k0)
        )

    def rec(p: tuple[int, ...]) -> int:
        if p == sigma:
            return 1
        if p in cache:
            return cache[p]
        n = len(p)
        below: set[tuple[int, ...]] = set()
        for r in range(k0, n):
            for idxs in itertools.combinations(range(n), r):
                q = std(tuple(p[i] for i in idxs))
                if q in below:
                    continue
                if r == k0:
                    if q == sigma:
                        below.add(q)
                elif has_pat(q):
                    below.add(q)
        val = -sum(rec(q) for q in below)
        cache[p] = val
        return val

    return rec(pi)


def b_mn(m: int, n: int) -> int:
    if m < 1 or m > n:
        return 0
    return ((-1) ** (n - m + 1)) * math.comb(n - 1, m - 1)


def e_mn(m: int, n: int, e: int) -> int:
    if m < 1 or m > n:
        return 0
    return sum((e ** k) * b_mn(m, n - k) for k in range(n - m + 1))


def s_mn(m: int, n: int, e_l: int, e_r: int) -> int:
    if m < 1 or m > n:
        return 0
    return sum(
        (e_l ** k) * (e_r ** r) * b_mn(m, n - k - r)
        for k in range(n - m + 1)
        for r in range(n - m - k + 1)
    )


def poly_mul(a: list[int], b: list[int], deg_cap: int) -> list[int]:
    out = [0] * (deg_cap + 1)
    for i, ai in enumerate(a):
        if i > deg_cap or ai == 0:
            continue
        for j, bj in enumerate(b):
            if i + j > deg_cap:
                break
            out[i + j] += ai * bj
    return out


def verify_all() -> dict:
    # 1. Hitting-set duality vs brute-force covering sum
    duality_tests = 0
    for n in range(0, 5):
        universe = list(range(1, 1 << n))
        cases: list[list[int]] = [[], [0], [(1 << n) - 1]]
        if n <= 3:
            for r in range(1, min(len(universe), 4) + 1):
                for fam in itertools.combinations(universe, r):
                    cases.append(list(fam))
        else:
            cases.extend([[1, 2, 4, 8], [3, 6, 12, 9], [7, 14, 13, 11], [1, 3, 7, 15]])
        for fam in cases:
            lhs = ez_brute_covering(fam, n)
            rhs = ez_hitting_dual(fam, n)
            assert lhs == rhs, f"duality failed n={n} fam={fam}: {lhs} != {rhs}"
            duality_tests += 1

    # 2. Verify Smith's Theorem thm:main on representative intervals
    smith_main_checks = []
    for s, p in [
        ((1, 2), (2, 4, 1, 3)),
        ((2, 1), (2, 4, 1, 3)),
        ((1, 3, 2), (4, 1, 3, 2, 6, 5)),
        ((2, 1), (2, 3, 1)),
        ((1, 2), (2, 4, 1, 3, 6, 8, 5, 7)),
        ((2, 1, 4, 3), (2, 1, 4, 3, 6, 5)),
    ]:
        mu = mobius_direct(s, p)
        k0, n0 = len(s), len(p)
        below: set[tuple[int, ...]] = {s}
        for r in range(k0 + 1, n0):
            for idxs in itertools.combinations(range(n0), r):
                q = std(tuple(p[i] for i in idxs))
                if q in below:
                    continue
                if any(
                    std(tuple(q[j] for j in jdx)) == s
                    for jdx in itertools.combinations(range(r), k0)
                ):
                    below.add(q)
        rhs = ((-1) ** (n0 - k0)) * ne_count(s, p) + sum(
            mobius_direct(s, t) * ez(t, p) for t in below
        )
        assert mu == rhs, f"Smith thm:main failed for ({s},{p}): {mu} != {rhs}"
        smith_main_checks.append({"sigma": list(s), "pi": list(p), "mu": mu, "ez": ez(s, p)})

    # 3. Verify base formula B_{m,n} = EZ(lam^m, lam^n)
    base_checks = 0
    for n in range(1, 8):
        for m in range(1, n + 1):
            val = ez(dpow((2, 1), m), dpow((2, 1), n))
            assert val == b_mn(m, n), f"B_mn failed for (2,1) m={m} n={n}"
            base_checks += 1
    for lam in [(2, 3, 1), (3, 1, 2), (3, 2, 1), (2, 4, 1, 3), (3, 1, 4, 2)]:
        nmax = 15 // len(lam)
        for n in range(1, nmax + 1):
            for m in range(1, n + 1):
                val = ez(dpow(lam, m), dpow(lam, n))
                assert val == b_mn(m, n), f"B_mn failed for {lam} m={m} n={n}"
                base_checks += 1

    # 4. Exhaustive verification of Left-prepend and Right-append master identities
    indec = [
        p
        for k in range(1, 5)
        for p in itertools.permutations(range(1, k + 1))
        if is_indecomp(p)
    ]
    left_checks = 0
    right_checks = 0
    zero_e_pairs = 0
    nonzero_e_pairs = 0
    covering_zero_e_pairs = []
    for lam in indec:
        if len(lam) < 2:
            continue
        for alpha in indec:
            if alpha == lam:
                continue
            e = ez(alpha, lam)
            if e == 0:
                zero_e_pairs += 1
                ms = e_hat_masks(alpha, lam)
                u = 0
                for mk in ms:
                    u |= mk
                if ms and u == (1 << len(lam)) - 1:
                    covering_zero_e_pairs.append(
                        {"alpha": list(alpha), "lam": list(lam), "ehat_size": len(ms)}
                    )
            else:
                nonzero_e_pairs += 1
            for n in range(1, 5):
                if len(alpha) + n * len(lam) > 13:
                    continue
                for m in range(1, n + 1):
                    lhs_l = ez(dsum(alpha, dpow(lam, m)), dsum(alpha, dpow(lam, n)))
                    lhs_r = ez(dsum(dpow(lam, m), alpha), dsum(dpow(lam, n), alpha))
                    rhs = e_mn(m, n, e)
                    assert lhs_l == rhs, f"LEFT fail a={alpha} l={lam} e={e} m={m} n={n}: {lhs_l} != {rhs}"
                    assert lhs_r == rhs, f"RIGHT fail a={alpha} l={lam} e={e} m={m} n={n}: {lhs_r} != {rhs}"
                    left_checks += 1
                    right_checks += 1

    # 5. Edge cases: lam = (1,) with indecomp alpha != (1,), m = 0, and alpha == lam
    lam1_checks = 0
    for alpha in indec:
        if alpha == (1,):
            continue
        assert ez(alpha, (1,)) == 0
        for n in range(1, 6):
            for m in range(1, n + 1):
                lhs = ez(dsum(alpha, dpow((1,), m)), dsum(alpha, dpow((1,), n)))
                rhs = ez(dpow((1,), m), dpow((1,), n))
                expected = -1 if m == n else 0
                assert lhs == rhs == expected
                lam1_checks += 1

    m0_checks = 0
    for lam in [(2, 1), (2, 3, 1), (2, 4, 1, 3)]:
        for alpha in [(1,), (2, 1), (2, 3, 1)]:
            if alpha == lam:
                continue
            e = ez(alpha, lam)
            for n in range(1, 4):
                if len(alpha) + n * len(lam) <= 14:
                    lhs = ez(alpha, dsum(alpha, dpow(lam, n)))
                    assert lhs == -(e ** n), f"m=0 fail a={alpha} l={lam} n={n}: {lhs} != {-(e**n)}"
                    m0_checks += 1

    alpha_eq_lam_checks = 0
    for lam in [(2, 1), (2, 3, 1), (2, 4, 1, 3)]:
        assert ez(lam, lam) == -1
        for n in range(1, 4):
            if (n + 1) * len(lam) <= 14:
                for m in range(1, n + 1):
                    lhs = ez(dpow(lam, m + 1), dpow(lam, n + 1))
                    rhs = e_mn(m, n, -1)
                    assert lhs == rhs == b_mn(m + 1, n + 1)
                    alpha_eq_lam_checks += 1

    # 6. Genuine |e| = 2 indecomposable witness and decomposable non-example
    e2_alpha, e2_lam = (2, 1), (4, 2, 6, 1, 5, 3)
    assert is_indecomp(e2_alpha) and is_indecomp(e2_lam)
    e2_val = ez(e2_alpha, e2_lam)
    assert e2_val == 2
    e2_lhs = ez(dsum(e2_alpha, e2_lam), dsum(e2_alpha, dpow(e2_lam, 2)))
    e2_rhs = e_mn(1, 2, 2)
    assert e2_lhs == e2_rhs == -1
    e2_lhs_r = ez(dsum(e2_lam, e2_alpha), dsum(dpow(e2_lam, 2), e2_alpha))
    assert e2_lhs_r == -1

    decomp_a, decomp_l = (1, 2), (3, 5, 1, 6, 2, 4)
    assert not is_indecomp(decomp_a) and is_indecomp(decomp_l)
    assert ez(decomp_a, decomp_l) == 2
    decomp_lhs = ez(dsum(decomp_a, decomp_l), dsum(decomp_a, dpow(decomp_l, 2)))
    assert decomp_lhs == 0 and decomp_lhs != e_mn(1, 2, 2)

    # 7. Two-sided sandwich master identity
    sandwich_checks = 0
    sand_cases = [
        ((2, 1), (2, 4, 1, 3), (2, 1)),
        ((2, 1), (2, 4, 1, 3), (1,)),
        ((1,), (2, 4, 1, 3), (2, 1)),
        ((1,), (2, 4, 1, 3), (1,)),
        ((1,), (2, 3, 1), (1,)),
        ((1,), (2, 4, 1, 3), (3, 1, 4, 2)),
        ((2, 3, 1), (2, 1), (2, 3, 1)),
        ((1,), (3, 1, 4, 2), (1,)),
        ((2, 1), (4, 2, 6, 1, 5, 3), (2, 1)),
    ]
    for a, l, b in sand_cases:
        e_l, e_r = ez(a, l), ez(b, l)
        for n in range(1, 4):
            if len(a) + n * len(l) + len(b) > 16:
                continue
            for m in range(1, n + 1):
                lhs = ez(
                    dsum(dsum(a, dpow(l, m)), b),
                    dsum(dsum(a, dpow(l, n)), b),
                )
                rhs = s_mn(m, n, e_l, e_r)
                assert lhs == rhs, f"SAND fail {a},{l},{b} m={m} n={n}: {lhs} != {rhs}"
                sandwich_checks += 1

    # 8. Exact Pascal recurrence and OGF coefficient identities over Z
    ogf_checks = 0
    deg_cap = 20
    for m in range(1, 6):
        one_plus_t_m = [math.comb(m, j) for j in range(m + 1)]
        for e_l in range(-3, 4):
            series = [e_mn(m, n, e_l) for n in range(deg_cap + 1)]
            for n in range(m + 1, deg_cap + 1):
                assert series[n] == e_l * series[n - 1] + b_mn(m, n)
            denom = poly_mul([1, -e_l], one_plus_t_m, deg_cap)
            prod = poly_mul(denom, series, deg_cap)
            target = [0] * (deg_cap + 1)
            target[m] = -1
            assert prod == target
            ogf_checks += 1
            for e_r in range(-2, 3):
                s_series = [s_mn(m, n, e_l, e_r) for n in range(deg_cap + 1)]
                denom2 = poly_mul(denom, [1, -e_r], deg_cap)
                prod2 = poly_mul(denom2, s_series, deg_cap)
                assert prod2 == target
                ogf_checks += 1

    # 9. Exact covering-zero-e pair count for len(lam) <= 5
    indec5 = [
        p
        for k in range(1, 6)
        for p in itertools.permutations(range(1, k + 1))
        if is_indecomp(p)
    ]
    covering_zero_5 = []
    for lam in indec5:
        if len(lam) < 3:
            continue
        full = (1 << len(lam)) - 1
        for alpha in indec5:
            if len(alpha) >= len(lam) or len(alpha) < 2:
                continue
            ms = e_hat_masks(alpha, lam)
            if not ms:
                continue
            u = 0
            for mk in ms:
                u |= mk
            if u == full and ez_hitting_dual(ms, len(lam)) == 0:
                covering_zero_5.append(
                    {"alpha": list(alpha), "lam": list(lam), "ehat_size": len(ms)}
                )

    cert = {
        "duality_tests": duality_tests,
        "smith_main_checks": smith_main_checks,
        "base_checks": base_checks,
        "left_checks": left_checks,
        "right_checks": right_checks,
        "zero_e_pairs_len_le_4": zero_e_pairs,
        "nonzero_e_pairs_len_le_4": nonzero_e_pairs,
        "covering_zero_e_len_le_4": covering_zero_e_pairs,
        "covering_zero_e_len_le_5_count": len(covering_zero_5),
        "covering_zero_e_len_le_5_first5": covering_zero_5[:5],
        "lam1_checks": lam1_checks,
        "m0_checks": m0_checks,
        "alpha_eq_lam_checks": alpha_eq_lam_checks,
        "e2_indecomp_witness": {
            "alpha": list(e2_alpha),
            "lam": list(e2_lam),
            "e": e2_val,
            "m": 1,
            "n": 2,
            "lhs_left": e2_lhs,
            "lhs_right": e2_lhs_r,
            "rhs": e2_rhs,
        },
        "e2_decomp_nonexample": {
            "alpha": list(decomp_a),
            "lam": list(decomp_l),
            "e": 2,
            "m": 1,
            "n": 2,
            "lhs": decomp_lhs,
            "formula_rhs": e_mn(1, 2, 2),
        },
        "sandwich_checks": sandwich_checks,
        "ogf_checks": ogf_checks,
    }
    return cert


def main() -> None:
    cert = verify_all()
    out_dir = Path(__file__).resolve().parent.parent.joinpath("certs")
    out_dir.mkdir(parents=True, exist_ok=True)
    out_path = out_dir.joinpath("verification_cert.json")
    payload = json.dumps(cert, indent=2, sort_keys=True) + "\n"
    out_path.write_text(payload, encoding="utf-8", newline="\n")
    digest = hashlib.sha256(payload.encode("utf-8")).hexdigest()
    print(f"VERIFIED OK | sha256={digest}")
    print(
        f"duality={cert['duality_tests']} base={cert['base_checks']} "
        f"left={cert['left_checks']} right={cert['right_checks']} "
        f"sandwich={cert['sandwich_checks']} lam1={cert['lam1_checks']} "
        f"m0={cert['m0_checks']} eq={cert['alpha_eq_lam_checks']} "
        f"ogf={cert['ogf_checks']} cov5={cert['covering_zero_e_len_le_5_count']}"
    )


if __name__ == "__main__":
    main()
