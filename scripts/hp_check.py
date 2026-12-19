"""Independent 60-digit mpmath numerical cross-check of the OGF rational identities.

NOTE: This script is a high-precision numerical cross-check only; exact proofs
are analytic (paper/main.tex), exact finite checks live in verify_zero_float.py,
and algebraic identities are machine-checked in Lean 4.36.0 (lean/SmithEZ.lean).
"""
from __future__ import annotations

import math
import mpmath as mp


def b_mn(m: int, n: int) -> int:
    if m < 1 or m > n:
        return 0
    return ((-1) ** (n - m + 1)) * math.comb(n - 1, m - 1)


def s_mn(m: int, n: int, e_l: int, e_r: int) -> int:
    if m < 1 or m > n:
        return 0
    return sum(
        (e_l ** k) * (e_r ** r) * b_mn(m, n - k - r)
        for k in range(n - m + 1)
        for r in range(n - m - k + 1)
    )


def main() -> None:
    mp.mp.dps = 60
    t = mp.mpf(1) / mp.mpf(10)
    max_err = mp.mpf(0)
    checks = 0
    for m in range(1, 5):
        for e_l in (-2, -1, 0, 1, 2, 3):
            for e_r in (-2, -1, 0, 1, 2):
                psum = mp.fsum(mp.mpf(s_mn(m, n, e_l, e_r)) * (t ** n) for n in range(m, 121))
                exact_val = -(t ** m) / ((1 - e_l * t) * (1 - e_r * t) * ((1 + t) ** m))
                err = abs(psum - exact_val)
                if err > max_err:
                    max_err = err
                checks += 1
    assert max_err < mp.mpf("1e-50"), f"max_err too large: {max_err}"
    print(f"HP_CHECK OK (60 dps, err < 1e-50): checks={checks}, max_err={mp.nstr(max_err, 6)}")


if __name__ == "__main__":
    main()
