"""Pytest suite for Smith (2015/2017) EZ-invariance verification."""
from __future__ import annotations

import ast
import math
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))

import verify_zero_float as vf  # noqa: E402


def test_verify_zero_float_ast_pure() -> None:
    src = (ROOT / "scripts" / "verify_zero_float.py").read_text(encoding="utf-8")
    tree = ast.parse(src)
    float_calls = 0
    float_consts = 0
    div_ops = 0
    for node in ast.walk(tree):
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "float":
            float_calls += 1
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            float_consts += 1
        if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            div_ops += 1
    assert (float_calls, float_consts, div_ops) == (0, 0, 0)


def test_hitting_set_duality_edge_cases() -> None:
    assert vf.ez_brute_covering([], 0) == 1 == vf.ez_hitting_dual([], 0)
    assert vf.ez_brute_covering([0], 3) == 0 == vf.ez_hitting_dual([0], 3)
    assert vf.ez_brute_covering([], 3) == 0 == vf.ez_hitting_dual([], 3)
    assert vf.ez_brute_covering([7], 3) == -1 == vf.ez_hitting_dual([7], 3)
    ms = vf.e_hat_masks((2, 1), (2, 4, 1, 3))
    assert vf.ez_brute_covering(ms, 4) == 0 == vf.ez_hitting_dual(ms, 4)


def test_no_boundary_adjacency_lemma() -> None:
    for a_len in range(1, 5):
        for b_len in range(1, 5):
            a = tuple(range(a_len, 0, -1)) if a_len <= 2 else (2, 3, 1) if a_len == 3 else (2, 4, 1, 3)
            b = tuple(range(b_len, 0, -1)) if b_len <= 2 else (3, 1, 2) if b_len == 3 else (3, 1, 4, 2)
            assert vf.is_indecomp(a) and vf.is_indecomp(b)
            ab = vf.dsum(a, b)
            adj_ab = vf.adjacencies(ab)
            adj_a = vf.adjacencies(a)
            adj_b = [(l + len(a), r + len(a)) for l, r in vf.adjacencies(b)]
            if a == (1,) and b == (1,):
                assert adj_ab == [(0, 1)]
            else:
                assert adj_ab == adj_a + adj_b


def test_base_binom_formula() -> None:
    for n in range(1, 7):
        for m in range(1, n + 1):
            assert vf.ez(vf.dpow((2, 1), m), vf.dpow((2, 1), n)) == vf.b_mn(m, n)


def test_smith_conjecture_zero_e_covering() -> None:
    for alpha, lam in [((2, 1), (2, 4, 1, 3)), ((2, 1), (3, 1, 4, 2)), ((2, 3, 1), (2, 4, 5, 1, 3))]:
        assert vf.ez(alpha, lam) == 0
        for m, n in [(1, 1), (1, 2), (2, 2)]:
            if len(alpha) + n * len(lam) <= 14:
                lhs = vf.ez(vf.dsum(alpha, vf.dpow(lam, m)), vf.dsum(alpha, vf.dpow(lam, n)))
                rhs = vf.ez(vf.dpow(lam, m), vf.dpow(lam, n))
                assert lhs == rhs == vf.b_mn(m, n)


def test_sharpness_iff_e_zero() -> None:
    for m in range(1, 6):
        for e in range(-4, 5):
            val = vf.e_mn(m, m + 1, e)
            assert val == m - e
            assert (val == vf.b_mn(m, m + 1)) == (e == 0)


def test_e2_indecomp_and_decomp_contrast() -> None:
    assert vf.ez((2, 1), (4, 2, 6, 1, 5, 3)) == 2
    assert vf.ez(vf.dsum((2, 1), (4, 2, 6, 1, 5, 3)), vf.dsum((2, 1), vf.dpow((4, 2, 6, 1, 5, 3), 2))) == -1
    assert vf.ez((1, 2), (3, 5, 1, 6, 2, 4)) == 2
    assert vf.ez(vf.dsum((1, 2), (3, 5, 1, 6, 2, 4)), vf.dsum((1, 2), vf.dpow((3, 5, 1, 6, 2, 4), 2))) == 0


def test_two_sided_sandwich_exact() -> None:
    cases = [((2, 1), (2, 4, 1, 3), (1,)), ((1,), (2, 4, 1, 3), (1,)), ((2, 1), (2, 4, 1, 3), (2, 1))]
    for a, l, b in cases:
        el, er = vf.ez(a, l), vf.ez(b, l)
        for n in range(1, 4):
            for m in range(1, n + 1):
                lhs = vf.ez(vf.dsum(vf.dsum(a, vf.dpow(l, m)), b), vf.dsum(vf.dsum(a, vf.dpow(l, n)), b))
                assert lhs == vf.s_mn(m, n, el, er)


def test_alpha_eq_lam_hockey_stick() -> None:
    for m in range(1, 8):
        for n in range(m, 10):
            assert vf.e_mn(m, n, -1) == vf.b_mn(m + 1, n + 1)
            assert vf.e_mn(m, n, -1) == ((-1) ** (n - m + 1)) * math.comb(n, m)
