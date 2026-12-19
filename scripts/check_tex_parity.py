"""Verify parity between paper/main.tex tables, certs/verification_cert.json, and lean/AuditAxioms.lean."""
from __future__ import annotations

import json
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent


def main() -> None:
    cert = json.loads((ROOT / "certs" / "verification_cert.json").read_text(encoding="utf-8"))
    tex = (ROOT / "paper" / "main.tex").read_text(encoding="utf-8")
    audit = (ROOT / "lean" / "AuditAxioms.lean").read_text(encoding="utf-8")

    # 1. Parse actual integer counts from Table tab:vf-checks in main.tex
    tab1_match = re.search(
        r"\\begin\{tabular\}\{@\{\}l r l@\{\}\}(.*?)\\end\{tabular\}",
        tex,
        re.S,
    )
    assert tab1_match is not None
    tab1 = tab1_match.group(1)
    expected_rows = [
        ("Hitting-set duality vs.\\ brute force", cert["duality_tests"]),
        ("Smith's Theorem~19 vs.\\ direct $\\mu$", len(cert["smith_main_checks"])),
        ("Base formula $\\EZ(\\lambda^m,\\lambda^n)=B_{m,n}$", cert["base_checks"]),
        ("Left-prepend $E_{m,n}(e)$", cert["left_checks"]),
        ("Right-append $E_{m,n}(e)$", cert["right_checks"]),
        ("Two-sided sandwich $S_{m,n}(e_L,e_R)$", cert["sandwich_checks"]),
        ("Coincident sandwich ($\\alpha=\\lambda$ or $\\beta=\\lambda$)", cert["sand_coinc_checks"]),
        ("Edge case $\\lambda=1$ ($|\\alpha|\\ge 2$ indec.)", cert["lam1_checks"]),
        ("Edge case $m=0<n$ ($\\EZ=-e^n$)", cert["m0_checks"]),
        ("Singleton $m=0$ exceptions", cert["singleton_m0_checks"]),
        ("Boundary $\\alpha=\\lambda$ ($e=-1$)", cert["alpha_eq_lam_checks"]),
        ("Exact OGF products in $\\mathbb{Z}[t]$", cert["ogf_checks"]),
        ("Covering $\\EZ=0$ pairs (indec.\\ $|\\alpha|\\ge 2$)", cert["covering_zero_e_len_le_5_count"]),
    ]
    for label, expected in expected_rows:
        pat = re.escape(label) + r"\s*&\s*\$(\d+)\$"
        m = re.search(pat, tab1)
        assert m is not None, f"Missing row in Table 1: {label}"
        actual = int(m.group(1))
        assert actual == expected, f"Row {label}: tex={actual} != cert={expected}"

    # 2. Verify every audited Lean declaration in AuditAxioms.lean appears in main.tex Appendix A.3
    audited = re.findall(r"#print axioms\s+(SmithEZ\.[A-Za-z0-9_]+)", audit)
    assert len(audited) == 18, f"Unexpected audited count: {len(audited)}"
    for decl in audited:
        assert decl in tex, f"Lean declaration {decl} missing verbatim from main.tex"

    # 3. Verify no placeholder markers, no hardcoded 40-char SHAs, ASCII author name
    for bad in ("TODO", "TBD", "Wait:", "Alexander duality", "Theorem~1.1", "Proposition~4.2"):
        assert bad not in tex, f"Forbidden text in main.tex: {bad}"
    assert re.search(r"\b[0-9a-f]{40}\b", tex) is None, "Found 40-char hex SHA in main.tex"
    assert "Lluis Eriksson" in tex and "Lluís" not in tex

    print(f"TEX_PARITY OK: {len(expected_rows)} Table 1 rows matched, {len(audited)} Lean decls matched")


if __name__ == "__main__":
    main()
