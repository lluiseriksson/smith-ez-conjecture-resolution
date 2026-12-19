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
        r"\\label\{tab:vf-checks\}.*?\\end\{tabular\}|\\begin\{tabular\}\{@\{\}l r l@\{\}\}(.*?)\\end\{tabular\}",
        tex,
        re.S,
    )
    assert tab1_match is not None and tab1_match.group(1) is not None
    tab1 = tab1_match.group(1)
    expected_rows = [
        ("Hitting-set duality vs.\\ brute force", cert["duality_tests"]),
        ("Smith's identity~\\eqref{eq:smith-main} vs.\\ direct $\\mu$", len(cert["smith_main_checks"])),
        ("Base formula $\\EZ(\\lambda^m,\\lambda^n)=B_{m,n}$", cert["base_checks"]),
        ("Left-prepend $\\EZ(\\alpha\\oplus\\lambda^m,\\alpha\\oplus\\lambda^n)=E_{m,n}(e)$", cert["left_checks"]),
        ("Right-append $\\EZ(\\lambda^m\\oplus\\alpha,\\lambda^n\\oplus\\alpha)=E_{m,n}(e)$", cert["right_checks"]),
        ("Two-sided sandwich $S_{m,n}(e_L,e_R)$", cert["sandwich_checks"]),
        ("Edge case $\\lambda=1$ ($|\\alpha|\\ge 2$ indec.)", cert["lam1_checks"]),
        ("Edge case $m=0<n$ ($\\EZ=-e^n$)", cert["m0_checks"]),
        ("Boundary $\\alpha=\\lambda$ ($e=-1$)", cert["alpha_eq_lam_checks"]),
        ("Exact OGF polynomial products in $\\mathbb{Z}[t]$", cert["ogf_checks"]),
        ("Covering $\\EZ=0$ pairs (indec.\\ $|\\alpha|\\ge 2$)", cert["covering_zero_e_len_le_5_count"]),
    ]
    for label, expected in expected_rows:
        pat = re.escape(label) + r"\s*&\s*\$(\d+)\$"
        m = re.search(pat, tab1)
        assert m is not None, f"Missing row in Table 1: {label}"
        actual = int(m.group(1))
        assert actual == expected, f"Row {label}: tex={actual} != cert={expected}"

    # 2. Verify every audited Lean declaration in AuditAxioms.lean appears in tab:lean-audit
    audited = re.findall(r"#print axioms\s+(SmithEZ\.[A-Za-z0-9_]+)", audit)
    assert len(audited) >= 15, f"Unexpected audited count: {len(audited)}"
    tab2_match = re.search(
        r"\\begin\{tabular\}\{@\{\}l l@\{\}\}(.*?)\\end\{tabular\}",
        tex,
        re.S,
    )
    assert tab2_match is not None
    tab2 = tab2_match.group(1)
    for decl in audited:
        short = decl.split(".", 1)[1].replace("_", r"\_")
        assert short in tab2, f"Lean declaration {decl} missing from Table 2"

    # 3. Verify no placeholder markers or hardcoded 40-char SHAs in paper/main.tex
    assert "TODO" not in tex and "TBD" not in tex and "Wait:" not in tex
    assert re.search(r"\b[0-9a-f]{40}\b", tex) is None, "Found 40-char hex SHA in main.tex"
    assert "Lluis Eriksson" in tex and "Lluís" not in tex

    print(f"TEX_PARITY OK: {len(expected_rows)} Table 1 rows matched, {len(audited)} Lean decls matched")


if __name__ == "__main__":
    main()
