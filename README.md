# Complete Proof and Master Identity for Smith's EZ-Invariance Conjecture

**Author:** Lluis Eriksson (`editor@airr.science`)  
**License:** MIT (code and formalization)

This repository accompanies the paper *"Complete Proof and Master Identity for Smith's EZ-Invariance Conjecture in the Permutation Pattern Poset"*, resolving unconditionally the concluding conjecture of Jason P. Smith (*Advances in Applied Mathematics* **91** (2017), 98-114; `arXiv:1506.04406v3`).

## Main Results

For nonempty indecomposable permutations $\alpha, \beta, \lambda$ with $|\lambda| \ge 2$, setting $e = \mathrm{EZ}(\alpha, \lambda)$, $e_L = \mathrm{EZ}(\alpha, \lambda)$, and $e_R = \mathrm{EZ}(\beta, \lambda)$, and $B_{m,n} = (-1)^{n-m+1}\binom{n-1}{m-1}$:

1. **Hitting-set (Alexander) duality** for $\mathrm{EZ}$ on arbitrary finite families.
2. **Base evaluation:** $\mathrm{EZ}(\lambda^m, \lambda^n) = B_{m,n}$ for all $1 \le m \le n$.
3. **Left-prepend and right-append master identity:**
   $$\mathrm{EZ}(\alpha \oplus \lambda^m, \alpha \oplus \lambda^n) = \mathrm{EZ}(\lambda^m \oplus \alpha, \lambda^n \oplus \alpha) = \sum_{k=0}^{n-m} e^k B_{m, n-k}$$
   for all $1 \le m \le n$ (including $\alpha = \lambda$ via the hockey-stick identity), reducing to $\mathrm{EZ}(\lambda^m, \lambda^n)$ iff $e = 0$ (forced already at $n = m+1$, where the value is $m - e$).
4. **Two-sided sandwich master identity:**
   $$\mathrm{EZ}(\alpha \oplus \lambda^m \oplus \beta, \alpha \oplus \lambda^n \oplus \beta) = \sum_{k,r \ge 0,\, k+r \le n-m} e_L^k e_R^r B_{m, n-k-r}$$
   for all $1 \le m \le n$ (with $\alpha, \beta \neq \lambda$; boundary cases remark included).
5. **Exact recurrences and rational ordinary generating functions** over $\mathbb{Z}[[t]]$.

## Verification Layers

- `scripts/verify_zero_float.py`: exact pure-integer verifier (`AST = (0, 0, 0)` for `float` calls, float literals, and `/` ops) writing deterministic `certs/verification_cert.json`.
- `scripts/hp_check.py`: 60-digit `mpmath` numerical cross-check of the rational OGFs (cross-check only, not a proof).
- `tests/test_smith_ez.py`: `pytest -W error` test suite.
- `lean/SmithEZ.lean` & `lean/AuditAxioms.lean`: pure-`Init` Lean 4.36.0 formalization (no Mathlib, `-DwarningAsError=true`, `leanchecker --fresh SmithEZ`, axioms subset of `{propext, Classical.choice, Quot.sound}`).
- `scripts/check_tex_parity.py`: checks exact table parity between `paper/main.tex`, `certs/verification_cert.json`, and `lean/AuditAxioms.lean`.
- `paper/main.tex`: complete analytical proof manuscript.

## Reproduction

```bash
python -u scripts/verify_zero_float.py
python -u scripts/hp_check.py
pytest -q -W error tests/
python -u scripts/check_tex_parity.py
lake build
lake env lean lean/AuditAxioms.lean
lake env leanchecker --fresh SmithEZ
sha256sum -c SHA256SUMS
```
