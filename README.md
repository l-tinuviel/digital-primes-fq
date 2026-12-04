# Local and Macroscopic Digital Phases on Irreducible Polynomials and the Möbius Function Across All Finite Fields

[![Verify Lean 4 & Python Certificates](https://github.com/l-tinuviel/digital-primes-fq/actions/workflows/verify.yml/badge.svg)](https://github.com/l-tinuviel/digital-primes-fq/actions/workflows/verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24847643.svg)](https://doi.org/10.5281/zenodo.24847643)

**Machine-checked Lean 4 core (30 theorems, zero `sorry`, zero external dependencies) + LaTeX research draft + zero-dependency Python 3 verification suite.**

---

## Transparency & Verification Scope Disclosure

This repository is published openly as an **AI-assisted mathematical research draft** (not submitted to arXiv without human specialist verification):

- **Role & Process:** The research agenda, problem selection, multi-round iterative steering, and verification workflow were orchestrated by [`l-tinuviel`](https://github.com/l-tinuviel) (non-math background). The mathematical proofs, adversarial referee revisions, LaTeX manuscript, Python verification script, and Lean 4 formalizations were produced with LLM agents.
- **What is 100% Machine-Verified (No Trust Needed):** All **30 algebraic, combinatorial, and exact certificate theorems** in [`lean/`](lean/) compile cleanly in **Lean 4.36.0** (`lake build`, zero external dependencies, **zero `sorry`**, **zero custom axioms** — audited via `lake env lean AxiomCheck.lean` and GitHub Actions CI).
- **What Invites Human Peer Review:** The analytic number theory layers in `main.tex` / `main.pdf` (Hayes $L$-function inputs, transfer-matrix spectral bounds, Vaughan/Kátai analytic transfers, and asymptotic estimates) have passed automated adversarial referee auditing and finite numerical checks (`verify_paper_D.py`), but have **not yet been line-by-line verified by a human analytic number theorist**. Critiques, bug reports, and further Lean 4 formalizations are warmly welcomed!

---

## Lean 4 Machine-Checked Theorems (`lean/DigitalPrimes/`)

All 5 core algebraic/combinatorial pillars of the manuscript are formalized in pure Lean 4 (builds from scratch in seconds with `lake build`):

| Module | Paper Reference | Machine-Verified Theorems (Zero `sorry`) |
|---|---|---|
| [`Algebra.lean`](lean/DigitalPrimes/Algebra.lean) | Core foundation | Self-contained `AbGroup`, `CRing`, finite `listSum`, integer ranges `rangeZ`, constructive `DecidableEq` on `Fin n → α` |
| [`BulkDichotomy.lean`](lean/DigitalPrimes/BulkDichotomy.lean) | Thm 1.1(a,b), Lem 3.1, Cor 1.2 | `bulk_additive_iff_witness` ($2W+1$-site dichotomy, all $G, A, W$), `additive_bulk_structure` ($P^\circ(x)=L(\sum x_i)$), `word_nonadditive_len_ge_two` (all $w \ge 2$, incl. all-zero words), `word_nonadditive_len_one_ge_three`, `word_binary_len_one_additive_iff` (exact $\mathbb{F}_2$ resonance), `coboundary_K01_K10` |
| [`FourCorner.lean`](lean/DigitalPrimes/FourCorner.lean) | Prop 3.4, Eq. (3.9) | `fourCorner_product_identity`, `fourCorner_highBlock_truncation`, `fourCorner_affine_twist_cancellation`, `fourCorner_highBlock_twist_vanishes` (all commutative rings $R$) |
| [`PermutationFilter.lean`](lean/DigitalPrimes/PermutationFilter.lean) | Thm 1.6(a,c), Lem 5.1 | `perm_exists_exceedance`, `perm_exists_spread_ge_two`, `shiftL_common_translation`, `shiftL_id`, `permutation_filter_degree_bound` ($\le A+B-2$), `fixed_band_separation` ($W+4 > W$), `lemma51_recurrence` |
| [`QuadraticAndMissing.lean`](lean/DigitalPrimes/QuadraticAndMissing.lean) | Thm 1.5, 1.7, Prop 6.1, 8.1 | `quadPolar_explicit`, `quadPolar_symm`, `quadPolar_alternating` (char 2 zero diagonal), `scaledDigitVar_sum_zero`, `scaledDigitVar_sq_sum`, `selberg_squared_majorant` ($K^2 \ge Z^2 \mathbf{1}_{A^N}$), `missing_digit_threshold_q19` ($19^{7\cdot 19} < 18^{8\cdot 17}$), `missing_digit_threshold_q18_fails`, `l1_obstruction_det_eq_neg54` ($\det = -54 \ne 0$) |
| [`CrossCharAndVaughan.lean`](lean/DigitalPrimes/CrossCharAndVaughan.lean) | Lem 2.1, Lem 7.1 | `vaughan_identity_exact`, `mobius_identity_exact`, `vaughan_lambda_typeII_bound`, `crossChar_reciprocal_shift_identity` (exact $T^{j-d} U(T) A^*(T)$ shift identity) |

---

## Repository Contents

- `lean/` — Standalone pure Lean 4.36.0 verification library (`lakefile.toml`, `lean-toolchain`, `DigitalPrimes.lean`, `DigitalPrimes/*.lean`, `AxiomCheck.lean`).
- `main.tex` — Complete `amsart` LaTeX manuscript (single-file, embedded bibliography).
- `main.pdf` — Compiled PDF generated via `pdflatex`.
- `verify_paper_D.py` — Standalone Python 3 verification suite (standard library only) confirming all 6 finite computational checks cited in Section 8.
- `.github/workflows/verify.yml` — Continuous integration verifying Lean 4 build, zero-`sorry` / axiom audit, and Python suite on every push.

---

## Quick Verification Commands

```bash
# 1. Machine-verify all 30 Lean 4 theorems & audit axioms (requires Lean 4 / elan)
cd lean
lake build
lake env lean AxiomCheck.lean

# 2. Run all 6 finite Python verification suites (zero external packages)
cd ..
python3 verify_paper_D.py

# 3. Rebuild PDF from LaTeX source
pdflatex -interaction=nonstopmode main.tex
pdflatex -interaction=nonstopmode main.tex
```

## License

- Lean 4 code and Python verification script: **MIT License** (reusable freely with attribution).
- Research manuscript (`main.tex`, `main.pdf`): **CC BY 4.0** (attribution required).
