# Local and Macroscopic Digital Phases on Irreducible Polynomials and the Möbius Function Across All Finite Fields

Complete arXiv-ready `amsart` LaTeX manuscript and reproducible zero-dependency Python 3 verification suite.

## Overview of Main Results

1. **Complete circle-valued local digital classification (Theorem 1.1 & Corollaries 1.2–1.4):** For every finite field $\mathbb{F}_q$ (characteristic $p \ge 2$) and every fixed local table $\phi : \mathbb{F}_q^{W+1} \to \mathbb{R}/\mathbb{Z}$ (no finite-additive-degree or $p$-power torsion assumption), $\Lambda$ and $\mu$ enjoy exponential cancellation uniformly over all $\mathbb{F}_p$-affine additive twists iff the two-sided bulk function $P^\circ$ is nonadditive (testable on $2W+1$ sites). Consequently, every subword $u \in \mathbb{F}_q^w$ ($w \ge 2$, including all-zero words, and $w = 1$ for $q \ge 3$) is equidistributed modulo every $m \ge 2$ on monic irreducibles.
2. **All-characteristic $q^{7N/8}$ quadratic bands (Theorem 1.5):** Uniform bound $q^{(7/8+\varepsilon)N}$ across all characteristics $p \ge 2$ (closing the even-characteristic gap and improving the odd-characteristic saving from $1/20$ to $1/8$), with AP and short-interval equidistribution up to codimension $d < (1/6 - \varepsilon)N$.
3. **Macroscopic growing bandwidth & all-degree multilinear bands (Theorem 1.6):** Exponential saving in $\ell = N - W$ for every degree $k \ge 2$ and every characteristic $p \ge 2$ (including $p \mid k!$) uniformly under perturbations of additive degree $< k$, uniform all-stride cancellation for untwisted $Q_r$ ($1 \le r < N$), and sharpened fixed-band exponents $d_*$.
4. **Missing-digit equidistribution (Theorem 1.7):** Via a Selberg-style squared truncated digit majorant, one-missing-digit equidistribution holds for fixed quadratic bands for all prime powers $q \ge 19$, fixed cubic/quartic multilinear bands for all $q \ge 2^{10}$ / $q \ge 2^{13}$, and arbitrary allowed subwords modulo every $m \ge 2$ for all $q > 6^4$.
5. **All $1$-bounded multiplicative functions (Theorem 1.8):** Cross-characteristic $\overline{\mathbb{F}}_\ell$ ($\ell \ne p$) Fourier inversion and Kátai's criterion yield orthogonality of every $1$-bounded multiplicative function to $e(\alpha K_u(F))$ at all irrational and non-$p$-primary rational frequencies.

## Repository Contents

- `main.tex` — Single-file arXiv-ready `amsart` manuscript (embedded bibliography, no external `.bib` required).
- `main.pdf` — Compiled 29-page PDF generated via `pdflatex`.
- `verify_paper_D.py` — Standalone Python 3 verification suite (standard library only) confirming all 6 finite computational checks cited in Section 8.

## Reproducing the Verification & Build

```bash
python verify_paper_D.py
pdflatex -interaction=nonstopmode main.tex
pdflatex -interaction=nonstopmode main.tex
```

## Before arXiv Submission

Update `\author`, `\address`, and `\email` in the preamble of `main.tex` with your preferred legal author name, affiliation, and contact details, then upload `main.tex` directly to arXiv (`math.NT`).
