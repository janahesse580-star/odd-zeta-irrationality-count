# A Lower Bound of Order $s^{2/3}/(\log s)^{1/3}$ for Irrational Odd Zeta Values

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24908067.svg)](https://doi.org/10.5281/zenodo.24908067)

**Full-grid counting and relative Smith factors · Version 2.0 · Revised 7 December 2026 · JanaHesse580**

Let $N_s$ denote the number of irrational values among $\zeta(3),\zeta(5),\ldots,\zeta(s)$ for odd $s$. This repository establishes a lower bound of order $s^{2/3}/(\log s)^{1/3}$—advancing the growth order beyond $\sqrt{s\log\log s/\log s}$—and proves the explicit asymptotic constant

$$
\liminf_{\substack{s\to\infty\\s\text{ odd}}}
\frac{N_s(\log s)^{1/3}}{s^{2/3}} > 1.72553601,
$$

reaching within $0.7\%$ of the exact arithmetic ceiling $(9\pi^2 G^2/64)^{1/3}\in(1.73723,1.73725)$ of the counting formula. The companion paper develops the exact $p$-adic Smith-layer structure of the underlying rational-square root systems, establishing a submodular rational capacity formula, linearly deep Smith factors in a five-scale family, exact fixed-prime layer profiles and cutoff degrees, uniform removal of scalar saturation defects, and a joint unit minor of natural rank $\Theta(TB^2/p)$ on an isolated Newton degree band.

## Main Manuscripts

- **Full-grid counting paper ($>1.72553601$):** [PDF](advances/paper.pdf) · [LaTeX](advances/paper.tex) · [15-prime certificate](advances/checks/odd-zeta-count-fifteen-prime-check.py)
- **Relative Smith factors paper:** [PDF](advances/growth-order.pdf) · [LaTeX](advances/growth-order.tex) · [Markdown](advances/growth-order.md)
- **Proof notes, root-grid addenda, and exact Python verifiers:** [Full index](advances/README.md)

## Key Advances

| Milestone | Normalization / Target | Proved Bound | Source |
| :--- | :--- | :--- | :--- |
| Initial preprint (v1.0.0) | $\liminf N_s(\log s)^{1/3}/s^{2/3}$ | $\ge 0.03964143$ | [paper.pdf](paper.pdf) · [LaTeX](paper.tex) |
| Finite-cutoff certificates | $N_{1\,001},\; N_{10\,001},\; N_{100\,001},\; N_{1\,000\,001},\; N_{10\,000\,001}$ | $\ge 4,\; 12,\; 43,\; 166,\; 654$ | [finite-check.py](checks/odd-zeta-count-finite-check.py) |
| First follow-up (probe determinants & Chebyshev) | $\liminf N_s(\log s)^{1/3}/s^{2/3}$ | $\ge 137514134039/214375000000 \approx 0.64146535$ | [followup/paper.pdf](followup/paper.pdf) · [LaTeX](followup/paper.tex) |
| Revised full-grid counting paper (15 cap primes $\le 47$) | $\liminf N_s(\log s)^{1/3}/s^{2/3}$ | $> 1.72553601$ | [advances/paper.pdf](advances/paper.pdf) · [LaTeX](advances/paper.tex) |
| Exact arithmetic ceiling of formula (2) | $\sup \bigl(\text{formula (2)}\bigr)$ over all cap sets | $(9\pi^2 G^2/64)^{1/3} \in (1.73723, 1.73725)$ | [round48-cap-tail.py](advances/checks/odd-zeta-count-round48-cap-tail.py) |

## Reproducing the Exact Arithmetic Checks

All core verifiers use Python 3.10+ and exact rational arithmetic (`fractions.Fraction`). Run from the repository root:

```sh
# Foundational paper (v1.0.0) and finite cutoffs
python checks/odd-zeta-count-two-thirds-check.py
python checks/odd-zeta-count-dense-composite-check.py
python checks/odd-zeta-count-dense-height-check.py
python checks/odd-zeta-count-finite-check.py

# Follow-up Chebyshev probe determinant
python followup/checks/odd-zeta-count-chebyshev-probe-check.py

# Revised counting paper: 15-prime coefficient & full rank certificate, arithmetic ceiling, overlap sweep
python advances/checks/odd-zeta-count-fifteen-prime-check.py --coefficient-only
python advances/checks/odd-zeta-count-fifteen-prime-check.py
python advances/checks/odd-zeta-count-round48-cap-tail.py
python advances/checks/odd-zeta-count-round49-support-sweep.py
```

For the full list of root-grid and relative Smith factor verifiers, see [advances/README.md](advances/README.md#reproduce-the-finite-arithmetic). See [PROVENANCE.md](PROVENANCE.md) for proof development history and acknowledgments.

## Archived Earlier Versions

- **First follow-up (5 December 2026):** [followup/paper.pdf](followup/paper.pdf) · [LaTeX](followup/paper.tex) · [Companion checks](followup/README.md) — improves the constant to $137514134039/214375000000 \approx 0.64146535$ via full reduced-denominator orbits, integral probe determinants, and squared-variable Chebyshev approximation.
- **First preprint (v1.0.0, 5 December 2026):** [paper.pdf](paper.pdf) · [LaTeX](paper.tex) — introduces denominator-dependent auxiliary polynomials, shared Casoratian zeros, and maximal-minor divisibility, raising the order to $s^{2/3}/(\log s)^{1/3}$ ($\ge 0.03964143$; intermediate stages $s^{2/3}/\log s \ge 0.070965$ and $s^{2/3}/(\log s)^{1/3} \ge 0.002948$) together with explicit finite cutoffs.

## Citation

If you use these manuscripts, exact certificates, or formalizations, please cite the Zenodo archive (Concept DOI [`10.5281/zenodo.24908067`](https://doi.org/10.5281/zenodo.24908067), v2.0.0 DOI [`10.5281/zenodo.24908068`](https://doi.org/10.5281/zenodo.24908068)):

```bibtex
@misc{janahesse580star2026oddzetacount,
  author       = {{janahesse580-star}},
  title        = {A lower bound of order $s^{2/3}/(\log s)^{1/3}$ for irrational odd zeta values},
  year         = {2026},
  howpublished = {Zenodo},
  version      = {v2.0.0},
  doi          = {10.5281/zenodo.24908067},
  url          = {https://doi.org/10.5281/zenodo.24908067}
}
```
