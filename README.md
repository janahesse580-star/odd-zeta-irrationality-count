# A Lower Bound of Order $s^{2/3}/(\log s)^{1/3}$ for Irrational Odd Zeta Values

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24908067.svg)](https://doi.org/10.5281/zenodo.24908067)
[![Verify Proof](https://github.com/janahesse580-star/odd-zeta-irrationality-count/actions/workflows/verify.yml/badge.svg)](https://github.com/janahesse580-star/odd-zeta-irrationality-count/actions/workflows/verify.yml)

**Full-grid counting, relative Smith factors, and Lean 4 formalization · Version 2.1 · 7 December 2026 · JanaHesse580**

Let $N_s$ denote the number of irrational values among $\zeta(3),\zeta(5),\ldots,\zeta(s)$ for odd $s$. This repository establishes a lower bound of order $s^{2/3}/(\log s)^{1/3}$—advancing the growth order beyond $\sqrt{s\log\log s/\log s}$—and proves the explicit asymptotic constant

$$
\liminf_{\substack{s\to\infty\\s\text{ odd}}}
\frac{N_s(\log s)^{1/3}}{s^{2/3}} > 1.72553601,
$$

reaching within $0.7\%$ of the exact arithmetic ceiling $(9\pi^2 G^2/64)^{1/3}\in(1.73723,1.73725)$ of the counting formula. The companion paper develops the exact $p$-adic Smith-layer structure of the underlying rational-square root systems, establishing a submodular rational capacity formula, linearly deep Smith factors in a five-scale family, exact fixed-prime layer profiles and cutoff degrees, uniform removal of scalar saturation defects, and a joint unit minor of natural rank $\Theta(TB^2/p)$ on an isolated Newton degree band.

## Main Manuscripts

- **Full-grid counting paper ($>1.72553601$):** [PDF](advances/paper.pdf) · [LaTeX](advances/paper.tex) · [15-prime certificate](advances/checks/odd-zeta-count-fifteen-prime-check.py)
- **Relative Smith factors paper:** [PDF](advances/growth-order.pdf) · [LaTeX](advances/growth-order.tex) · [Markdown](advances/growth-order.md)
- **Lean 4 formalization (`OddZetaCount`):** [Root library](lean/OddZetaCount.lean) · [Main counting theorems](lean/OddZetaCount/MainCountingTheorem.lean) · [Kernel axiom audit](lean/OddZetaCount/AxiomAudit.lean)
- **Proof notes, root-grid addenda, and exact Python verifiers:** [Full index](advances/README.md)

## Key Advances

| Milestone | Normalization / Target | Proved Bound | Source |
| :--- | :--- | :--- | :--- |
| Initial preprint (v1.0.0) | $\liminf N_s(\log s)^{1/3}/s^{2/3}$ | $\ge 0.03964143$ | [paper.pdf](paper.pdf) · [LaTeX](paper.tex) |
| Finite-cutoff certificates | $N_{1\,001},\; N_{10\,001},\; N_{100\,001},\; N_{1\,000\,001},\; N_{10\,000\,001}$ | $\ge 4,\; 12,\; 43,\; 166,\; 654$ | [finite-check.py](checks/odd-zeta-count-finite-check.py) · [FiniteCutoffs.lean](lean/OddZetaCount/FiniteCutoffs.lean) |
| First follow-up (probe determinants & Chebyshev) | $\liminf N_s(\log s)^{1/3}/s^{2/3}$ | $\ge 137514134039/214375000000 \approx 0.64146535$ | [followup/paper.pdf](followup/paper.pdf) · [LaTeX](followup/paper.tex) |
| Revised full-grid counting paper (15 cap primes $\le 47$) | $\liminf N_s(\log s)^{1/3}/s^{2/3}$ | $> 1.72553601$ | [advances/paper.pdf](advances/paper.pdf) · [LaTeX](advances/paper.tex) |
| Exact arithmetic ceiling of formula (2) | $\sup \bigl(\text{formula (2)}\bigr)$ over all cap sets | $(9\pi^2 G^2/64)^{1/3} \in (1.73723, 1.73725)$ | [round48-cap-tail.py](advances/checks/odd-zeta-count-round48-cap-tail.py) · [ArithmeticEnvelope.lean](lean/OddZetaCount/ArithmeticEnvelope.lean) |

## Lean 4 Formalization (`lean/OddZetaCount/`)

The formalization is checked by the Lean 4 kernel (`leanprover/lean4:v4.34.0-rc2` with Mathlib and a vendored Prime Number Theorem dependency in [`lean/PNTDependency/`](lean/PNTDependency/)) across **28 Lean files (17,594 lines; 1,647 declarations, 1,440 theorems)** with **0 `sorry`**, **0 custom axioms**, **0 `native_decide`**, and **0 compiler warnings**.

### Machine-Verified Flagship Theorems

| Lean Theorem | Formal Statement | Module |
| :--- | :--- | :--- |
| `oddZetaIrrationalCount_all_five_cutoffs` | Unconditional $N_{1\,001}\ge 4$, $N_{10\,001}\ge 12$, $N_{100\,001}\ge 43$, $N_{1\,000\,001}\ge 166$, $N_{10\,000\,001}\ge 654$ directly on Mathlib's `riemannZeta` | [FiniteCutoffs.lean](lean/OddZetaCount/FiniteCutoffs.lean) · [MainCountingTheorem.lean](lean/OddZetaCount/MainCountingTheorem.lean) |
| `oddZetaIrrationalCount_prime_two_thirds_over_log` | Unconditional $\exists c>0,\ \forall^\infty k,\ c\cdot (2k+3)^{2/3}/\log(2k+3) \le N_{2k+3}$ directly on Mathlib's `riemannZeta` | [MainCountingTheorem.lean](lean/OddZetaCount/MainCountingTheorem.lean) |
| `fixedSpanF_tendsto_pi_sq_div_eight` | Exact closed double-integral limit $F(r) \to \pi^2/8$ as $r \to 1^-$ | [ClosedIntegral.lean](lean/OddZetaCount/ClosedIntegral.lean) |
| `fifteenPrime_counting_constant_gt_172553601` | Kernel-certified 15-prime constant $(K_{15}-\gamma_{15})(3\pi^2/(16(Z_{15}^2/\gamma_{15}-W)))^{1/3} > 1.72553601$ for all $W \ge W_{15}^{\mathrm{lo}}$ | [DirectedEuler.lean](lean/OddZetaCount/DirectedEuler.lean) · [MainCountingTheorem.lean](lean/OddZetaCount/MainCountingTheorem.lean) |
| `fifteenPrime_MainCountingStatement_of_fixedSpan` | Exact bridge from the closed fixed-span budget $F(r)$ and 15-prime constant to `MainCountingStatement (172553601 / 100000000)` | [MainCountingTheorem.lean](lean/OddZetaCount/MainCountingTheorem.lean) |
| `limiting_arithmetic_ceiling_interval` | Exact rational interval $(9\pi^2 G^2/64)^{1/3} \in (1.73723, 1.73725)$ and `fifteenPrime_within_point_seven_percent_of_ceiling` | [ArithmeticEnvelope.lean](lean/OddZetaCount/ArithmeticEnvelope.lean) |
| `bombieri_vaaler_int` | Geometry-of-numbers Bombieri–Vaaler lattice height bound over $\mathbb{Z}$ with minor-gcd divisibility | [LatticeHeight.lean](lean/OddZetaCount/LatticeHeight.lean) |
| `capScales15_card_div_tendsto` & `fullGrid_bernstein_64_intervals_pos` | 15-prime scale-set density $|S_{15}(B)|/B \to K_{15}$, ordered-price weight bound, and pure-kernel 64-interval Bernstein certificate for all full grids | [FullGridRank.lean](lean/OddZetaCount/FullGridRank.lean) |
| `Smith.fiveScale_smith_bounds`, `Smith.thm6_limiting_ratios`, `Smith.isolated_band_unit_minor_rank` | Submodular rational capacity, linearly deep five-scale Smith factors ($\sum e_i \ge T^2 p^2/32$), exact $p=7$ layer profiles ($677/24, 2221/84, 14011/539$), balanced cardinals, and isolated-band unit-minor rank $\Theta(TB^2/p)$ | [lean/OddZetaCount/Smith/](lean/OddZetaCount/Smith/) |

### Kernel Verification and Axiom Audit

To verify every Lean theorem and run the automated axiom audit locally:

```sh
cd lean
lake exe cache get
lake build OddZetaCount OddZetaCount.AxiomAudit
```

`OddZetaCount.AxiomAudit` runs `audit_project_axioms OddZetaCount` across all declarations and prints the exact axiom footprints:

```text
Axiom audit passed: 1647 declarations, 1440 theorem declarations in OddZetaCount; only propext, Classical.choice, Quot.sound allowed.
'OddZetaCount.oddZetaIrrationalCount_all_five_cutoffs' depends on axioms: [propext, Classical.choice, Quot.sound]
'OddZetaCount.oddZetaIrrationalCount_prime_two_thirds_over_log' depends on axioms: [propext, Classical.choice, Quot.sound]
'OddZetaCount.fixedSpanF_tendsto_pi_sq_div_eight' depends on axioms: [propext, Classical.choice, Quot.sound]
'OddZetaCount.fifteenPrime_counting_constant_gt_172553601' depends on axioms: [propext, Classical.choice, Quot.sound]
'OddZetaCount.fifteenPrime_MainCountingStatement_of_fixedSpan' depends on axioms: [propext, Classical.choice, Quot.sound]
'OddZetaCount.limiting_arithmetic_ceiling_interval' depends on axioms: [propext, Classical.choice, Quot.sound]
'OddZetaCount.bombieri_vaaler_int' depends on axioms: [propext, Classical.choice, Quot.sound]
'OddZetaCount.fullGrid_bernstein_64_intervals_pos' depends on axioms: [propext]
'OddZetaCount.Smith.fiveScale_smith_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
'OddZetaCount.Smith.thm6_limiting_ratios' depends on axioms: [propext, Classical.choice, Quot.sound]
'OddZetaCount.Smith.isolated_band_unit_minor_rank' depends on axioms: [propext, Classical.choice, Quot.sound]
```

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
python advances/checks/odd-zeta-count-all-full-grids-check.py
python advances/checks/odd-zeta-count-round48-cap-tail.py
python advances/checks/odd-zeta-count-round49-support-sweep.py
```

For the full list of root-grid and relative Smith factor verifiers, see [advances/README.md](advances/README.md#reproduce-the-finite-arithmetic). See [PROVENANCE.md](PROVENANCE.md) for proof development history and acknowledgments.

## Archived Earlier Versions

- **First follow-up (5 December 2026):** [followup/paper.pdf](followup/paper.pdf) · [LaTeX](followup/paper.tex) · [Companion checks](followup/README.md) — improves the constant to $137514134039/214375000000 \approx 0.64146535$ via full reduced-denominator orbits, integral probe determinants, and squared-variable Chebyshev approximation.
- **First preprint (v1.0.0, 5 December 2026):** [paper.pdf](paper.pdf) · [LaTeX](paper.tex) — introduces denominator-dependent auxiliary polynomials, shared Casoratian zeros, and maximal-minor divisibility, raising the order to $s^{2/3}/(\log s)^{1/3}$ ($\ge 0.03964143$; intermediate stages $s^{2/3}/\log s \ge 0.070965$ and $s^{2/3}/(\log s)^{1/3} \ge 0.002948$) together with explicit finite cutoffs.

## Citation

If you use these manuscripts, exact certificates, or Lean 4 formalizations, please cite the Zenodo archive (Concept DOI [`10.5281/zenodo.24908067`](https://doi.org/10.5281/zenodo.24908067)):

```bibtex
@misc{janahesse580star2026oddzetacount,
  author       = {{janahesse580-star}},
  title        = {A lower bound of order $s^{2/3}/(\log s)^{1/3}$ for irrational odd zeta values},
  year         = {2026},
  howpublished = {Zenodo},
  version      = {v2.1.0},
  doi          = {10.5281/zenodo.24908067},
  url          = {https://doi.org/10.5281/zenodo.24908067}
}
```
