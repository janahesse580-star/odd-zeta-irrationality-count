# A Lower Bound of Order $s^{2/3}/(\log s)^{1/3}$ for Irrational Odd Zeta Values

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24908067.svg)](https://doi.org/10.5281/zenodo.24908067)
[![Verify Proof](https://github.com/janahesse580-star/odd-zeta-irrationality-count/actions/workflows/verify.yml/badge.svg)](https://github.com/janahesse580-star/odd-zeta-irrationality-count/actions/workflows/verify.yml)

**Full-grid counting and relative Smith factors · Round 50 · 13 December 2026 · JanaHesse580**

For odd $s\ge3$, let $N_s$ count the irrational values among $\zeta(3),\zeta(5),\ldots,\zeta(s)$. Our [Round 50 paper](advances/round50/round50.md) gives the following bound using the fixed-span argument of the earlier full-grid paper.

$$
\liminf_{\substack{s\to\infty\\s\text{ odd}}}
\frac{N_s(\log s)^{1/3}}{s^{2/3}} > 1.730833924012.
$$

Sorting the supports of cancelling rows and applying Möbius inversion reduces the loss estimate to a family of inequalities indexed by one integer. The new calculation uses the first eight primes. Its coefficient lies within $0.37\%$ of the arithmetic ceiling $(9\pi^2G^2/64)^{1/3}\in(1.73723,1.73725)$ for this formula. The ceiling concerns this method alone.

**Context.** On [12 December 2026](https://github.com/openai/math/blob/main/history.md#december-12-2026), OpenAI released a separate [preprint on algebraic independence of odd zeta values](https://github.com/openai/math/blob/main/preprints/Algebraic-independence-of-odd-zeta-values-December-11-2026/README.md). Its statement implies $N_s=(s-1)/2$. Our paper studies what the full-grid method achieves independently.

**Lean verification.** [The original full-grid proof](lean/OddZetaCount/OriginalCounting.lean) establishes the displayed strict bound for the actual count. The theorem `OddZetaCount.Round50.original_counting` has no hypotheses. The [expanded statement](lean/OddZetaCount/ExplicitCount.lean) writes out the count using Mathlib’s `riemannZeta` and `Irrational`. Its [proof map](lean/README.md) traces the calculation from the arithmetic of the selected scales to the determinant contradiction.

## Independent verification of the numerical conclusions

The [independent Lean proof](independent/) uses the pinned OpenAI odd-zeta theorem. It derives the exact count $N_{2k+3}=k+1$ and both numerical lower bounds for the same definition of $N_s$. Its [separate CI run](https://github.com/janahesse580-star/odd-zeta-irrationality-count/actions/workflows/independent.yml) checks the full chain, including the axioms used by the imported theorem. [The completed run at 70ff078](https://github.com/janahesse580-star/odd-zeta-irrationality-count/actions/runs/49036128882/job/150831292227) checked both unconditional statements. Lean reported only `propext`, `Classical.choice` and `Quot.sound`. This argument does not prove the fixed-span estimate in the original paper.

## Uniform support refinement

The [original-method Lean project](lean/README.md) proves all three allocation estimates, including the actual greedy prices at $q=2$. [AllPrices](lean/OddZetaCount/AllPrices.lean) proves the rank loss with zero additive error. [ProbeAssembly](lean/OddZetaCount/ProbeAssembly.lean) constructs the integer probe and verifies the lattice, dimension and row estimates at the same window.

## Main Manuscripts

- **Finite intervals, Round 40** · [Chinese paper](finite-windows/paper.pdf) · [Reading version](finite-windows/paper.md) · [691 endpoint comparisons](finite-windows/historical-window-bounds.tsv) · [Scope of verification](finite-windows/)
- **Round 50, support order statistics and Möbius inversion ($>1.730833924012$)** · [PDF](advances/round50/round50.pdf) · [Markdown](advances/round50/round50.md) · [LaTeX](advances/round50/round50.tex) · [Exact check](advances/round50/odd-zeta-count-round50-opt.py)
- **Earlier full-grid counting paper ($>1.72553601$):** [PDF](advances/paper.pdf) · [LaTeX](advances/paper.tex) · [15-prime certificate](advances/checks/odd-zeta-count-fifteen-prime-check.py)
- **Relative Smith factors paper:** [PDF](advances/growth-order.pdf) · [LaTeX](advances/growth-order.tex) · [Markdown](advances/growth-order.md)
- **Lean 4 formalization (`OddZetaCount`)** · [Counting bound](lean/OddZetaCount/OriginalCounting.lean) · [Root library](lean/OddZetaCount.lean) · [Kernel axiom audit](lean/OddZetaCount/AxiomAudit.lean)
- **Proof notes, root-grid addenda, and exact Python verifiers:** [Full index](advances/README.md)

## Key Advances

| Milestone | Normalization / Target | Proved Bound | Source |
| :--- | :--- | :--- | :--- |
| Initial preprint (v1.0.0) | $\liminf N_s(\log s)^{1/3}/s^{2/3}$ | $\ge 0.03964143$ | [paper.pdf](paper.pdf) · [LaTeX](paper.tex) |
| Finite-cutoff certificates | $N_{1\,001},\; N_{10\,001},\; N_{100\,001},\; N_{1\,000\,001},\; N_{10\,000\,001}$ | $\ge 4,\; 12,\; 43,\; 166,\; 654$ | [finite-check.py](checks/odd-zeta-count-finite-check.py) · [FiniteCutoffs.lean](lean/OddZetaCount/FiniteCutoffs.lean) |
| First follow-up (probe determinants & Chebyshev) | $\liminf N_s(\log s)^{1/3}/s^{2/3}$ | $\ge 137514134039/214375000000 \approx 0.64146535$ | [followup/paper.pdf](followup/paper.pdf) · [LaTeX](followup/paper.tex) |
| Revised full-grid counting paper (15 cap primes $\le 47$) | $\liminf N_s(\log s)^{1/3}/s^{2/3}$ | $> 1.72553601$ | [advances/paper.pdf](advances/paper.pdf) · [LaTeX](advances/paper.tex) |
| Round 50 (8 cap primes $\le 19$) | $\liminf N_s(\log s)^{1/3}/s^{2/3}$ | $>1.730833924012$ | [Paper](advances/round50/round50.md) · [Independent coefficient check](advances/round50/odd-zeta-count-round50-independent.js) |
| Exact arithmetic ceiling of formula (2) | $\sup \bigl(\text{formula (2)}\bigr)$ over all cap sets | $(9\pi^2 G^2/64)^{1/3} \in (1.73723, 1.73725)$ | [round48-cap-tail.py](advances/checks/odd-zeta-count-round48-cap-tail.py) · [ArithmeticEnvelope.lean](lean/OddZetaCount/ArithmeticEnvelope.lean) |

## Finite intervals

The [finite-window paper](finite-windows/) treats odd endpoints $5 \le A \le B$. It obtains at least 50 irrational odd zeta values when $B\ge1171(A-2)$ and at least 22 when $10B\ge4049(A-2)$. For $A=3$ the corresponding upper endpoints are 1221 and 413. These are paper results with finite certificates. The full local replay bundle and a Lean proof of these finite-window theorems are outside the public package.

## Round 50 checks

Use Python 3.9 or later with assertions enabled and Node.js 18 or later on PATH. No third-party packages are needed. Run these commands from the repository root.

~~~sh
python -B advances/round50/odd-zeta-count-round50-opt.py
node advances/round50/odd-zeta-count-round50-independent.js
python -B advances/round50/odd-zeta-count-round50-rank.py
python -B advances/round50/odd-zeta-count-round50-finite.py
~~~

The first command also runs the ten-node coverage certificate. It verifies the interval $1.730833924012<C<1.730833924013$ for the coefficient at the selected parameters. The second uses a different Euler factorization. The third certifies a simpler Python-only instance with $C>1.730166314312$. The final command checks finite examples of the allocation and ordering lemmas. The mathematical reductions are in the [paper](advances/round50/round50.md).

## Lean 4 Formalization (`lean/OddZetaCount/`)

The [main library](lean/OddZetaCount.lean) uses Lean 4.34.0-rc2, a pinned Mathlib and the [vendored PNT dependency](lean/PNTDependency/). The [separate independent proof](independent/) uses Lean 4.34.1 to match its upstream dependency. The two verifications share the same [counting definition](lean/OddZetaCount/Statement.lean).

**Scope of the original method.** The eight-prime proof establishes the counting bound with coefficient $1.730833924012$ and implies the older $1.72553601$ threshold by monotonicity. The fifteen-prime formula has its own arithmetic proof. The [proof map](lean/README.md#the-fixed-span-proof) explains how the full-grid argument chooses the two integer spans. The independent project above supplies the exact count by a different argument.

### Machine-Verified Flagship Theorems

| Lean Theorem | Formal Statement | Module |
| :--- | :--- | :--- |
| `oddZetaIrrationalCount_all_five_cutoffs` | Unconditional $N_{1\,001}\ge 4$, $N_{10\,001}\ge 12$, $N_{100\,001}\ge 43$, $N_{1\,000\,001}\ge 166$, $N_{10\,000\,001}\ge 654$ directly on Mathlib's `riemannZeta` | [FiniteCutoffs.lean](lean/OddZetaCount/FiniteCutoffs.lean) · [MainCountingTheorem.lean](lean/OddZetaCount/MainCountingTheorem.lean) |
| `oddZetaIrrationalCount_prime_two_thirds_over_log` | Unconditional $\exists c>0,\ \forall^\infty k,\ c\cdot (2k+3)^{2/3}/\log(2k+3) \le N_{2k+3}$ directly on Mathlib's `riemannZeta` | [MainCountingTheorem.lean](lean/OddZetaCount/MainCountingTheorem.lean) |
| `fixedSpanF_tendsto_pi_sq_div_eight` | Exact closed double-integral limit $F(r) \to \pi^2/8$ as $r \to 1^-$ | [ClosedIntegral.lean](lean/OddZetaCount/ClosedIntegral.lean) |
| `Round50.actual_constant_gt` | Eight-prime formula with the actual infinite Euler product $>1.730833924012$ | [ActualEight.lean](lean/OddZetaCount/ActualEight.lean) |
| `fifteenPrime_actual_counting_constant_gt_172553601` | Fifteen-prime formula with the actual infinite Euler product $>1.72553601$ | [ActualMoment.lean](lean/OddZetaCount/ActualMoment.lean) |
| `Round50.totient_sum_tendsto8`, `Round50.totient_sq_sum_tendsto8` | Limits of the actual weighted sums for the eight-prime cap, also proved for the fifteen-prime cap | [MomentLimits.lean](lean/OddZetaCount/MomentLimits.lean) |
| `Round50.eightPrime_scale_parameters` | The rounded rank, slope, average weight and variance for the eight-prime scale set | [CapParameters.lean](lean/OddZetaCount/CapParameters.lean) |
| `probe_budget_exp` | Determinant bound for an injective integer probe matrix with the specified basis and row estimates | [ProbeBudget.lean](lean/OddZetaCount/ProbeBudget.lean) |
| `Round50.eventual_large_support` | Unconditional uniform bound for $q\ge19$ with zero additive error | [PriceLimits.lean](lean/OddZetaCount/PriceLimits.lean) |
| `Round50.all_prices`, `Round50.loss_unconditional` | All support sizes, with zero additive error for sufficiently large cutoffs | [AllPrices.lean](lean/OddZetaCount/AllPrices.lean) |
| `FixedSpan.eventual_height_kernel` | The integral root kernel and its covolume estimate | [HeightKernel.lean](lean/OddZetaCount/HeightKernel.lean) |
| `Round50.actual_probes` | Integer probes constructed from a cover of the irrational indices | [ProbeAssembly.lean](lean/OddZetaCount/ProbeAssembly.lean) |
| `Round50.realizes_probes`, `Round50.original_feasible` | Full realization and feasibility for every prescribed fixed ratio | [AllProbes.lean](lean/OddZetaCount/AllProbes.lean) |
| `Round50.odd_cutoff_explicit` | Bound for every sufficiently large odd cutoff, with the irrationality predicate written out | [ExplicitCount.lean](lean/OddZetaCount/ExplicitCount.lean) |
| `Round50.original_counting` | Unconditional strict lower bound with coefficient $1.730833924012$ | [OriginalCounting.lean](lean/OddZetaCount/OriginalCounting.lean) |
| `RankAllocation.cap_rank_loss` | Finite loss bound for cap scales given the support and price conditions | [RankAllocation.lean](lean/OddZetaCount/RankAllocation.lean) |
| `Round50.counting_of_feasibleBound`, `fifteenPrime_counting_of_feasibleBound` | Transfer from the stated finite-scale estimate to the two sharp count bounds | [CountingTransfer.lean](lean/OddZetaCount/CountingTransfer.lean) |
| `fifteenPrime_counting_constant_gt_172553601` | Kernel-certified 15-prime constant $(K_{15}-\gamma_{15})(3\pi^2/(16(Z_{15}^2/\gamma_{15}-W)))^{1/3} > 1.72553601$ for $W \ge W_{15}^{\mathrm{lo}}$ with $W< Z_{15}^2/\gamma_{15}$ | [DirectedEuler.lean](lean/OddZetaCount/DirectedEuler.lean) · [MainCountingTheorem.lean](lean/OddZetaCount/MainCountingTheorem.lean) |
| `fifteenPrime_MainCountingStatement_of_fixedSpan` | Conditional on the analytic step `hstep` and bounds on $W$, the 15-prime result implies `MainCountingStatement (172553601 / 100000000)` | [MainCountingTheorem.lean](lean/OddZetaCount/MainCountingTheorem.lean) |
| `limiting_arithmetic_ceiling_interval` | Exact rational interval $(9\pi^2 G^2/64)^{1/3} \in (1.73723, 1.73725)$ and `fifteenPrime_within_point_seven_percent_of_ceiling` | [ArithmeticEnvelope.lean](lean/OddZetaCount/ArithmeticEnvelope.lean) |
| `bombieri_vaaler_int` | Geometry-of-numbers Bombieri–Vaaler lattice height bound over $\mathbb{Z}$ with minor-gcd divisibility | [LatticeHeight.lean](lean/OddZetaCount/LatticeHeight.lean) |
| `capScales15_card_div_tendsto` & `fullGrid_bernstein_64_intervals_pos` | 15-prime scale-set density $|S_{15}(B)|/B \to K_{15}$, ordered-price weight bound, and pure-kernel 64-interval Bernstein certificate for all full grids | [FullGridRank.lean](lean/OddZetaCount/FullGridRank.lean) |
| `Smith.fiveScale_smith_bounds`, `Smith.thm6_limiting_ratios`, `Smith.isolated_band_unit_minor_rank` | Submodular rational capacity, linearly deep five-scale Smith factors ($\sum e_i \ge T^2 p^2/32$), exact $p=7$ layer profiles ($677/24, 2221/84, 14011/539$), balanced cardinals, and isolated-band unit-minor rank $\Theta(TB^2/p)$ | [lean/OddZetaCount/Smith/](lean/OddZetaCount/Smith/) |

### Kernel Verification and Axiom Audit

To build the original-method library and run the automated axiom audit locally, use

```sh
cd lean
lake exe cache get
lake build OddZetaCount OddZetaCount.AxiomAudit
```

`OddZetaCount.AxiomAudit` scans the project namespace, rejects dependencies outside `propext`, `Classical.choice` and `Quot.sound`, and prints axiom lists for selected theorems. The [verification runs](https://github.com/janahesse580-star/odd-zeta-irrationality-count/actions/workflows/verify.yml) contain the audit output for each commit.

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

For the Round 50 supplement, cite the paper title, date and the commit used. The previous archive predates this supplement.

For the archived v2.1 materials, please cite the Zenodo archive (Concept DOI [`10.5281/zenodo.24908067`](https://doi.org/10.5281/zenodo.24908067)):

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
