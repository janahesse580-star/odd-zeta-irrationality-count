# What the Lean theorems prove

The target [MainCountingStatement](OddZetaCount/Statement.lean) asks for a real number strictly above the displayed constant that eventually bounds the normalized count from below at every odd cutoff. It refers to the real part of Mathlib's `riemannZeta`. A strict inequality for a formula in real variables alone does not establish this target.

## Original argument

| Step | Lean evidence | Scope |
| --- | --- | --- |
| Counting definition and finite bounds | [Statement](OddZetaCount/Statement.lean), [FiniteCutoffs](OddZetaCount/FiniteCutoffs.lean) | The count and five unconditional finite lower bounds |
| Prime-scale construction | [MainCountingTheorem](OddZetaCount/MainCountingTheorem.lean) | An unconditional eventual lower bound of order $s^{2/3}/\log s$ |
| Cap density | [FullGridRank](OddZetaCount/FullGridRank.lean) | Cardinality divided by the cutoff tends to the zeroth moment for any list of distinct primes and any positive rational cap |
| First-moment product | [FirstMomentTail](OddZetaCount/FirstMomentTail.lean) | Exact limit of the Euler product for both lists and the fifteen-prime strict cap inequality |
| Fifteen-prime formula | [ActualMoment](OddZetaCount/ActualMoment.lean) | The true second-moment product exists and satisfies the two bounds used by the old coefficient proof |
| Eight-prime formula | [ZetaTail](OddZetaCount/ZetaTail.lean), [Correction](OddZetaCount/Correction.lean), [Round50](OddZetaCount/Round50.lean), [ActualEight](OddZetaCount/ActualEight.lean) | Lower sum for $\zeta(3)$, 203 rational correction factors, cap moments, strict cap condition and a formula value above $1.730833924012$ |
| Weighted masks | [WeightedMask](OddZetaCount/WeightedMask.lean) | First three power-sum asymptotics under a fixed divisibility mask |
| Support losses | [RankAllocation](OddZetaCount/RankAllocation.lean) | Möbius inversion, routing and the support-rank inequality, with explicit price and row hypotheses |
| Elimination and pricing | [EliminationRank](OddZetaCount/EliminationRank.lean), [DirectAllocation](OddZetaCount/DirectAllocation.lean) | Minimum support from the actual elimination matrix, the rank bound on the polynomial tuple and the direct price constraints. Aggregate coverage estimates are still needed. |
| Rounding and passage to the normalized count | [ScaleTransfer](OddZetaCount/ScaleTransfer.lean), [CountingTransfer](OddZetaCount/CountingTransfer.lean) | Implications from the finite-scale inequality for the selected caps |

### The remaining fixed-span estimate

Write $s=2k+3$, $X=s^{2/3}/(\log s)^{1/3}$ and $B=\lfloor\beta X\rfloor$. Let $S_B$ be the capped scales and let $V=Z^2/\gamma-W$ for the actual products. The input `FixedSpan.FeasibleBound` requires that every fixed $0<r<1$ and $\beta>0$ with $(2V/3)\beta^3<F(r)$ gives, eventually in $k$,

$$
|S_B| \le N_s+\lfloor\gamma B\rfloor+1.
$$

The extra unit allows rounding the dimension. The transfer proof uses a slightly larger feasible $\beta$ to absorb errors before taking an eventual lower bound. The original route needs to deduce the displayed inequality using the full-grid construction. This includes instantiating the support prices, controlling the weighted totals and producing the integer probe determinant estimates. The Python and JavaScript certificates are separate checks. Lean does not take their output as an axiom.

## Reproduction

From this directory run

~~~sh
lake exe cache get
lake build OddZetaCount OddZetaCount.AxiomAudit
~~~

The [axiom audit](OddZetaCount/AxiomAudit.lean) checks every declaration in the project namespace and prints selected dependencies. The hypotheses of a theorem appear in its type and do not appear as axioms. Inspect the sharper theorem types with `#check OddZetaCount.Round50.counting_of_feasibleBound` and `#check OddZetaCount.fifteenPrime_counting_of_feasibleBound`.

## Independent proof

The [separate verifier](../independent/) compiles the same target statement against Lean 4.34.1 and an external theorem about every odd zeta value. This proof does not enter the original-method dependency graph. Its [workflow](https://github.com/janahesse580-star/odd-zeta-irrationality-count/actions/workflows/independent.yml) checks the closed numerical conclusions and the transitive axioms.
