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
| Totient moments | [FiniteMask](OddZetaCount/FiniteMask.lean), [MaskFactorization](OddZetaCount/MaskFactorization.lean), [TotientTail](OddZetaCount/TotientTail.lean), [MomentLimits](OddZetaCount/MomentLimits.lean) | For both caps, the scaled sums of φ and φ² converge to the actual constants. The uniform truncation error at prime cutoff N is at most k/(N−1) for moment k. |
| Rounded parameters | [ScaleParameters](OddZetaCount/ScaleParameters.lean), [CapParameters](OddZetaCount/CapParameters.lean) | Limiting rank, slope and variance. Both caps satisfy the required slope inequality for large B. |
| Interpolation | [GreedyAllocation](OddZetaCount/GreedyAllocation.lean), [NodeInterpolation](OddZetaCount/NodeInterpolation.lean) | The ten actual nodes and the in-row price constraints, with the aggregate inequalities left explicit |
| Exceptional indices | [CutoffSize](OddZetaCount/CutoffSize.lean), [ExceptionPadding](OddZetaCount/ExceptionPadding.lean) | The cutoff fits the odd range. If the count is too small, the exceptional set can be extended inside that range. All other zeta values have a common positive integer denominator. |
| Probe determinant | [ProbeBudget](OddZetaCount/ProbeBudget.lean) | Integer completion of an injection, Gram volume and a bound on the sum of row exponents |
| Window limit | [ShiftedIntegral](OddZetaCount/ShiftedIntegral.lean), [WindowLimit](OddZetaCount/WindowLimit.lean) | A strict limiting inequality holds at a sufficiently large finite window |
| Rounding and passage to the normalized count | [ScaleTransfer](OddZetaCount/ScaleTransfer.lean), [CountingTransfer](OddZetaCount/CountingTransfer.lean) | Implications from the finite-scale inequality for the selected caps |

### The remaining fixed-span estimate

Write $s=2k+3$, $X=s^{2/3}/(\log s)^{1/3}$ and $B=\lfloor\beta X\rfloor$. Let $S_B$ be the capped scales and let $V=Z^2/\gamma-W$ for the actual products. The input `FixedSpan.FeasibleBound` requires that every fixed $0<r<1$ and $\beta>0$ with $(2V/3)\beta^3<F(r)$ gives, eventually in $k$,

$$
|S_B| \le N_s+\lfloor\gamma B\rfloor+1.
$$

The extra unit allows rounding the dimension. The transfer proof uses a slightly larger feasible $\beta$ to absorb errors before taking an eventual lower bound. The [probe transfer](OddZetaCount/ProbeTransfer.lean) proves this implication for each of the two caps from finite matrices obeying the exponent estimates.

### Two remaining inputs for Round 50

One [full-grid theorem](OddZetaCount/FullGridTransfer.lean) is `OddZetaCount.Round50.counting_of_prices_and_probes`. It concludes `MainCountingStatement (1730833924012 / 1000000000000)` from the following two hypotheses, for the same error function.

1. `PriceBounds` must hold for all sufficiently large scale cutoffs. This requires lower bounds for the total greedy and direct prices at support sizes two and three and upper bounds on the clipped losses at larger sizes. The Python and JavaScript computations are separate checks. Lean does not take their output as an axiom.
2. `RealizesProbes` must supply the integer injection and the lattice and row estimates when a list of elimination indices covers the exceptional values and satisfies the loss bound. This is where the concrete shifted factorial probe construction and its size and nonvanishing estimates are needed.

The proof derives the finite-dimensional loss estimate from the first hypothesis. The second supplies the determinant data. The height, complementary columns and row bounds then contradict injectivity at a strictly feasible window. This accounts for the order of the limits. The two inputs remain explicit. The following refinement reduces the first one further.

### Uniform bound and the finite list

[PriceLimits](OddZetaCount/PriceLimits.lean) proves the large-support estimate independently of any price-limit assumptions. It uses a [gap in the possible support sizes](OddZetaCount/StrongPoint.lean), a [triangular sum](OddZetaCount/SmallWeight.lean), a [count of scales in a terminal band](OddZetaCount/ScaleDifference.lean) and the [normalized weight limit](OddZetaCount/StrongSum.lean). See the [mathematical note](../advances/round50/large-support.md) for the proof.

The earlier theorem `Round50.counting_of_priceLimits_and_probes` required seventeen individual limits. The [layer argument](../advances/round50/layers.md) proves the necessary inequalities for all fifteen intermediate supports without assuming their exact limits. The unconditional theorem [Round50.eventual_all_clipped](OddZetaCount/ClippedProof.lean) covers every $q\ge4$ with the same cutoff and zero additive error.

All three allocation estimates now hold with zero additive error for sufficiently large cutoffs. The [unconditional loss theorem](OddZetaCount/AllPrices.lean) uses none of the external odd-zeta results. The remaining hypothesis of `Round50.counting_from_probes` is `Round50.RealizesProbes (fun _ => 0)`.

### Short allocations

At $q=3$ the selected multiples for $m>B/6$ have multipliers in $1,2,3,4,5$. Their exact effect is given by [a piecewise affine tree](OddZetaCount/DirectTree.lean). [DirectIdentity](OddZetaCount/DirectIdentity.lean) identifies this tree with the unweighted price. Its integral averaged over the cap masks exceeds $89/1000$. The total loss from the omitted Euler factors is at most the difference of the masked and true first moments. The margin $0.089+Z_8/3>0.132281$ suffices.

At $q=2$ the [descending recursion](OddZetaCount/GreedyRecurrence.lean) follows from the original fold over the selected scales. The [ten-node interpolant](OddZetaCount/PriceCubic.lean) has a cubic lower bound. [EulerMoments](OddZetaCount/EulerMoments.lean) verifies the three moment comparisons for the actual primes from 23 through 100000 and proves the required weighted table ratio is strictly above one half. [PriceModelTransfer](OddZetaCount/PriceModelTransfer.lean) proves that a faithful tree model and ten rational integral bounds suffice to recover the greedy limit. The [closed formula](OddZetaCount/CellIdentity.lean) proves the actual greedy traversal agrees with a piecewise affine tree. The tree uses the mask of six primes from 5 through 19, the divisibility of the starting scale by 3 and its valuation at 2 truncated at two. The [six-cell sum](OddZetaCount/CellSum.lean) uses the exact densities of these cases. The [ten integrations](OddZetaCount/PriceMass9.lean) form a chain of modules, each checking six exact rational integral values against the tree using kernel reduction. The lower outputs from the original sweep are then proved as inequalities. [AllPrices](OddZetaCount/AllPrices.lean) combines these results with the Euler-weighted limit, with no input from a separate script.

The extra gate in the even case is the membership of $9m/2$. When $3m$ is selected, $3m/2$ would ordinarily use all its spare capacity. If $4$ divides $m$ and $9m/2$ is also selected, the price at $3m/2$ is instead zero. [GreedyThreeHalf](OddZetaCount/GreedyThreeHalf.lean) proves both branches. The charge at $5m/3$ vanishes when that source can occur. The resulting closed form is valid at all endpoints, including the exact lower cutoff $m=B/6$.

### Sliding windows

[ProbeZero](OddZetaCount/ProbeZero.lean) counts zeros of the shifted Cauchy transform. [WindowBasis](OddZetaCount/WindowBasis.lean) gives the finite rational span, including repeated poles. [SlidingKernel](OddZetaCount/SlidingKernel.lean) identifies the signed kernel with the factorial windows. [SlidingSummable](OddZetaCount/SlidingSummable.lean) proves convergence and nonvanishing for the specified numerator data. Its theorem `factorial_row_injective` proves injectivity for integer matrices whose action has the required row formula. [WindowIntegerization](OddZetaCount/WindowIntegerization.lean) clears the actual shifted rows and [WindowMatrix](OddZetaCount/WindowMatrix.lean) constructs an injective integer matrix from finite polynomial data. [GridProbe](OddZetaCount/GridProbe.lean) reduces the root and phase requirements. [RankWindow](OddZetaCount/RankWindow.lean) proves the finite window inequality from rank loss with an explicit rounding allowance. The complete lattice construction and quantitative estimates still have to be joined to the counting theorem.

## Reproduction

From this directory run

~~~sh
lake exe cache get
lake build OddZetaCount OddZetaCount.AxiomAudit
~~~

The [axiom audit](OddZetaCount/AxiomAudit.lean) checks every declaration in the project namespace and prints selected dependencies. The hypotheses of a theorem appear in its type and do not appear as axioms. Inspect the sharper theorem types with `#check OddZetaCount.Round50.counting_of_prices_and_probes` and `#check OddZetaCount.fifteenPrime_counting_of_feasibleBound`.

## Independent proof

The [separate verifier](../independent/) compiles the same target statement against Lean 4.34.1 and an external theorem about every odd zeta value. This proof does not enter the original-method dependency graph. Its [workflow](https://github.com/janahesse580-star/odd-zeta-irrationality-count/actions/workflows/independent.yml) checks the closed numerical conclusions and the transitive axioms.
