# What the Lean theorems prove

The target [MainCountingStatement](OddZetaCount/Statement.lean) asks for a real number strictly above the displayed constant that eventually bounds the normalized count from below at every odd cutoff. It refers to the real part of Mathlib's `riemannZeta`. A strict inequality for a formula in real variables alone does not establish this target.

The entry point is [`OddZetaCount.Round50.original_counting`](OddZetaCount/OriginalCounting.lean). Its complete type is

~~~lean
theorem original_counting :
    MainCountingStatement (1730833924012 / 1000000000000 : ℝ)
~~~

The proof uses the eight-prime full-grid argument. The older threshold follows from `original_counting_le`. The fifteen-prime-specific arithmetic estimates below remain available separately.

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
| Elimination and pricing | [EliminationRank](OddZetaCount/EliminationRank.lean), [DirectAllocation](OddZetaCount/DirectAllocation.lean), [AllPrices](OddZetaCount/AllPrices.lean) | The elimination rank and all aggregate coverage estimates |
| Totient moments | [FiniteMask](OddZetaCount/FiniteMask.lean), [MaskFactorization](OddZetaCount/MaskFactorization.lean), [TotientTail](OddZetaCount/TotientTail.lean), [MomentLimits](OddZetaCount/MomentLimits.lean) | For both caps, the scaled sums of φ and φ² converge to the actual constants. The uniform truncation error at prime cutoff N is at most k/(N−1) for moment k. |
| Rounded parameters | [ScaleParameters](OddZetaCount/ScaleParameters.lean), [CapParameters](OddZetaCount/CapParameters.lean) | Limiting rank, slope and variance. Both caps satisfy the required slope inequality for large B. |
| Interpolation | [GreedyAllocation](OddZetaCount/GreedyAllocation.lean), [NodeInterpolation](OddZetaCount/NodeInterpolation.lean) | The ten actual nodes and the price constraints for each row |
| Exceptional indices | [CutoffSize](OddZetaCount/CutoffSize.lean), [ExceptionPadding](OddZetaCount/ExceptionPadding.lean) | The cutoff fits the odd range. If the count is too small, the exceptional set can be extended inside that range. All other zeta values have a common positive integer denominator. |
| Probe determinant | [ProbeBudget](OddZetaCount/ProbeBudget.lean) | Integer completion of an injection, Gram volume and a bound on the sum of row exponents |
| Window limit | [ShiftedIntegral](OddZetaCount/ShiftedIntegral.lean), [WindowLimit](OddZetaCount/WindowLimit.lean) | A strict limiting inequality holds at a sufficiently large finite window |
| Rounding and passage to the normalized count | [ScaleTransfer](OddZetaCount/ScaleTransfer.lean), [CountingTransfer](OddZetaCount/CountingTransfer.lean) | Implications from the finite-scale inequality for the selected caps |

### The fixed-span proof

Write $s=2k+3$, $X=s^{2/3}/(\log s)^{1/3}$ and $B=\lfloor\beta X\rfloor$. For the eight-prime cap let $S_B$ be the selected scales and $V=Z^2/\gamma-W$ the variance of the actual products. [`finite_bound_of_pi_budget`](OddZetaCount/OriginalCounting.lean) proves that every fixed $\beta>0$ satisfying $(2V/3)\beta^3<\pi^2/8$ gives, eventually in $k$,

$$
|S_B| \le N_s+\lfloor\gamma B\rfloor+1.
$$

[FinalTransfer](OddZetaCount/FinalTransfer.lean) chooses $\beta$ strictly inside the feasible interval. The density limit then absorbs the rounding unit and yields an eventual lower bound strictly above the stated threshold.

1. [RationalChoice](OddZetaCount/RationalChoice.lean) chooses positive integers $a<\tau$ with $r=a/\tau$. The spans $H=an$ and $L=\tau n$ preserve this ratio exactly. [LimitGain](OddZetaCount/LimitGain.lean) shows that the available gain, $\mathrm{gridGain}(r,\tau,0)-5/\tau$, can exceed the cost by a strict margin.
2. With the spans fixed, choose $k$ sufficiently large. The [scale estimates](OddZetaCount/ScaleChoice.lean) and [loss bound](OddZetaCount/AllPrices.lean) now hold together. If the count is too small, [FullGridTransfer](OddZetaCount/FullGridTransfer.lean) pads the irrational indices within the actual odd range. Choose the elimination columns and the integer clearing factor for that cover.
3. Next take a sufficiently large even $n$. [DegreeChoice](OddZetaCount/DegreeChoice.lean) and [LossGrid](OddZetaCount/LossGrid.lean) use an allowance of $3B(n+2L)$ to obtain a single degree compatible with the root lattice and nonvanishing. [RootLattice](OddZetaCount/RootLattice.lean), [HeightLeading](OddZetaCount/HeightLeading.lean) and [HeightKernel](OddZetaCount/HeightKernel.lean) bound the covolume using the actual integer root equations and minor divisibility.
4. [KernelExistence](OddZetaCount/KernelExistence.lean) produces an injective integer matrix. [WindowUniform](OddZetaCount/WindowUniform.lean) controls the triangular row operations. [WindowSum](OddZetaCount/WindowSum.lean) bounds the logarithmic row sum by a finite telescoping argument. [RowSize](OddZetaCount/RowSize.lean) and [ExtraCost](OddZetaCount/ExtraCost.lean) include the arithmetic factors, rank defect and factorial cost.
5. [ProbeAssembly](OddZetaCount/ProbeAssembly.lean) applies the three bounds at the same $n$ with common normalization $(sn\tau)^2$. The strict margin contradicts [the determinant inequality](OddZetaCount/ProbeTransfer.lean). The original proof has no dependency on the independent project or on the output of the numerical scripts.

### Every fixed ratio

[AllProbes](OddZetaCount/AllProbes.lean) also proves the general statement `Round50.RealizesProbes (fun _ => 0)` from the earlier formulation. Its proof constructs probes for every positive $\beta$, including values outside the range of the final counting argument. [StrictSpan](OddZetaCount/StrictSpan.lean) bounds the limiting gain strictly below $\pi^2/8$ at each fixed $0<r<1$. The proof integrates over two strips and uses the mean of the logarithmic semicircle profile. [SpanExactLimit](OddZetaCount/SpanExactLimit.lean) controls the finite-span error. [DominatingSpan](OddZetaCount/DominatingSpan.lean) selects a longer integer window with at least the prescribed gain and no greater cost.

This gives `original_probe_construction` and `original_feasible`. The earlier reduction therefore also yields the count unconditionally through `counting_via_full_probes`. The two derivations share the same integral root lattice and probe estimates. [ExplicitCount](OddZetaCount/ExplicitCount.lean) states the bound for all sufficiently large odd cutoffs, spelling out the set of irrational values directly in the theorem type.

### Uniform bound and the finite list

[PriceLimits](OddZetaCount/PriceLimits.lean) proves the large-support estimate independently of any price-limit assumptions. It uses a [gap in the possible support sizes](OddZetaCount/StrongPoint.lean), a [triangular sum](OddZetaCount/SmallWeight.lean), a [count of scales in a terminal band](OddZetaCount/ScaleDifference.lean) and the [normalized weight limit](OddZetaCount/StrongSum.lean). See the [mathematical note](../advances/round50/large-support.md) for the proof.

The earlier theorem `Round50.counting_of_priceLimits_and_probes` required seventeen individual limits. The [layer argument](../advances/round50/layers.md) proves the necessary inequalities for all fifteen intermediate supports without assuming their exact limits. The unconditional theorem [Round50.eventual_all_clipped](OddZetaCount/ClippedProof.lean) covers every $q\ge4$ with the same cutoff and zero additive error.

All three allocation estimates now hold with zero additive error for sufficiently large cutoffs. The [unconditional loss theorem](OddZetaCount/AllPrices.lean) uses none of the external odd-zeta results. [The determinant argument](OddZetaCount/OriginalCounting.lean) uses this loss estimate through the actual probes.

### Short allocations

At $q=3$ the selected multiples for $m>B/6$ have multipliers in $1,2,3,4,5$. Their exact effect is given by [a piecewise affine tree](OddZetaCount/DirectTree.lean). [DirectIdentity](OddZetaCount/DirectIdentity.lean) identifies this tree with the unweighted price. Its integral averaged over the cap masks exceeds $89/1000$. The total loss from the omitted Euler factors is at most the difference of the masked and true first moments. The margin $0.089+Z_8/3>0.132281$ suffices.

At $q=2$ the [descending recursion](OddZetaCount/GreedyRecurrence.lean) follows from the original fold over the selected scales. The [ten-node interpolant](OddZetaCount/PriceCubic.lean) has a cubic lower bound. [EulerMoments](OddZetaCount/EulerMoments.lean) verifies the three moment comparisons for the actual primes from 23 through 100000 and proves the required weighted table ratio is strictly above one half. [PriceModelTransfer](OddZetaCount/PriceModelTransfer.lean) proves that a faithful tree model and ten rational integral bounds suffice to recover the greedy limit. The [closed formula](OddZetaCount/CellIdentity.lean) proves the actual greedy traversal agrees with a piecewise affine tree. The tree uses the mask of six primes from 5 through 19, the divisibility of the starting scale by 3 and its valuation at 2 truncated at two. The [six-cell sum](OddZetaCount/CellSum.lean) uses the exact densities of these cases. The [ten integrations](OddZetaCount/PriceMass9.lean) form a chain of modules, each checking six exact rational integral values against the tree using kernel reduction. The lower outputs from the original sweep are then proved as inequalities. [AllPrices](OddZetaCount/AllPrices.lean) combines these results with the Euler-weighted limit, with no input from a separate script.

The extra gate in the even case is the membership of $9m/2$. When $3m$ is selected, $3m/2$ would ordinarily use all its spare capacity. If $4$ divides $m$ and $9m/2$ is also selected, the price at $3m/2$ is instead zero. [GreedyThreeHalf](OddZetaCount/GreedyThreeHalf.lean) proves both branches. The charge at $5m/3$ vanishes when that source can occur. The resulting closed form is valid at all endpoints, including the exact lower cutoff $m=B/6$.

### Sliding windows

[ProbeZero](OddZetaCount/ProbeZero.lean) counts zeros of the shifted Cauchy transform. [WindowBasis](OddZetaCount/WindowBasis.lean) gives the finite rational span, including repeated poles. [SlidingKernel](OddZetaCount/SlidingKernel.lean) identifies the signed kernel with the factorial windows. [SlidingSummable](OddZetaCount/SlidingSummable.lean) proves convergence and nonvanishing for the specified numerator data. Its theorem `factorial_row_injective` proves injectivity for integer matrices whose action has the required row formula. [WindowIntegerization](OddZetaCount/WindowIntegerization.lean) clears the actual shifted rows and [WindowMatrix](OddZetaCount/WindowMatrix.lean) constructs an injective integer matrix from finite polynomial data. [GridProbe](OddZetaCount/GridProbe.lean) reduces the root and phase requirements. [RankWindow](OddZetaCount/RankWindow.lean) proves the finite window inequality from rank loss with an explicit rounding allowance. [KernelProbe](OddZetaCount/KernelProbe.lean) applies this inequality to the integral root kernel.

## Reproduction

From this directory run

~~~sh
lake exe cache get
lake build OddZetaCount OddZetaCount.AxiomAudit
~~~

The [axiom audit](OddZetaCount/AxiomAudit.lean) checks every declaration in the project namespace and prints selected dependencies. Check both the full type and its transitive axioms in a file importing `OddZetaCount`.

~~~lean
#check OddZetaCount.Round50.original_counting
#check OddZetaCount.Round50.odd_cutoff_explicit
#print axioms OddZetaCount.Round50.realizes_probes
#print axioms OddZetaCount.Round50.odd_cutoff_explicit
#print axioms OddZetaCount.Round50.original_counting
#print axioms OddZetaCount.Round50.original_counting_172553601
~~~

The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`.

## Independent proof

The [separate verifier](../independent/) compiles the same target statement against Lean 4.34.1 and an external theorem about every odd zeta value. This proof does not enter the original-method dependency graph. Its [workflow](https://github.com/janahesse580-star/odd-zeta-irrationality-count/actions/workflows/independent.yml) checks the closed numerical conclusions and the transitive axioms.
