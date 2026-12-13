# Full-grid counting and relative Smith factors

Let $N_s$ count the irrational values among $\zeta(3),\zeta(5),\ldots,\zeta(s)$ for odd $s$. The 13 December 2026 supplement gives

$$
\liminf_{\substack{s\to\infty\\s\text{ odd}}}
\frac{N_s(\log s)^{1/3}}{s^{2/3}}>1.730833924012
$$

using the first eight primes, support order statistics, Möbius inversion and an interpolation over ten prices. Its argument uses the fixed-span estimates of the 7 December paper. The [verification guide](../README.md#round-50-checks) distinguishes finite arithmetic certificates from the formal Lean statements. The independent [OpenAI preprint](https://github.com/openai/math/blob/main/preprints/Algebraic-independence-of-odd-zeta-values-December-11-2026/README.md) reports a stronger conclusion using a different approach.

The [uniform large-support note](round50/large-support.md) treats $q\ge19$. The [layer argument](round50/layers.md) handles $4\le q\le18$. [AllPrices](../lean/OddZetaCount/AllPrices.lean) includes the cases $q=2,3$ and proves the combined rank-loss inequality. The [full-grid proof](../lean/OddZetaCount/OriginalCounting.lean) establishes the unconditional counting theorem.

## Papers and proof notes

| Result | Paper and reproducibility |
| --- | --- |
| **Round 50 · Support order statistics and Möbius inversion for full grids of odd zeta values** | [PDF](round50/round50.pdf), [LaTeX](round50/round50.tex), [Reading version](round50/round50.md), [Certificate](round50/odd-zeta-count-round50-opt.py) |
| **Full-grid bounds for irrational odd zeta values** | [7 December PDF](paper.pdf), [LaTeX](paper.tex), [fifteen-prime certificate](checks/odd-zeta-count-fifteen-prime-check.py) |
| **Deep relative Smith factors in rational-square root systems** | [PDF](growth-order.pdf), [LaTeX](growth-order.tex), [GitHub reading version](growth-order.md) |
| **Moving lower endpoint and early Hankel refinements** | [Window theorem, Taylor basis and lower-order terms](notes/odd-zeta-count-early-results.md) |

The counting paper covers the denominator bands and half-grid improvements in rounds 10–20, the fixed-span and full-grid methods in rounds 24–37, and the directed Euler estimates and larger cap sets through the fifteen-prime proof in round 48. It includes the exact arithmetic envelope and the round 49 overlap evaluation. It connects the [initial paper](../paper.pdf) to the [rounds 21–23 follow-up](../followup/paper.pdf). The progression in the common normalization includes the [closed fixed-span integral](notes/odd-zeta-count-fixed-span-limit.md), [full grids](notes/odd-zeta-count-all-full-grids.md), [weighted caps](notes/odd-zeta-count-weighted-caps.md) and [complete groups of related scales](notes/odd-zeta-count-smooth-private.md).

The revised relative Smith paper proves a capacity formula for the rational rank mechanism, a five-scale family with linearly deep factors, exact fixed-prime layer and cutoff formulas, and a joint unit minor on a single Newton degree band in a growing-prime family. Its [finite checks](checks/) use reduced rational roots and actual quotient directions.

## Root-grid addendum

For $p=5$, take the five scales $\{2,3,5,6,10\}$, eliminate the indices $3,5$, and use the half-window $T=5^k$ with $k\ge3$ and square degree $D=\lceil 13(T+2)/3\rceil$. The genuine joint system has full rational row rank. The rational rank loss in the truncated-degree model is zero. In the actual relative Smith quotient, with exponents $e_i$, the number with $e_i\ge1$ is $(T-1)/6$ for even $k$, and $(T-5)/6$ for odd $k$. For $k\ge4$, exactly 9 or 10 of these exponents are equal to one, respectively. The proof uses the first $5$-adic correction to Lucas interpolation. It also proves that the actual root factors can be removed in a computation truncated at precision $5^{k+3}$. [First layer and rational rank](notes/odd-zeta-count-round39-hankel.md) · [Exact second layer](notes/odd-zeta-count-round40-hankel.md) · [Rational arithmetic check](checks/odd-zeta-count-round40-hankel-check.py)

An independent construction uses the scales $2,\ldots,13$, $p=13$, and $T=13^r$. At square degree $(33T-1)/2$, it interpolates arbitrary integral values at the $45T$ compact roots while vanishing at the $12T$ own-denominator roots. For a specified square-residue selection at precision $13^{8T}$, sufficiently large $T$ rules out a common fixed eigenline at that degree. The construction uses the exact ranks of 23 finite shifted windows and Lucas interpolation across the residue classes. It gives an infinite family at fixed scales and prime. [Matrix-selection proof](notes/odd-zeta-count-round40-literature.md) · [Exact finite rank and denominator checks](checks/odd-zeta-count-round40-literature-check.py)

### The third Smith layer

In the five-scale family above, set $U=T/5$. For all $k\ge4$ the third layer has exactly

$$
\#\{i:e_i\ge3\}=
\begin{cases}
 (U-59)/6,&k\ \text{even},\\
 (U-61)/6,&k\ \text{odd}.
\end{cases}
$$

The calculation reduces the pairing at precision $125$ to twelve local matrices. The resulting left kernel consists of odd low-digit Mahler functions vanishing on two residue classes modulo six. This gives 11 and 94 factors at $T=625$ and $3125$, respectively. The third layer is asymptotically one fifth the size of the second. [Third-layer proof](notes/odd-zeta-count-round41-hankel.md) · [Exact local pairing check](checks/odd-zeta-count-round41-hankel-check.py)

### Dense true-root interpolation for growing primes

For each prime $p\ge31$, take $Q=p^a$ with $a\ge2$, $T=p^r$, $B=(Q-1)/2$ and square degree $D=(QT-1)/2$. There is a dense scale family with a genuine elimination at index $3$ whose own-root kernel interpolates arbitrary integral compact data, so the relative compact quotient vanishes identically. For $r\ge1$ a matrix interpolating one specified compact labeling has no common right eigenline over $\overline{\mathbb Q}_p$, and the degree is asymptotically optimal via the primitive orbit of a prime scale near $B$. [Construction and degree bound](notes/odd-zeta-count-round41-literature.md) · [Omission-pattern checks](checks/odd-zeta-count-round41-literature-check.py)

For every sufficiently large $p$, auxiliary compact scales extend this exact interpolation to $\nu=\lfloor p/1000\rfloor$ simultaneous eliminated indices $3,5,\ldots,2\nu+1$ at the same degree, handling every reduced denominator of the compact pivots (including proper divisors) with a selector admitting no common right eigenline; for $Q=p^2$ this covers $\asymp\sqrt B$ eliminated indices. [Multiple-elimination proof](notes/odd-zeta-count-round41-multiple-elimination.md) · [Exact pivot and correction checks](checks/odd-zeta-count-round41-multiple-elimination-check.py)

### One scale family across a prime band

For the actual weighted-cap family and any fixed $\delta>0$, take $L=\lfloor c_\delta\sqrt B\rfloor$, where $2c_\delta^2<\delta$. With the first $\lfloor L/10\rfloor$ odd indices starting at $3$ eliminated, the true own-root kernel has exactly the same compact integral image as the full source for every $p>L$, at any common window $T$ and square degree $D\ge\delta BT$. The argument transfers each $p$-divisible coordinate to its $p$-free part, then corrects the elimination residual on small divisor orbits. It applies even when the full compact image is unsaturated. The relative compact quotient is therefore zero across this prime band in the stated index regime. [Common-scale proof](notes/odd-zeta-count-round42-literature.md) · [Modular reconstruction checks](checks/odd-zeta-count-round42-literature-check.py)

### Low-degree remainders for the linear index regime

For the weighted-cap geometry with approximately $0.411136B$ arbitrary eliminated odd indices, freeze the $p$-divisible raw coordinates and take $T=p^k$. Simultaneous integer-valued division handles the high-degree elimination terms with bounded $p$-adic cost as $T$ grows. It reduces the remaining problem to individual remainders of degree below $0.214BT$, with at most $(0.0443+o(1))TB^2$ total coordinates. The recursion on unpivoted high orbits splits into blocks of size at most six. The coupled low-degree map still requires a rank or length estimate. [Remainder reduction](notes/odd-zeta-count-round42-elimination.md) · [Exact finite checks](checks/odd-zeta-count-round42-elimination-check.py)

### The fourth-layer pairing and a dual Padé model

The five-scale pairing modulo $625$ can be evaluated in packets of 25 residue disks. Its liftable right space has one scalar channel of growing dimension and two components of dimension at most ten. A coupled Padé system also gives an exact dual representation at every precision in the degree-truncated model. The real-root congruence transfers the result to the actual system through precision $5^{k+3}$. The global left-lift constraints still determine the fourth-layer rank. [Digital and Padé reductions](notes/odd-zeta-count-round42-hankel.md) · [Exact checks](checks/odd-zeta-count-round42-hankel-check.py)

### The fourth Smith layer

For the same five scales and all $k\ge4$, the growing component of the fourth pairing has rank zero. The two remaining components give $0\le N_3-N_4\le19$ for even $k$ and $0\le N_3-N_4\le20$ for odd $k$, where $N_j=\#\{i:e_i\ge j\}$ in this paragraph. Thus $N_4=T/30+O(1)$ in the genuine relative quotient. The exact fourth-layer counts at $T=625,3125,15625$ are $3,84,502$. [Fourth-layer proof](notes/odd-zeta-count-round43-hankel.md) · [Universal local pairing certificate](checks/odd-zeta-count-round43-hankel-local.py) · [Full pairing check](checks/odd-zeta-count-round43-hankel-check.py)

For all $k\ge5$, the two control components have now been computed exactly. One has rank 9 for even $k$ and 10 for odd $k$. The other has rank zero by duality. With $U=T/5$, this gives $N_4=(U-113)/6$ for even $k$ and $(U-121)/6$ for odd $k$. The first four layers give truncated length $2T/5-38$ or $2T/5-42$, respectively. [Exact fourth-layer formula](notes/odd-zeta-count-round44-hankel.md) · [Control pairing certificate](checks/odd-zeta-count-round44-hankel-check.py)

### Low remainders with the own-root degrees retained

An integral triangular change from scales to reduced-denominator orbits gives an exact intersection quotient for the genuine relative compact image. At fixed scales, prime and eliminated indices, reducing this quotient to simultaneous low remainders changes the truncated length by $O(T)$ uniformly in the truncation level. The low model retains the $D-T\varphi(d)$ degrees available on the own-root axes. For $p\ge5$, the factor of each genuine own-root orbit $d$ is congruent to $1$ modulo $p^{k+3v_p(d)}$ in its polynomial coefficients. [Orbit-coordinate proof](notes/odd-zeta-count-round43-own-remainder.md) · [Exact arithmetic checks](checks/odd-zeta-count-round43-own-remainder-check.py)

With the consecutive high-index pivots below, put $L=i_0-h>0$, where $h$ is the integral row normalization depth and $i_0$ is the first odd index. In the ambient quotient modulo $p^L$, the own-root contribution is generated by the prime denominator $p$ alone, giving at most $(p-1)T$ generators. Controlling the kernel of the map from the true relative quotient to this ambient quotient remains open. [Composite-axis repair](notes/odd-zeta-count-round43-own-remainder.md)

### Joint interpolation on selected low divisor orbits

For the six-cap dense family and consecutive odd eliminated indices, with $B^{1/2+\epsilon}\le p\le B^{1-\epsilon}$, a downward-closed pivot selection gives simultaneous integral interpolation at $\Omega(TpB)$ real-root rows on $\Omega(p)$ low divisor orbits while preserving all high and own-root vanishing. For arbitrary mixed odd indices a separate argument gives the rational rank lower bound $(0.00083+o(1))TB^2$ for the joint low map at the stated critical degree as $T/B\to\infty$. The remaining arithmetic problem is to control the Smith valuations on the whole low map across a growing range of primes. [Joint projection proof](notes/odd-zeta-count-round43-elimination.md) · [True-root packet and rank checks](checks/odd-zeta-count-round43-elimination-check.py)

### Intrinsic congruences and finite root packets

Let $L_c$ be the static lattice generated by the compact Jordan columns and $L$ the lattice generated by all columns. At square degree $D$, the genuine low-remainder projection has combined kernel and cokernel length at most $(D+1)\operatorname{length}(L/L_c)$. It is exact when $L=L_c$. If $p^e$ kills the static quotient, the own factors can be replaced by $1$ in the intrinsic depth-$P$ quotient for $P\le k+3-e$ when $p\ge5$. A two-sided bound for deeper Smith factor counts follows from the coefficient-wise valuations of those factors. [Static lattice and intrinsic comparison](notes/odd-zeta-count-round44-static-remainder.md) · [Exact integer-valued lattice checks](checks/odd-zeta-count-round44-static-remainder-check.py)

For $L=L_c$, a finite family of exact matrices on reduced rational intervals governs the first layer. For the six-cap family with $B=24$, $p=7$ and eliminated indices $5,7,\ldots,23$, the full genuine quotient is zero at $2D+1=29T$ for every $T=7^k$. With $2D+1=25T$ and $T=7^5$, it has between 72,429 and 76,468 positive finite Smith exponents. The first-layer chart extends to a two-sided comparison at precision $p^P$ using weighted local Mahler coefficients, with total length error at most $P^2uT$, where $u$ is the elimination-kernel dimension. In the $25T$ example, the marked charts give $N_2\ge993T/880-99$ and $N_3\ge1+2\lfloor T/168\rfloor$ for $k\ge5$. At $T=7^5$ the exact lower bounds are 18,966 and 201, respectively. [First-layer proof and examples](notes/odd-zeta-count-round44-elimination.md) · [Weighted comparison at higher precision](notes/odd-zeta-count-round44-packet-depth.md) · [Second- and third-layer lower bounds](notes/odd-zeta-count-round44-packet-examples.md) · [True rational packet checks](checks/odd-zeta-count-round44-packet-depth-check.py)

### Coarsened intrinsic layers and exact maximum depth

Coarsening the $p$-power window by $h\mid T$ reduces the weighted packet error to $J^2uT/h$ at precision $p^J$. Across rational phases one row changes at each reduced breakpoint. A delayed observation quotient at precision $p^J$ controls the genuine depth-$P$ quotient with error at most $\sum_{i=J-P+1}^{J}N_i(Y/L_Y)$, where $L_Y$ is the complete compact image. This allows intrinsic fixed-layer densities when the high Smith tail of the complete image has vanishing density. In the $B=24$, $p=7$, $2D+1=25T$ example, the complete compact cokernel is killed by $49$, so $J=P+2$ gives exact recovery and every intrinsic fixed-layer density exists. [Coarsening, delayed precision and the free-tail certificate](notes/odd-zeta-count-round45-elimination.md) · [Exact arithmetic](checks/odd-zeta-count-round45-elimination-check.py)

The same example has genuine maximum Smith exponent exactly $3$ for every $T=7^k$, $k\ge1$. The short inner charts modulo $7^4$ have fourth layer zero throughout all 88 open intervals and at the even zero packet. The third-layer marker at zero is nonzero. Eliminating the rows common to the open intervals gives the uniform lower bounds $N_2\ge(1039T-241)/264$ and $N_3\ge(17T-65)/264$. At $T=7^5$, the exact lower counts are 66,145 and 1,083. The total relative length lies between 139,657 and 229,404 in that window. [Common-row reduction and proof](notes/odd-zeta-count-round45-common-rows.md) · [Exact marked and inner packet checks](checks/odd-zeta-count-round45-common-rows.py)

At the larger complete signed cutoffs $27T-1$ and $28T-1$, taking the even part gives genuine elementary abelian $7$-groups. At $T=7^5$, their exact dimensions are 5,589 and 3,247, respectively. In both cases the dimension for every $T=7^k$, $k\ge1$, is a linear function of $T$ plus a bounded error determined by $T\bmod7920$. [Exact higher-degree counts](notes/odd-zeta-count-round45-common-rows.md#5-次数增加后的精确初等商)

At the intermediate signed cutoff $26T-1$, the genuine relative quotient has maximum Smith exponent exactly $2$ for every $T=7^k$, $k\ge1$. The inner lattice over a half-interval has two third-layer factors. Computing the deleted observation rows in its Smith coordinates gives zero third-layer factors in all 88 open charts. The zero charts give the same upper bound, and the marked even zero chart gives at least three second-layer factors. [Uniform depth-two proof](notes/odd-zeta-count-round46-l26-depth.md) · [Exact coordinate reductions](checks/odd-zeta-count-round46-l26-boundary.py)

### Own-root comparison at growing depth

In the integer-valued Newton basis the short own-root lattice is a graph. Let $B_d$ be the higher-degree part of multiplication by the own-root factor and let $e_d$ be the static defect of its Jordan column. At precision $p^P$, the difference between the actual and degree-only intrinsic quotient lengths is bounded by the sum of the lengths of $\operatorname{im}(B_d\bmod p^{P+e_d})$. The corresponding layer bound sums the minimum numbers of generators of those images. An exact factorial valuation from the Newton multiplication rule makes each image a finite boundary calculation. In the stated dense family with trivial static defect, this gives asymptotically negligible normalized errors for $P=o(TB)$. At $P=TB$ a triangular restriction shows the separate boundary charges reach the natural scale. [Boundary comparison theorem](notes/odd-zeta-count-round46-elimination.md) · [Exact boundary and mixed-defect checks](checks/odd-zeta-count-round46-elimination-check.py)

### Exact complete-block decomposition and fixed-grid profiles

At a signed cutoff $GU-1$ with $U$ a power of an odd prime, the first $G$ Newton coefficients on every disk of width $U$ are independent. For $U>1$ all higher coefficients vanish precisely through precision $p^{1+v_p(G)}$. At the next precision the first higher coefficient has an explicit formula in the top digit of the final global Newton block. This gives the least amount of coarsening needed for independent local blocks before taking the even part. [Decomposition and sharpness](notes/odd-zeta-count-round47-packet-sharpness.md) · [Direct finite differences](checks/odd-zeta-count-round47-packet-sharpness.py)

For $B=24$, $p=7$, $T=7^k$ and signed cutoff $LT-1$, the first three genuine relative layer densities $\lim_{k\to\infty}N_i/T$ are $(91/20,4217/990,1171/3960)$ at $L=25$ and $(1037/880,1,0)$ at $L=26$. At $T=7^5$ the respective exact layer counts are $(76468,71589,4969)$ and $(19806,16807,0)$. At $L=26$ the identity $N_2=T$ holds for every $k\ge1$. The proof gives a finite periodic formula for each layer. [Exact relative Smith profiles](notes/odd-zeta-count-round47-full-law.md) · [Common-quotient reconstruction](checks/odd-zeta-count-round47-full-law.py)

For the same family the least square degree at which the genuine short image is surjective is $\lfloor(677T-24)/48\rfloor$. One degree lower, the genuine relative quotient is elementary abelian of dimension two for $k=1,2,3$ and dimension one for $k\ge4$. A base-$7$ phase recurrence with digits $1,3$ and an exact two-cycle proves the formula for every window. [Sharp saturation threshold](notes/odd-zeta-count-round47-fractional-threshold.md) · [Exact phase-state cycle](checks/odd-zeta-count-round47-fractional-cycle.py)

### Rational obstruction from compact pivot tracks

For the fixed six-prime cap family, the pure degree-shortening capacity vanishes for every sufficiently large own prime, uniformly in the distinct eliminated odd indices. The same argument gives a strict coefficient-span gap. This concerns rational rank. The companion notes compute exact static Smith exponents for consecutive odd indices under class-balance hypotheses, bound the orbit support needed for deep true relative characters, and give full-layer interpolation bounds when the block degree and cycle conditions hold. [Zero capacity](notes/odd-zeta-count-round38-elimination.md) · [Static exponents](notes/odd-zeta-count-round39-elimination.md) · [Deep dual support](notes/odd-zeta-count-round40-elimination.md) · [Block interpolation](notes/odd-zeta-count-round41-elimination.md)

Suppose $p^2>B$, $T\ge p$, the number of arbitrary distinct eliminated odd indices is proportional to $B$, and the degree is $O(TB)$. A nonzero polynomial in the own-boundary residual span needs $\Omega(TBp)$ nonzero compact pivot evaluations. Exact representation using compact root kernels requires $\Omega(\min(T,B))$ nonpivot axes. The statements concern rational matching. The proof gives explicit bounds from actual divisor supports and a shifted Casoratian. [Compact pivot obstruction and scope](notes/odd-zeta-count-round47-pivot-obstruction.md)

### Scalar interpolation and the joint deep quotient

For a single compact denominator $d\le B$ with $p^2>B$, the saturation defect of the full signed scalar evaluation at a complete degree block is killed by $p^{O_\epsilon(B^\epsilon)}$, uniformly in $T=p^k$. The proof selects roots by rounding populations at every residue level and uses balanced Lagrange cardinals. In the dense prime band the sum of the scalar lengths is $o(TB^2)$. The exact sequence for the complete observation quotient therefore confines its deep layers to a sublinear shift of the corresponding joint elimination layers. [Balanced compact cardinals](notes/odd-zeta-count-round48-balanced-cardinals.md) · [Exact residue and valuation checks](checks/odd-zeta-count-round48-balanced-cardinals.py)

In the consecutive odd-index chart, the composite own-boundary directions have explicit static Smith exponents. Restricted to one complete Newton degree band, their saturation injects modulo $p$ into the true compact pivot evaluations, giving a unit minor of rank $\Theta(TB^2/p)$ in the dense family, while the original directions carry the exact static exponents repeated on each copy of the band basis. [Static exponents and the isolated degree band](notes/odd-zeta-count-round49-elimination.md) · [Exact finite checks](checks/odd-zeta-count-round49-elimination-check.py)

### Higher-layer cutoff at every seven-power window

For the fixed $B=24,p=7$ root family, the minimum square degree for the short absolute quotient to be killed by $7$ is $(\lfloor2221T/84\rfloor-1)/2-3\,\mathbf 1_{\{k=2\}}$, where $T=7^k$ and $k\ge1$. The computation keeps the late Newton columns in each Smith component modulo $49$. Their finite phase-state recurrence proves the formula for every window. The finite-state proof yields rational asymptotic cutoff ratios for fixed phase families and precision $2\le P<p$ under the stated hypotheses. [Higher-layer threshold and phase recurrence](notes/odd-zeta-count-round48-fractional-depth.md) · [Even phase cycle](checks/odd-zeta-count-round48-even-depth.py)

At precision $343$, a ten-step recurrence of canonical dual modules gives the exact minimum square degree for annihilation by $49$. It is $\lfloor 14011\cdot7^k/1078\rfloor-\mathbf1_{\{k=2\}}$ for every $k\ge0$. The limiting ratio of complete column count to window width is $14011/539$. [Exact higher-layer cutoff](notes/odd-zeta-count-round49-hankel.md) · [Signed cycle](checks/odd-zeta-count-round49-hankel-dual.py) · [Even cycle and direct evaluation](checks/odd-zeta-count-round49-hankel-even.py)

## Mean-tail addendum

The argument gives the stronger bound

$$
\liminf_{\substack{s\to\infty\\s\text{ odd}}}
\frac{N_s(\log s)^{1/3}}{s^{2/3}}>1.72534740.
$$

In the [complete smooth-component budget](notes/odd-zeta-count-smooth-private.md), each exact discount is a signed sum of positive-part functions. On a fixed component interval and divisibility mask, write the normalized weight as $ftY$, where $0<Y\le1$ is the tail of the totient ratio. For $x,a\ge0$, convexity on $[0,1]$ gives

$$
(xY-a)_+\le Y(x-a)_+.
$$

The conditional mean of $Y$ is bounded above by the finite product

$$
\mu_+=\prod_{\substack{p\le 997\ {\rm prime}\\p\notin\mathcal P_{\rm trim}}}(1-p^{-2}),
$$

where $\mathcal P_{\rm trim}$ comprises the primes up to $31$. The fixed mask excludes those primes from $Y$. The same mean applies after imposing the exact $2,3$-part, since the remaining primes are coprime to that condition. For any negative hinge coefficient, we therefore use $\mu_+(x-a)_+$ as the upper bound for its hinge, with an outward rational rounding of $\mu_+$. Positive hinges still use Jensen's inequality with the lower mean. This applies to both the complete groups and the retained pair, triple and four-scale discounts outside them. The disjoint grouping is the one in the original proof, and the resulting bounds can be compared to the earlier private budget separately at every price.

Take $c=43/100$, $\gamma=8343/25000$ and cap primes $2,3,5,7,11,13$. Use the existing continuous support criterion with refinement floor $1/10$. The [addendum checker](checks/odd-zeta-count-mean-private-check.py) covers the necessary region with 2,105 accepted and 405 excluded rational rectangles. Its least normalized accepted margin exceeds $7.49\cdot10^{-8}$. A rational comparison of the cubes gives the strict coefficient interval $(1.72534740,1.72534759)$.

## Balanced-price addendum

The counting bound improves further to

$$
\liminf_{\substack{s\to\infty\\s\text{ odd}}}
\frac{N_s(\log s)^{1/3}}{s^{2/3}}>1.72536404.
$$

To bound a negative hinge, replace the totient tail by its product $Y_0$ over tail primes through 997. Monotonicity gives an upper bound. Let $\overline\mu$ bound $\mathbb E[Y_0]$ from above and let $V$ bound $\mathbb E[(1-Y_0)^2]$ from above, both using directed rational rounding. For $b>a\ge0$,

$$
(bY_0-a)_+ = bY_0-a+\bigl(b(1-Y_0)-(b-a)\bigr)_+
\le bY_0-a+\frac{b^2(1-Y_0)^2}{4(b-a)}.
$$

If $b\ge(1+\rho)a$, the expected hinge is at most $b(\overline\mu+(1+\rho)V/(4\rho))-a$. On each original interval $b=ft$, compare this affine bound with $\overline\mu(b-a)_+$ and integrate where it is smaller. The resulting moment bound also applies directly to the private interval from the shared endpoint to the full endpoint. The finite masks, the positive-hinge estimates and the disjointness of the component charges come from the preceding proofs.

In the full shared-weight branch write the private affine score as

$$
P_\lambda(x)=\left(1-\frac{\gamma\lambda}{z_-}\right)x
             -\frac{C(\lambda)}{z_-},
$$

where $z_-$ is the rational lower bound on the normalized weight and $C(\lambda)$ is the corrected private cost. Add the single price $\lambda=z_-/(2\gamma)$ to the grid. Its slope is exactly $1/2$, so for $x+2y\ge1$ the score $P_\lambda(x)+y$ is bounded below by $1/2-C(\lambda)/z_-$. This gives a direct test on the transition between the support bounds.

For $c=43/100$, $\gamma=333803/1000000$, and the same six cap primes and refinement floor $1/10$, the [exact checker](checks/odd-zeta-count-balanced-private-check.py) accepts 11,202 rational rectangles and excludes 2,352. The least accepted margin exceeds $3.70\cdot10^{-8}$. Rational cube comparisons give the strict coefficient interval $(1.72536404,1.72536423)$.

## Euler-tail addendum

The counting bound improves to

$$
\liminf_{\substack{s\to\infty\\s\text{ odd}}}
\frac{N_s(\log s)^{1/3}}{s^{2/3}}>1.72540225.
$$

Keep the same masks and the same decomposition into signed hinge integrals. Write $Y=Y_0R$, where $Y_0$ uses the unmasked primes through 997 and $R$ uses the remaining primes. For a finite set of primes the divisibility states are independent in the limiting density by the Chinese remainder theorem, also after the original mask and smooth-core conditions. The infinite product limit follows from the mean tail bound $\sum_{p>K}p^{-2}$ and the Lipschitz bound of the hinge in its weight.

Start the two finite product distributions at $1$. At a prime $p$, leave a state unchanged with probability $1-1/p$. In the other branch multiply by $1-1/p$ and round onto the grid of step $1/50000$, down or up respectively. For each fixed mask of included primes, induction gives $Y^-\le Y_0\le Y^+$. The transitions use integer probability numerators with common denominator $\prod p$, giving 23,504 lower states and 23,367 upper states.

Let $r_-\le\mathbb E R\le r_+$ be the outward rational ratios of the full and finite Euler means. Jensen's inequality for $R$ conditional on the finite factors gives the lower estimate. The chord bound $(bz-a)_+\le z(b-a)_+$ for $z\in[0,1]$ gives the upper estimate. For $b,a\ge0$ the resulting bracket is

$$
\mathbb E[(br_-Y^--a)_+]
\ \le\ \mathbb E[(bY-a)_+]\ \le\ r_+\mathbb E[(bY^+-a)_+].
$$

For $b=ft$ the interval integral needs only three suffix sums for the directed product distribution. At an endpoint $t$, put $x=a/(ft)$ and let $M_j(x)$ be the sum of probability times $y^j$ over states $y>x$. The antiderivative is

$$
\frac{ft^2}{2}\bigl(M_1(x)-2xM_0(x)+x^2M_{-1}(x)\bigr).
$$

The checker rounds every suffix sum outward and reverses its rounding direction for each subtraction. It applies the upper integral to the private cost and negative hinges, and the lower integral to positive hinges in each saving term. The earlier price $z_-/(2\gamma)$ is kept. Thus the only change in the rank proof is a stronger certified private envelope.

At $c=43/100$ and $\gamma=166997/500000$, with the same cap primes and refinement floor, the [exact verifier](checks/odd-zeta-count-euler-tail-check.py) accepts 6,709 rational rectangles and excludes 1,359. The least normalized accepted margin exceeds $9.14\cdot10^{-7}$. Rational comparisons of the cubes give the strict coefficient interval $(1.72540225,1.72540243)$.

## Deeper smooth-core and support addendum

The strict lower bound becomes

$$
\liminf_{\substack{s\to\infty\\s\text{ odd}}}
\frac{N_s(\log s)^{1/3}}{s^{2/3}}>1.72546632.
$$

For the complete private groups, write each scale as $ma$, where $m$ has prime factors only $2,3$ and $(a,6)=1$. Extend the complete groups from $a\ge B/20$ to $a\ge B/100$. The denominators charged within each group still satisfy $d>B/5$, so every possible support multiplier is at most four, preserving the same prime-to-six part. The scope of the old exterior discounts is reduced to $a<B/100$ by partitioning its integrals at the new cut points $d/B=m/100$. The exact density of a fixed smooth part is $(1-1/2)(1-1/3)/m$, times the remaining mask density. Thus each private discount is charged in one group or in the remaining exterior region.

For the remaining support check, let $S$ be the normalized upper bound for total shared weight, and let $b+x/2$ be the private line at the balanced price. Points still requiring verification satisfy $b+x/2+y<S$. Write $U=2(S-b)$. In a rectangle with upper coordinates $x_1,y_1$, the support budget for $q\ge2$ uses the bound

$$
x+qy\le\min\{x_1+qy_1,U+(q-2)y_1\}.
$$

For $q=1$ the bound is $\min\{x_1+y_1,(x_1+U)/2\}$. Both follow by intersecting the rectangle with $x+2y\le U$ before estimating the linear support charge. The adjusted upper bound replaces $x_1+qy_1$ only in the slack for the continuous support cutoff. This retains the fixed positive reserve and the same charge inequalities.

Use $c=10917/25000$, $\gamma=68289/200000$, cap primes $2,3,5,7,11,13$, the directed Euler-tail hinge bounds, and refinement floor $1/10$. The [exact verifier](checks/odd-zeta-count-deeper-core-check.py) accepts 647 rational rectangles and excludes four. The least normalized accepted margin exceeds $5.80\cdot10^{-11}$, and rational cube comparisons give the strict interval $(1.72546632,1.72546651)$ for the resulting coefficient.

## Expanded cap-prime addendum

The strict counting bound is

$$
\liminf_{\substack{s\to\infty\\s\text{ odd}}}
\frac{N_s(\log s)^{1/3}}{s^{2/3}}>1.72552988.
$$

The cap filter uses the eleven primes $2,3,5,7,11,13,17,19,23,29,31$. Each of the $2^{11}$ divisibility masks has its exact density by the Chinese remainder theorem, and its cap weight is the product of the corresponding totient factors. The smooth components still use only the $2,3$ part. The Euler-tail integration conditions on all primes through $31$, so it applies to this full cap filter. Use $c=4361/10000$ and $\gamma=86523/250000$ with the preceding support cutoff and refinement floor $1/10$. The [exact verifier](checks/odd-zeta-count-expanded-caps-check.py) accepts 1,335 rational rectangles and excludes five. Its least normalized accepted margin exceeds $4.24\cdot10^{-10}$. Rational cube comparisons bound the resulting coefficient in $(1.72552988,1.72553008)$.

## Larger Euler conditioning set

Add $37$ to both the cap filter and the Euler conditioning set. The product tails exclude exactly the primes already counted in the divisibility masks, with the same outward rounding and the same support cutoff. For $c=4361/10000$ and $\gamma=138583/400000$, the resulting coefficient is strictly in $(1.72553223,1.72553243)$. The exact rank check accepts 1,775 rational rectangles, excludes five and has least positive normalized margin exceeding $2.26\cdot10^{-10}$. [Larger conditioning certificate](checks/odd-zeta-count-larger-trim-check.py)

## Thirteen cap primes

Include $41$ in the cap filter and the Euler conditioning set. With $c=4363/10000$ and $\gamma=216858/625000$, the counting coefficient is strictly greater than $1.72553385$. The extended support refinement starts at $v_1=1/40$, has lowest left endpoint $1/80$, and retains the overlap saving already proved at each grid endpoint. The directed hinge costs use upper chords on a separate price grid. The exact check accepts 1,237 rectangles, including 57 closed by the additional support cutoffs, and excludes five. [Proof and parameters](notes/odd-zeta-count-thirteen-prime.md) · [Exact rank and coefficient checks](checks/odd-zeta-count-thirteen-prime-check.py)

## Fourteen cap primes

Include $43$ in both the cap filter and the Euler conditioning set. Use $c=4363/10000$ and $\gamma=1736203/5000000$. The counting coefficient is strictly greater than $1.72553498$. The exact rank proof accepts 1,319 rectangles, of which 60 use the additional support cutoffs, and excludes five. Rational cube comparisons give the interval $(1.72553498,1.72553519)$. [Proof and parameters](notes/odd-zeta-count-fourteen-prime.md) · [Exact verification](checks/odd-zeta-count-fourteen-prime-check.py)

## Fifteen cap primes

Include $47$ in the cap filter and the Euler conditioning set. With $c=4363/10000$ and $\gamma=34746519/100000000$, the strict counting coefficient exceeds $1.72553601$. The rank proof accepts 1,455 rectangles, excludes five and uses 65 additional cutoff choices. Exact cubes give the interval $(1.72553601,1.72553622)$. [Proof and parameters](notes/odd-zeta-count-fifteen-prime.md) · [Exact verification](checks/odd-zeta-count-fifteen-prime-check.py)

Under the positive-slope constraint alone, the Euler arithmetic coefficient envelope has a closed formula for every conditioning set. As the set exhausts the primes, its limit lies in $(1.73723,1.73725)$. The change from adjoining a prime $p$ is $O(p^{-2})$. The global rank inequalities determine which parameter values yield counting bounds. [Exact arithmetic envelope](notes/odd-zeta-count-round48-cap-tail.md)

## Exact aggregation of overlap costs

For fixed support cutoffs, the overlap saving is affine in the reciprocal cap weight between endpoint crossings. Summing the mask density and its first moment on each interval evaluates the original rational sum exactly. The optional test compares all twelve entries at one cutoff using sixteen cap primes, and observes the same positive savings as the original summation. [Proof](notes/odd-zeta-count-round49-support-sweep.md) · [Exact comparison](checks/odd-zeta-count-round49-support-sweep.py)

## Reproduce the finite arithmetic

Use Python 3.10 or later. Run these from the repository root. The fourth-layer, Padé, joint-pairing, interval and grouped-packet checkers, including `--free-tail`, use NumPy for blocked exact arithmetic. The other commands listed here use the standard library.

~~~sh
python advances/checks/odd-zeta-count-fifteen-prime-check.py
python advances/checks/odd-zeta-count-fourteen-prime-check.py
python advances/checks/odd-zeta-count-thirteen-prime-check.py
python advances/checks/odd-zeta-count-larger-trim-check.py
python advances/checks/odd-zeta-count-expanded-caps-check.py
python advances/checks/odd-zeta-count-deeper-core-check.py
python advances/checks/odd-zeta-count-euler-tail-check.py
python advances/checks/odd-zeta-count-balanced-private-check.py
python advances/checks/odd-zeta-count-mean-private-check.py
python advances/checks/odd-zeta-count-smooth-private-check.py
python advances/checks/odd-zeta-count-round37-own-rank-defect-check.py
python advances/checks/odd-zeta-count-round37-capacity-matroid-check.py
python advances/checks/odd-zeta-count-round37-compact-cardinal-check.py
python advances/checks/odd-zeta-count-round39-hankel-search.py
python advances/checks/odd-zeta-count-round40-hankel-check.py
python advances/checks/odd-zeta-count-round40-literature-check.py
python advances/checks/odd-zeta-count-round41-hankel-check.py
python advances/checks/odd-zeta-count-round41-literature-check.py
python advances/checks/odd-zeta-count-round41-multiple-elimination-check.py
python advances/checks/odd-zeta-count-round42-literature-check.py
python advances/checks/odd-zeta-count-round42-elimination-check.py
python advances/checks/odd-zeta-count-round42-hankel-check.py
python advances/checks/odd-zeta-count-round43-own-remainder-check.py
python advances/checks/odd-zeta-count-round43-elimination-check.py
python advances/checks/odd-zeta-count-round43-hankel-local.py
python advances/checks/odd-zeta-count-round43-hankel-check.py 625
python advances/checks/odd-zeta-count-round43-hankel-check.py 3125
python advances/checks/odd-zeta-count-round43-hankel-check.py 15625 --controls
python advances/checks/odd-zeta-count-round44-static-remainder-check.py
python advances/checks/odd-zeta-count-round44-hankel-check.py
python advances/checks/odd-zeta-count-round44-elimination-check.py 24 7 --cutoff 25 --all --weight-certificate
python advances/checks/odd-zeta-count-round44-elimination-check.py 24 7 --cutoff 25 --all --unrestricted
python advances/checks/odd-zeta-count-round44-elimination-check.py 24 7 --cutoff 29 --all
python advances/checks/odd-zeta-count-round44-elimination-check.py 36 11 --cutoff 39 --all
python advances/checks/odd-zeta-count-round44-elimination-deeper-check.py
python advances/checks/odd-zeta-count-round44-packet-depth-check.py
python advances/checks/odd-zeta-count-round44-packet-examples.py --top --precision 3
python advances/checks/odd-zeta-count-round44-packet-examples.py --grouped-third --include-open
python advances/checks/odd-zeta-count-round45-elimination-check.py --free-tail
python advances/checks/odd-zeta-count-round45-common-rows.py --group 7 --precision 2
python advances/checks/odd-zeta-count-round45-common-rows.py --group 7 --precision 3
python advances/checks/odd-zeta-count-round45-common-rows.py --group 7 --precision 4 --upper-layer
python advances/checks/odd-zeta-count-round45-common-rows.py --group 7 --precision 2 --upper-layer --cutoff 27
python advances/checks/odd-zeta-count-round45-common-rows.py --cutoff 27 --exact-first-layer
python advances/checks/odd-zeta-count-round45-common-rows.py --cutoff 28 --exact-first-layer
python advances/checks/odd-zeta-count-round46-l26-boundary.py --group 343 --exact
python advances/checks/odd-zeta-count-round46-l26-boundary.py --zeros
python advances/checks/odd-zeta-count-round45-l26-depth.py --lower
python advances/checks/odd-zeta-count-round46-elimination-check.py
python advances/checks/odd-zeta-count-round47-packet-sharpness.py
python advances/checks/odd-zeta-count-round47-full-law.py
python advances/checks/odd-zeta-count-round47-full-law.py --cutoff 26
python advances/checks/odd-zeta-count-round47-full-law.py --group 7 --zero-only --check-direct
python advances/checks/odd-zeta-count-round47-fractional-cycle.py
python advances/checks/odd-zeta-count-round48-balanced-cardinals.py
python advances/checks/odd-zeta-count-round48-even-depth.py --steps 8
python advances/checks/odd-zeta-count-round48-even-depth.py --verify-direct
python advances/checks/odd-zeta-count-round48-cap-tail.py
~~~

The first ten commands check the rank budgets for the counting addenda and the original counting paper. The remaining commands check the root-lattice certificates and their finite instances. At $T=15625$, the local certificate supplies the zero rank of the growing component and `--controls` computes the two bounded components. Rebuild either PDF with Tectonic.

~~~sh
tectonic -X compile --outdir advances advances/paper.tex
tectonic -X compile --outdir advances advances/growth-order.tex
~~~
