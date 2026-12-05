# Full-grid counting and relative Smith factors

Let $N_s$ be the number of irrational values among $\zeta(3),\zeta(5),\ldots,\zeta(s)$ for odd $s$. The counting paper proves

$$
\liminf_{\substack{s\to\infty\\s\text{ odd}}}
\frac{N_s(\log s)^{1/3}}{s^{2/3}}>1.72534339.
$$

## Papers and proof notes

| Result | Paper and reproducibility |
| --- | --- |
| **Full-grid bounds for irrational odd zeta values** | [PDF](paper.pdf), [LaTeX](paper.tex), [final rational certificate](checks/odd-zeta-count-smooth-private-check.py) |
| **Deep relative Smith factors in rational-square root systems** | [PDF](growth-order.pdf), [LaTeX](growth-order.tex), [GitHub reading version](growth-order.md) |

The counting paper covers the denominator bands and half-grid improvements in rounds 10–20, then the fixed-span and full-grid methods in rounds 24–37. It connects the [initial paper](../paper.pdf) to the [rounds 21–23 follow-up](../followup/paper.pdf). The progression in the common normalization includes the [closed fixed-span integral](notes/odd-zeta-count-fixed-span-limit.md), [full grids](notes/odd-zeta-count-all-full-grids.md), [weighted caps](notes/odd-zeta-count-weighted-caps.md) and [complete groups of related scales](notes/odd-zeta-count-smooth-private.md).

The relative Smith paper proves a capacity formula for the rational rank mechanism, a five-scale family with linearly deep factors, and a logarithmic upper bound under triangular interpolation hypotheses. Its [finite checks](checks/) use reduced rational roots and actual quotient directions. An estimate on dense grids across enough primes is still needed to change the counting order.

## Root-grid addendum

For $p=5$, take the five scales $\{2,3,5,6,10\}$, eliminate the indices $3,5$, and use the half-window $T=5^k$ with $k\ge3$ and square degree $D=\lceil 13(T+2)/3\rceil$. The genuine joint system has full rational row rank. The rational rank loss in the truncated-degree model is zero. In the actual relative Smith quotient, with exponents $e_i$, the number with $e_i\ge1$ is $(T-1)/6$ for even $k$, and $(T-5)/6$ for odd $k$. For $k\ge4$, exactly 9 or 10 of these exponents are equal to one, respectively. The proof uses the first $5$-adic correction to Lucas interpolation. It also proves that the actual root factors can be removed in a computation truncated at precision $5^{k+3}$. [First layer and rational rank](notes/odd-zeta-count-round39-hankel.md) · [Exact second layer](notes/odd-zeta-count-round40-hankel.md) · [Rational arithmetic check](checks/odd-zeta-count-round40-hankel-check.py)

An independent construction uses the scales $2,\ldots,13$, $p=13$, and $T=13^r$. At square degree $(33T-1)/2$, it interpolates arbitrary integral values at the $45T$ compact roots while vanishing at the $12T$ own-denominator roots. For a specified square-residue selection at precision $13^{8T}$, sufficiently large $T$ rules out a common fixed eigenline at that degree. The construction uses the exact ranks of 23 finite shifted windows and Lucas interpolation across the residue classes. It gives an infinite family at fixed scales and prime. [Matrix-selection proof](notes/odd-zeta-count-round40-literature.md) · [Exact finite rank and denominator checks](checks/odd-zeta-count-round40-literature-check.py)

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

## Reproduce the finite arithmetic

Use Python 3.10 or later. Run these from the repository root. The checkers and their sibling helper scripts use the standard library.

~~~sh
python advances/checks/odd-zeta-count-balanced-private-check.py
python advances/checks/odd-zeta-count-mean-private-check.py
python advances/checks/odd-zeta-count-smooth-private-check.py
python advances/checks/odd-zeta-count-round37-own-rank-defect-check.py
python advances/checks/odd-zeta-count-round37-capacity-matroid-check.py
python advances/checks/odd-zeta-count-round37-compact-cardinal-check.py
python advances/checks/odd-zeta-count-round39-hankel-search.py
python advances/checks/odd-zeta-count-round40-hankel-check.py
python advances/checks/odd-zeta-count-round40-literature-check.py
~~~

The first three commands check the rank budgets for the two counting addenda and the original counting paper. The remaining commands check finite instances of the root-lattice results. The proofs give the general statements. Rebuild either PDF with Tectonic.

~~~sh
tectonic -X compile --outdir advances advances/paper.tex
tectonic -X compile --outdir advances advances/growth-order.tex
~~~
