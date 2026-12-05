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

## Reproduce the finite arithmetic

Use Python 3.10 or later. Run these from the repository root. The checkers and their sibling helper scripts use the standard library.

~~~sh
python advances/checks/odd-zeta-count-mean-private-check.py
python advances/checks/odd-zeta-count-smooth-private-check.py
python advances/checks/odd-zeta-count-round37-own-rank-defect-check.py
python advances/checks/odd-zeta-count-round37-capacity-matroid-check.py
python advances/checks/odd-zeta-count-round37-compact-cardinal-check.py
~~~

The first two commands check the rank budgets for the addendum and the original paper, respectively. The remaining commands check finite examples of the relative Smith factors, capacity cuts and cardinal interpolation. The proofs give the general statements. Rebuild either PDF with Tectonic.

~~~sh
tectonic -X compile --outdir advances advances/paper.tex
tectonic -X compile --outdir advances advances/growth-order.tex
~~~
