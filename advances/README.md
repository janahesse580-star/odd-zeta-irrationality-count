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
| **Individual $\zeta(7)$ research** | [Research overview, proved results and certificates](zeta7/README.md) |

The counting paper covers the denominator bands and half-grid improvements in rounds 10–20, then the fixed-span and full-grid methods in rounds 24–37. It connects the [initial paper](../paper.pdf) to the [rounds 21–23 follow-up](../followup/paper.pdf). The progression in the common normalization includes the [closed fixed-span integral](notes/odd-zeta-count-fixed-span-limit.md), [full grids](notes/odd-zeta-count-all-full-grids.md), [weighted caps](notes/odd-zeta-count-weighted-caps.md) and [complete groups of related scales](notes/odd-zeta-count-smooth-private.md).

The relative Smith paper proves a capacity formula for the rational rank mechanism, a five-scale family with linearly deep factors, and a logarithmic upper bound under triangular interpolation hypotheses. Its [finite checks](checks/) use reduced rational roots and actual quotient directions. An estimate on dense grids across enough primes is still needed to change the counting order.

The [individual-value record](zeta7/README.md) includes the published four-value theorem covering $\zeta(7),\zeta(9),\zeta(11),\zeta(13)$, exclusion of reduced denominators up to $10^{55}$ for $\zeta(7)$, and the proved scope of each remaining approach. The irrationality of $\zeta(7)$ remains open.

## Reproduce the finite arithmetic

Use Python 3.10 or later. Run these from the repository root. All four checkers and their sibling helper scripts use the standard library.

~~~sh
python advances/checks/odd-zeta-count-smooth-private-check.py
python advances/checks/odd-zeta-count-round37-own-rank-defect-check.py
python advances/checks/odd-zeta-count-round37-capacity-matroid-check.py
python advances/checks/odd-zeta-count-round37-compact-cardinal-check.py
~~~

The first command checks the rank budget and verifies that the closed coefficient is in the strict interval $(1.72534339,1.72534358)$. The remaining commands check finite examples of the relative Smith factors, capacity cuts and cardinal interpolation. The proofs give the general statements. Rebuild either PDF with Tectonic.

~~~sh
tectonic -X compile --outdir advances advances/paper.tex
tectonic -X compile --outdir advances advances/growth-order.tex
~~~
