# A uniform loss estimate for every support size at least 19

This note simplifies the large-support estimate in Section 4 of the [Round 50 paper](round50.md). The earlier proof uses a separate integral calculation through support size 63. Here only sizes 4 through 18 require that step. The bound below holds with zero additive error for every sufficiently large scale cutoff. One cutoff works simultaneously for all integers $q\ge19$.

**Update.** The [layer argument](layers.md) now covers all fifteen intermediate sizes. The reduction below explains the earlier step.

Let $S_B$ be the eight-prime cap with $c=396157/10^6$. For $m\in S_B$, put $w_m=\varphi(m)/B$. Let $t_m$ be the number of multiples of $m$ in $S_B$ and $z_B=\sum_{m\in S_B}w_m$. We prove

$$
 L(B,q):=\sum_{m\in S_B}\left(w_m-c(1-t_m/q)_+\right)_+\le \frac{z_B}{q}.
$$

## Only two ranges can contribute

Fix $q\ge19$ and suppose that the summand at $m$ is positive. Write $t=t_m$. Since $mt\le B$ and $w_m\le m/B$, we have $tw_m\le1$. In the range $3\le t\le q-3$ this implies

$$
 q>ct(q-t)\ge 3c(q-3)\ge q.
$$

The middle inequality follows from $(t-3)(q-3-t)\ge0$. The last follows from $48c>19$ and $q\ge19$. This contradiction leaves two cases.

* If $t\ge q-2$, then $m/B\le1/(q-2)\le9/(8q)$. Bound its loss by $m/B$.
* If $t\le2$, take $T=\lfloor(1-2/q)B\rfloor$. We have $w_m>c(1-2/q)$, so $m\notin S_T$ since $\varphi(m)\le cT$ there. Also $w_m\le c$ and hence the loss is at most $2c/q\le4/(5q)$.

The pointwise implication is proved in [StrongPoint.lean](../../lean/OddZetaCount/StrongPoint.lean).

## Counting the terminal band

Put $R=2\cdot3\cdot5\cdot7\cdot11\cdot13\cdot17\cdot19=9699690$. For $0\le T\le B$ we have

$$
 |S_B\setminus S_T|\le B-T+R.
$$

Indeed choose the smallest positive multiple $W$ of $R$ exceeding $B-T$. If two distinct elements $m<n$ of the difference have the same residue modulo $W$, they have the same conditioning factor $f$. Write $u=\min(1,c/f)$. Membership gives $Tu<m<n\le Bu$, so $n-m<(B-T)u\le B-T<W$, a contradiction. Reduction modulo $W$ is injective. See [ScaleDifference.lean](../../lean/OddZetaCount/ScaleDifference.lean).

## Summing the two bounds

Let $M=\lfloor9B/(8q)\rfloor$. The first case contributes at most

$$
 \frac{M(M+1)}{2B}\le \frac{81B}{128q^2}+\frac{9}{16q}
 \le\frac{13B}{20q^2}+\frac1q.
$$

The second case contributes at most $4(B-T+R)/(5q)$. Thus

$$
 qL(B,q)\le\frac{13B}{20q}+1+
 \frac45\left(\frac{2B}{q}+1+R\right)
 \le\frac{9B}{4q}+2+R\le\frac{9B}{76}+2+R.
$$

By the [totient moment limit](../../lean/OddZetaCount/MomentLimits.lean), $z_B/B\to Z_8>1/8$. Since $9/76<1/8$, the right-hand side is at most $z_B$ for all sufficiently large $B$. No rate of convergence is needed. [SmallWeight.lean](../../lean/OddZetaCount/SmallWeight.lean) and [StrongSum.lean](../../lean/OddZetaCount/StrongSum.lean) give the summed inequalities.

## Consequence for the proof

The unconditional Lean theorem is `OddZetaCount.Round50.eventual_large_support` in [PriceLimits.lean](../../lean/OddZetaCount/PriceLimits.lean). There are now 17 individual price comparisons left, namely two lower bounds at $q=2,3$ and fifteen upper bounds at $4\le q\le18$. Assuming strict margins in these individual limits, one can take the maximum of the corresponding finite cutoffs. This gives the price inequalities with zero additive error for every $q$. The code proves this last implication. It still requires the finite list of limit comparisons and the concrete probe construction to obtain the counting result by the original method. The refinement leaves the coefficient $1.730833924012$ unchanged.
