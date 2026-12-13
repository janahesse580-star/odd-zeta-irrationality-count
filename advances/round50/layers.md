# Four rational checks cover all intermediate supports

For the eight-prime cap, the original counting argument needs
$L(B,q)\le z_B/q$ simultaneously for all $q\ge4$ at large $B$. Here
$L(B,q)=\sum_{m\in S_B} (w_m-c(1-t_m/q)_+)_+$ and
$z_B=\sum_{m\in S_B}w_m$. The [large support proof](large-support.md)
already handles $q\ge19$. The argument below deals with the other fifteen
values using four rational comparisons in the Lean kernel.

## A cutoff for each layer

Write $x=m/B$ and let $f$ be the product of the factors $1-1/p$ over
the eight selected primes dividing $m$. Then $w_m\le fx\le c$.
If $t_m\ge j$, the largest multiplier is at least $j$, so $x\le1/j$.
If $j\ge3$, some multiplier $a\ge3$ occurs. Supermultiplicativity of the
truncated Euler factor gives
$$
  c\ge af_{am}x\ge (a f_a) fx\ge\varphi(a) fx\ge 2fx.
$$
Thus set $T_j=\min(1/j,c/f)$ for $j=1,2$ and
$T_j=\min(1/j,c/(2f))$ for $j\ge3$.

## Nonnegative increments

Define $R_j(x)=(f x-d_j)_+$ with $d_j=c(q-j)/q$ for $0\le j\le q$.
The zeroth ramp vanishes on the cap. Summing $R_j-R_{j-1}$ through
$\min(t_m,q)$ telescopes. Every increment is nonnegative, so extending
its domain from the actual support condition to $0<x\le T_j$ gives an
upper bound. This uses no assumption about the order of the multipliers.

On each divisibility mask, counting and summing the integers through a
fixed cutoff suffices. With $u=\min(T,d/f)$,
$$
 A(f,d,T)=\int_0^T(fx-d)_+\,dx=f(T^2-u^2)/2-d(T-u).
$$
The normalized majorant tends to
$$
 C_q=\sum_M\rho_M\sum_{j=1}^q
       \big(A(f_M,d_j,T_j)-A(f_M,d_{j-1},T_j)\big),
$$
where $\rho_M$ is the usual product of $1/p$ on the mask and $1-1/p$
off it. Lean proves the limit by differences of discrete sums at the
two endpoints. No integration oracle is used.

## Closing the range

The kernel verifies $4C_4,5C_5,8C_6,18C_9<1309/10000<Z_8$.
For fixed $B$ the loss decreases weakly with $q$. A comparison
$r C_p<Z_8$ therefore suffices for every $p\le q\le r$, once $B$ is
sufficiently large. The four ranges are $4$, $5$, $6$ through $8$,
and $9$ through $18$. Combining their cutoffs with the earlier uniform
estimate proves the claim for all $q\ge4$.

The exact theorem is [eventual_all_clipped](../../lean/OddZetaCount/ClippedProof.lean).
It proves the required inequalities directly. The proof does not need the
exact clipped-loss limits. [MaskBill](../../lean/OddZetaCount/MaskBill.lean)
contains the four comparisons and [RampCap](../../lean/OddZetaCount/RampCap.lean)
connects the majorant to the actual totient weights. The cases $q=2,3$
use separate allocations. The coefficient remains $1.730833924012$.
