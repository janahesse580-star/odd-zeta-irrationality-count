# Exact aggregation of overlap costs across cap masks

The overlap saving in the [union-of-supports certificate](odd-zeta-count-overlap-support.md) is integrated over a base variable $t$ for each divisibility mask. The multipliers are smooth over a fixed subset of the cap primes. For an outside-core mask, let $f$ be its totient factor and put $r=c/f$, where $c>0$ is the cap. For a smooth multiplier $m$ write $\phi_0(m)=m\prod_{p\mid m}(1-1/p)$, with the product over core primes. The endpoint for $t$ is

$$L_m(r)=\min(1/m,r/\phi_0(m)).$$

Fix the degree cutoff and the lower bound on $t$. Each candidate support has endpoints at its cutoff divided by the candidate base, at one half divided by the base, and at the corresponding $L_m(r)$. Between consecutive endpoints the bipartite graph is constant. For each budget $q$, the integrand is the independent excess minus the exact joint excess for this graph. Hence the integral is a sum of endpoint differences multiplied by constants depending only on the graph.

All changes in the endpoint ordering are among the values $r=\phi_0(m)u$, where $u$ ranges over the fixed endpoints, including $1/m'$ for every smooth multiplier $m'$. Two distinct linear branches through zero always have the same order for positive $r$. On each resulting interval, the integral is an affine function of $r$. At a crossing the zero-width interval contributes zero, so the two affine expressions agree at the crossing.

For any collection of masks in one interval, let $M$ be the sum of the mask densities and $R$ their first moment in $r$. Its exact contribution is $M$ times the integral evaluated at $R/M$. Sorted prefix sums evaluate both quantities. Multiplication by the density for avoiding the core primes recovers the original density convention. This aggregation is an identity of rational sums and introduces no new rounding error.

The [checker](../checks/odd-zeta-count-round49-support-sweep.py) compares the original and aggregated rational vectors at four cutoffs using both core choices. The optional sixteen-prime test uses cutoff $1/8$, cap primes through $53$, and $c=0.43627$. The entire twelve-entry rational vector agrees, with nonzero savings beyond the first entry. One run on the same machine took 0.87 seconds with aggregation and 25.63 seconds with the original summation. This is a benchmark of the overlap evaluation at one cutoff. The published counting coefficient continues to use the full fifteen-prime certificate.

```sh
python -B advances/checks/odd-zeta-count-round49-support-sweep.py --sixteen-prime
```
