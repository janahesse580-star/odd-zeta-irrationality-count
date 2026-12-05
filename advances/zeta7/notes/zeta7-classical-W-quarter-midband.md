# Quarter-shifted classical kernel on the middle prime band


**结论。** 对四分之一平移、$K=n$ 的经典核，$3n/2<p<2n$ 的充分分母贡献上界为 $(31/8+o(1))n^2$。在较窄的 $3n/2<p<7n/4$ 内，精确分母贡献为 $(17/8+o(1))n^2$，对密度一的参数成立，也保留在原辅助素数子序列上。例 $n=728, p=1229$ 否定了逐素数无例外的精确公式。这些结果不判定较大维数 $K=1.5n$ 的情形，也没有证明经典 $\zeta(7)$ 无理。

Let $4\mid n$, $s=n/4$, and let $p$ be a sufficiently large prime in $(3n/2,2n)$. The kernel and affine head are those in the [classical derivative gate](zeta7-classical-derivative-gate.md). In particular a matrix entry is the affine form $L_{P,s}(X)$ with $P(x)=R(x^2)$, $R$ the product of two basis polynomials in $Y=x^2$. All valuation bounds are for the Gauss valuation in $\mathbb Q_p(X)$, so $X$ has valuation zero and reduction leaves a formal variable.

## Location and multiplicity of the pole groups

Put
$$
a=3n-p,\quad B=2n-p+1,\quad J=(a-p+s+1)_+,
\quad U=\min(s,(2p-3n-s-1)_+).
$$
The two-pole classes are $b,b+p$, $0\le b\le a$. Let $i_b=b+(p-1)/2-n$. The good classes have $0\le i_b<n$ and a sixth numerator zero at scale $p$; the other $B$ classes are bad, in two reflected ends. Each pair $b,a-b$ of bad classes gives one squared residue node. The additional paired harmonic crossings after the shift occur only for $b\in[p-s,a]$, and these $J$ indices all lie in the right bad end. Indeed $p-s\ge a-(n-(p-1)/2)+1$ for these proportional primes. At such a class the lower harmonic sum gains the multiple $p$, and the upper one gains $2p$. Call the corresponding $J$ squared nodes crossed. Distinct bad-pair labels give distinct squared nodes.

The newly active unpaired indices are $j\in[\max(a+1,p-s),p-1]$. None has a numerator zero modulo $p$; the two possible half-integer offsets are outside the index range. Such unpaired indices have equal squared centers precisely when their sum is $3n$, and never collide with a paired squared center because their residues are in $(a,p)$. If $J>0$, all active unpaired indices are matched by this reflection, and their number is $M=2p-3n-1$. If $J=0$, there are $U$ unmatched indices and $M=s-U$ matched indices. A matched pair counts two jets, and the possible midpoint counts one value.

## Local moment flags and valuations

For each squared residue node choose a p-integral center $Y_0$, and write $R$ in Taylor jets $R(Y)=\sum_i R_i(Y-Y_0)^i$. The local contribution to the matrix is the Gram matrix of those jets against the exact local Hankel coefficient matrix $\mathcal B_{ij}=L_{(Y-Y_0)^{i+j}}(X)$ for that group of poles. This is only a polynomial Taylor decomposition and is exact up to the degree under consideration. For unpaired nodes the center is the actual squared pole. For a bad paired node represented by $b$, use $Y_0=(x_b-p/2)^2$, where $x_b=3n/2-b$. Under $z=-b+pT$,
$$
Y-Y_0=2(x_b-p/2)p(T+1/2)+p^2(T+1/2)^2.
$$
Thus the leading scaled coefficient of the order-$j$ jet is a fixed unit to power $j$ times the corresponding compact moment of $u^j$, $u=T+1/2$. The following lists give all local weights stronger than $-5$, plus a bound for the residual. They refer to a factorization of the matrix over the p-local rational field into invertible local pivots and a residual matrix; the accompanying coordinate maps remain integral.

### Crossed bad paired nodes

Write $r_{j,\ell}^{(0)}$ and $r_{j,\ell}^{(-1)}$ for the two Laurent coefficient vectors of $u^j/[T(T+1)]^4$. They obey $r_{j,\ell}^{(-1)}=(-1)^{j+\ell}r_{j,\ell}^{(0)}$. The unshifted contribution of both reflected classes uses the upper pole from each class, and the extra shifted contribution comes only from the class in the right end. Thus the compact moments, up to a fixed unit and the factor from the coordinate change, are
$$
C_j=-\sum_{\ell=1}^4(\ell)_4\left[(1+(-1)^{\ell+1})r_{j,\ell}^{(0)}+(1+2^{-\ell-4})r_{j,\ell}^{(-1)}\right].
$$
In particular $C_0=-5385/32$, the new p¹² value coefficient. The local matrix has the form $p^{i+j-12}\widetilde{\mathcal B}_{ij}$, with $\widetilde{\mathcal B}_{ij}$ integral and its reduction the scaled Hankel sequence $C_{i+j}$. Its first four leading minors, before local unit factors, are
$$
-5385/32,\qquad -334823445/128,\qquad 132601823523/256,\qquad 2786726682801/256.
$$
They are exact and nonzero, giving pivots at $-12,-10,-8,-6$ outside a fixed finite set of primes. Lower-triangular elimination in the scaled matrix becomes integral elimination in the original matrix, because a row of index $i$ eliminated by one of index $j<i$ gains $p^{i-j}$. The corresponding jet coordinate changes are identity modulo $p$. The remaining entries, with both indices at least four, are bounded below by $-4$.

### Noncrossed bad paired nodes

Omitting the shifted extra contribution, the compact moments are
$$
C_j^{\mathrm{base}}=-\sum_{\ell=1}^4(\ell)_4\left[(-1)^{\ell+1}r_{j,\ell}^{(0)}+r_{j,\ell}^{(-1)}\right].
$$
Their even values are zero. The first required odd values are $1800,-30,-15/2$ at orders $1,3,5$. The scaled matrix still has raw grade $i+j-12$ and this parity reduction. The first two coordinates have common unscaled pivot valuation $-11$ via their off-diagonal unit. The normalized Schur complement on coordinates 2 and 3 retains an odd cross coefficient $C_5^{\mathrm{base}}-(C_3^{\mathrm{base}})^2/C_1^{\mathrm{base}}=-8$, so these two coordinates have common pivot valuation $-7$. The parity property is preserved by the Schur complement of the first odd off-diagonal pair. Off-block elimination into either pair uses positive powers of $p$, hence preserves the jet coordinates modulo $p$. The remaining block is at worst $-5$. One can also take the exact physical-root factor $(Y-x_b^2)(Y-(x_b-p)^2)$ for the next two jets; its leading compact factor is a unit times $p^2T(T+1)$.

### Unmatched unpaired nodes

At an active unpaired node, the leading order-four coefficient of the kernel is a unit and the singular harmonic sum is just one multiple of $p$. The top two local moment flags have grades $-8$, $-6$. In local value/derivative coordinates the leading scalars are $-840,-360,-120$, so the second Schur complement scalar is $240/7$ times the unit weight. Higher grades have lower bound $-4$: each additional order of vanishing at the exact physical pole reduces its maximal Laurent order by one. All jet coordinate changes involved are identity modulo $p$.

### Matched unpaired nodes

For a reflected pair with both harmonics active, the order-four leading poles cancel, while the order-three term gives a leading derivative/value functional at grade $-7$. Its derivative weight is nonzero because the pole weight is a unit and the noncentral squared coordinate has a unit derivative with respect to $x$. Its local value/derivative matrix has nonzero cross weight and zero derivative/derivative entry, so it gives two weights $-7$. At the center, the linear factor of the original kernel reduces the pole order to three and there is a single nonzero value weight at $-7$. After these coordinates, all remaining entries have order at least $-5$.

Good paired nodes contribute only at order at least $-5$ by the p⁶ numerator factor and compact reflection cancellation; they do not have a new shifted harmonic crossing. Inactive unpaired nodes are integral. Therefore the residual blocks can all be bounded by $-5$ for the following cap.

## Consequences for the full Hankel determinant

The full matrix is a sum of local forms, or equivalently $V^T D V$ with $D$ the direct sum of the local pivot blocks and residual forms after the p-integral changes above. Cauchy–Binet bounds its denominator order by the sum of the $K$ largest denominator weights, padding with weights 5 as needed. This argument does not need the last selected block to remain nondegenerate on a partial set of global jets.

For $3n/2<p<13n/8$, the weights stronger than 5 have counts
$$
12:J,\quad 11:B-2J,\quad 10:J,\quad 8:J,\quad 7:B-2J+M,\quad 6:J.
$$
For $13n/8<p<7n/4$, the counts are
$$
11:B,\quad 8:U,\quad 7:B+M,\quad 6:U.
$$
Their totals are exactly $n+1$, away from the isolated integer sector endpoints which have no first-order prime mass. In dimension $K=n+1$ all selected jets form complete local ranges of orders zero through the relevant upper order and include no partial block. Their map on polynomials of degree at most $n$ is an isomorphism by Hermite interpolation over $\mathbb F_p$. Their pivot blocks have unit reductions after their grades are removed and the unselected blocks have weaker valuation. Thus the corresponding Gauss valuations at $K=n+1$ are exact. At $K=n$ the cap removes one last selected coordinate, and exactness is not immediate for a partial block.

For $7n/4<p<2n$, the counts of weights stronger than 5 are $11:B,8:s,7:B,6:s$. The remaining weights can be bounded by 5. After division by $n$, the resulting **sufficient** denominator density for $K=n$ is $15-4x$ on $1.5<x<1.75$ and $22-8x$ on $1.75<x<2$, where $x=p/n$. Integrating gives $31/8$ for this band. It is a cap contribution to the sufficient prime multiplier, not a proof that the requested K=n primitive denominator has that exact leading term.

## Codimension-one exactness and its arithmetic exceptions

For $3n/2<p<7n/4$, put $d=p-3n/2$, $L=(p-n-1)/2$, $s=n/4$. The complete selected Hermite coordinates in dimension $n+1$ are the consecutive squared centers $0^2,\ldots,L^2$, with multiplicity one at zero, two at $1^2,\ldots,(d-1)^2$, and four at $d^2,\ldots,L^2$. Indeed the bad pairs give the last interval and the active unpaired poles give the lower interval. Except at the sector endpoints with no proportional prime mass, the weakest selected weight has grade $-6$. In the upper subband its nodes are $s-d+1\le r\le d-1$ at jet order one, and in the lower subband they are $d\le r\le s-d$ at jet order three.

Write $M$ for the full $K=n+1$ matrix and $e_n$ for the last monomial coordinate. The $K=n$ minor is $\det M\cdot e_n^T M^{-1}e_n$. After multiplication by $p^{-6}$, the leading residue of the inverse quadratic form is the sum, over the weakest nodes, of the squared highest-coefficient functional on the corresponding cardinal Hermite polynomial, divided by its local pivot unit. The other weights give factors of at least $p^7$. To justify this representation, collect the selected jet coordinate maps into an invertible matrix over the local ring. The elimination coordinate changes reduce to the original jets modulo $p$. In this basis the normalized residual forms have at least one extra power of $p$ relative to the weakest selected grade, so they do not contribute to the scaled inverse. This is the same complete-jet argument as above, now applied to the inverse quadratic form.

For a highest-order jet at $r^2$, the leading coefficient of its Hermite cardinal polynomial is the reciprocal of $\prod_{t\ne r}(r^2-t^2)^{m_t}$, where $m_t$ is the stated multiplicity. In the upper subband this coefficient is, up to sign,
$$
\ell_r=4r^2\frac{[(d-1-r)!(d-1+r)!]^2}{[(L-r)!(L+r)!]^4}.
$$
The numerator-to-denominator unit of the corresponding unsuppressed pole, omitting its linear center, is
$$
c_r=\frac{[(d-1-r)!(d-1+r)!]^4}{[(L-r)!(L+r)!]^6}\pmod p.
$$
For example the product of squared-root differences follows by splitting $\prod_{t=0,t\ne r}^D(r^2-t^2)=(-1)^{D-r}(D-r)!(D+r)!/2$ at $D=d-1,L$. For the pole coefficient, Wilson converts its numerator $(L+1-r)_n^6$ to the stated factorial products, and the extra pole block supplies the exponent four in the numerator. The pivot unit is proportional, by a nonzero factor common to this band and independent of $r$, to $r^3c_r$.

In the lower subband the same computation, exchanging the two factorial sides of the bad residue block, gives
$$
\ell_r=16r^4\frac{[(r+d-1)!/(r-d)!]^2}{[(L-r)!(L+r)!]^4},\qquad
c_r=\frac{[(r+d-1)!/(r-d)!]^4}{[(L-r)!(L+r)!]^6}\pmod p.
$$
The local pivot at jet order three is a common nonzero factor times $r^7c_r$, by the fourth/third minor quotient and the centered-coordinate factor. In both subbands $\ell_r^2$ divided by the local pivot is thus a common nonzero factor times $r\binom{2L}{L+r}^2$. The identity
$$
r\binom{2L}{L+r}^2=L\left[\binom{2L-1}{L+r-1}^2-\binom{2L-1}{L+r}^2\right]
$$
telescopes over the relevant interval. Up to a common nonzero factor and sign, the inverse residue is exactly
$$
\binom{2L-1}{L+d-1}^2-\binom{2L-1}{L+s-d}^2\pmod p.\tag{*}
$$
If this is nonzero, the $K=n$ Gauss valuation meets the leading cap. If it is zero, the valuation is strictly higher. For example, $n=728,p=1229$ gives $L=250,d=137$, with the two binomial coefficients $\binom{499}{386}$ and $\binom{499}{295}$ opposite nonzero residues. Hence the exact leading formula for $K=n$ cannot hold at every proportional prime.

## Density-one exactness on the auxiliary subsequence

For fixed $p$, put $n=4s$, $d=p-6s$, $C=(p+1)/2$ and $D=(3p-3)/2$. The ratio of the two binomial coefficients in (*) is
$$
R(s)=\frac{(5s-C)!\,(D-9s)!}{(D-8s)!\,(4s-C)!}.
$$
All factorial arguments are in $[0,p-1]$ in the band. Thus a collision is $R(s)=\pm1$ in $\mathbb F_p$. If two collisions differ by $h>0$, then the square of
$$
\frac{R(s+h)}{R(s)}=
\frac{\prod_{i=1}^{5h}(5s-C+i)\prod_{i=0}^{8h-1}(D-8s-i)}
{\prod_{i=0}^{9h-1}(D-9s-i)\prod_{i=1}^{4h}(4s-C+i)}
$$
equals one. Both numerator and denominator have degree $13h$. For $1\le h\le p^{1/3}$ and large $p$, this rational function cannot have square identically one. At $s=-1/10$ modulo $p$, its numerator vanishes through $i=1$ in the first product. Its denominator factors there are $-3/5-i$ and $i-9/10$, which are all nonzero as their cleared numerators are smaller than $p$. Thus there are at most $26h$ starting points of a collision pair with that gap. Sorting the collision points, those successive gaps larger than $H$ number at most $p/H$, while the smaller ones number at most $\sum_{h\le H}26h$. Taking $H=\lfloor p^{1/3}\rfloor$ proves a uniform $O(p^{2/3})$ collision count per prime.

On $N\le n\le2N$, the total collision pair count is $O(N^{5/3}/\log N)$ by the prime number theorem. Apart from $O(N^{5/6})$ exceptional $n$, each index has at most $O(N^{5/6}/\log N)$ collision primes. Their omission costs $O(N^{11/6})=o(N^2)$ in the potential log denominator. Consequently for this density-one set of indices, the **actual signed Gauss denominator contribution** on $3n/2<p<7n/4$ is $(17/8+o(1))n^2$, by the prime number theorem and the density $15-4p/n$. The exceptional set remains negligible on the auxiliary subsequence $p'=2n+s+1=9s+1$ prime. The prime number theorem in that fixed progression gives order $N/\log N$ such indices in the same dyadic range, and $N^{5/6}=o(N/\log N)$.

This lower calculation applies to the specified band and matrix dimensions. It neither transfers the exact lower valuation to $K=1.5n$ nor determines the true real determinant rate. The cap $31/8$ concerns the larger prime band ending at $2n$, whose final p⁻⁵ block is partial on $7n/4<p<2n$.

The [standalone exact-rational checker](../checks/zeta7-classical-W-quarter-midband-check.py) computes the modulo-$p^{22}$ Smith pivots of the original harmonic-head matrix after scaling by $p^{12}$, without these flag decompositions. In the samples, the patterns above agree except at explicitly small primes dividing local minors (for example p=13 at the third crossed pivot and p=37 at the fourth). Evaluations at $X=0$ and $X=5/2$ have the same observed pivot lists. This is evidence about partial-block nonvanishing but does not replace its proof.
