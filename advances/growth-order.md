# Deep relative Smith factors in rational-square root systems

The root matrices used in the odd-zeta counting argument evaluate vector polynomials on reduced rational squares. A prime dividing some of the reduced denominators separates the evaluation into two blocks. We study the finite index introduced in the second block by imposing the exact kernel of the first. An exact capacity formula governs its rational component. A five-scale grid exhibits deep relative Smith factors, and a triangular interpolation criterion gives a logarithmic-depth bound. The later sections compute exact Smith layers and degree thresholds at fixed primes and isolate a joint unit minor for growing primes. The dense-family estimate needed to change the growth order of the odd-zeta count remains open. [Revised paper](growth-order.pdf)

## Root directions and relative content

Let $\mathcal S\subseteq\{2,\ldots,B\}$ be a finite set closed under divisors greater than one. The original scale coordinates are $m\in\mathcal S$. For a finite set $I$ of elimination indices, let
$$
W=\left\{v\in\mathbb Q^{\mathcal S}:\space
  \sum_{m\in\mathcal S}(m^i-1)v_m=0\quad(i\in I)\right\},\qquad u=\dim W.
$$
The reduced denominator $d$ has direction
$$
\ell_d=\left.\sum_{\substack{m\in\mathcal S\\d\mid m}}e_m\right|_W\in W^*.
$$
Omit any zero direction. At integer positive half-width $T$, the $d$-orbit consists of $Y=(b/d)^2$ with $1\le b\le Td$ and $(b,d)=1$. Its cardinality is $T w_d$, where $w_d=\varphi(d)$. Its observation is $\ell_d(P(Y))$ for a polynomial $P$ with coefficients in $W$. All positive squared nodes are distinct across reduced orbits.

Fix an odd prime $p$ and write $O=\mathbb Z_p$. The **own-denominator orbits** have $p\mid d$, and the **compact orbits** have $p\nmid d$. Let
$$
\Lambda_D=\{f\in\mathbb Q_p[Y]_{\le D}: f(x^2)\in O
                  \text{ for all }x\in O\}
$$
and take $E=\Lambda_D^u$ in a fixed integral basis of the coefficient directions. Denote by $A_0$ the own-denominator observations over $\mathbb Q_p$, by $C$ the compact observations, and put $K=\ker(A_0|_E)$ and $L=C(E)$. When the joint evaluation has full rational row rank, the relative module
$$
X_p=L/C(K)\simeq\bigoplus_i O/p^{e_i}O                                 \tag{1}
$$
is finite. These $e_i$ measure the extra index after the separate images of the two blocks have been accounted for. Indeed the joint image projects onto $A_0(E)$, with compact kernel image $C(K)$. A fixed change of direction lattice at a given $p$ changes the underlying input lattice by a bounded index per polynomial degree. It therefore changes the logarithm of the relevant indices by $O_{\mathcal S,I,p}(T)$ when $D=O_{\mathcal S}(T)$. Intersections with exact rational kernels and subsequent images preserve this bound.

A single integral projective coordinate treats both blocks. Write $Y_i=a_i/b_i$ with relatively prime square numerator and denominator and choose a $p$-adic unit $c$ whose reduction is nonsquare. Put $q_i=a_i-cb_i$ and $Z_i=b_i/q_i$. Each $q_i$ is a unit. Own-denominator nodes reduce to zero in $Z$, and compact nodes are units. For a degree cutoff $D$, the map
$$
{\cal T}_D f(Z)=Z^D f(c+1/Z)
$$
is an integral invertible change of homogeneous coefficient coordinates, and
$$
b_i^D f(Y_i)=q_i^D{\cal T}_D f(Z_i).
$$
It also sends $\Lambda_D$ onto the degree-$D$ integer-valued lattice on $\{(x^2-c)^{-1}:x\in O\}$, since $Z^D$ is a unit on that set. Thus the physical-variable analysis below also applies in the projective coordinate. See the separate note *Projective packets and degree convexity* for the associated finite-precision interpolation identities.

In this coordinate the Newton nodes $z_k=(k^2-c)^{-1}$ give the basis $N_j(Z)=\delta_j^{-1}\prod_{k<j}(Z-z_k)$, with $\delta_0=1$ and $\delta_j=(2j)!/2$ for $j\ge1$. Each difference $Z-z_k$ is the corresponding physical difference $x^2-k^2$ times a unit. The basis is consequently integer valued and its evaluation at the first Newton nodes is unit triangular. Let $M_j$ be the span of evaluations of the first $j+1$ basis polynomials in each direction, and let $\mathcal L$ be a full-rank evaluation lattice stable under $A=\operatorname{diag}(Z_i)$ and containing the evaluation modules under consideration. For $F_P(j)=\operatorname{length}_O\bigl(\mathcal L/(M_j+p^P\mathcal L)\bigr)$, the Newton recurrence
$$
(Z-z_j)N_j=(\delta_{j+1}/\delta_j)N_{j+1}
$$
implies
$$
F_P(j-1)-2F_P(j)+F_P(j+1)\ge -u\min(P,v_p(\delta_{j+1}/\delta_j)).
$$
Multiplication by $A$ maps one degree-increment quotient into the next. Its cokernel has at most $u$ generators, killed both by $p^P$ and by $\delta_{j+1}/\delta_j$. This gives the bound on their lengths. For $\mathcal L=O[A]M_H$, the $Z\equiv0$ block is exactly the full monomial evaluation lattice on that block times $p^{-v_p(\delta_H)}$: the highest Newton numerator is a unit in its finite root algebra, since all Newton nodes are units. This explains why the own-denominator block admits a precise baseline even though the degree convexity has a factorial error.

## From rational deficiency to deep relative factors

Suppose the own-denominator directions extend to an $O$-basis of the dual direction lattice. In the corresponding coordinate for an own denominator $d$, write $a_d=v_p(d)>0$, $R_d=T w_d$, and $h_d=D-R_d\ge0$. The exact kernel in that coordinate is $U_d\Lambda_{h_d}$, with
$$
U_d(Y)=\prod_{\substack{1\le b\le Td\\(b,d)=1}}
             \left(1-\frac{d^2Y}{b^2}\right)
       =1+\sum_{\ell\ge1}p^{2a_d\ell}u_\ell Y^\ell,\qquad u_\ell\in O .
$$
This follows from polynomial divisibility and the fact that $U_d(x^2)$ is a unit for every $x\in O$. The unrestricted coordinates retain $\Lambda_D$. Let $K^-$ be the reference input module formed by replacing every $U_d$ by $1$, keeping the shortened degree cutoffs. Let $s_p$ be the rational rank deficiency of $C(K^-)$ in $L$.

**Proposition 1.** For every integer $P\ge1$, the factors in (1) satisfy
$$
\#\{i:e_i\ge P\}\ \ge\
\left(s_p-\sum_{d\ {\rm own}}\min\!\left(h_d+1,
           \left\lfloor\frac{P-1}{2a_d}\right\rfloor\right)\right)_+ .       \tag{2}
$$
In particular, if there are $k_p>0$ own directions, then $\sum_i e_i\ge s_p^2/k_p$.

**Proof.** An integral basis of $\Lambda_D$ is
$$
\psi_j(Y)=\delta_j^{-1}\!\!\prod_{0\le k<j}(Y-k^2),
\qquad \delta_0=1,\quad \delta_j=(2j)!/2\quad(j\ge1).
$$
For $j\ge1$, the identity $\psi_j(x^2)=\binom{x+j}{2j}+\binom{x+j-1}{2j}$ gives integer-valuedness by continuity from integers. Evaluation at $x=0,\ldots,D$ has a unit triangular matrix, proving the basis claim. The recursion
$$
Y\psi_j=j^2\psi_j+(\delta_{j+1}/\delta_j)\psi_{j+1}
$$
shows that the coefficient of $\psi_\ell$ in $U_d\psi_j$, for $\ell>j$, has valuation at least
$$
g_d(\ell)-g_d(j),\qquad g_d(j)=2a_dj+v_p(\delta_j).
$$
Every step from $j$ to $\ell$ supplies the factorial ratio, and it takes at least $\ell-j$ powers of $Y$. The diagonal coefficient is $U_d(j^2)$, a unit. Eliminating the lower triangular block through degree $h_d$ gives vectors $\psi_j+\sum_{\ell>h_d}\gamma_{\ell j}\psi_\ell$ with the same estimate. The bound persists under triangular inversion because the differences of $g_d$ add along elimination paths.

Modulo $p^P L$, only the last $\lfloor(P-1)/(2a_d)\rfloor$ such vectors in a coordinate can differ from their reference vectors. Enlarge $C(K^-)$ by these difference vectors. Its quotient in $L$, truncated at precision $p^P$, is now a quotient of the corresponding actual module. Before enlargement, the reference quotient has at least $s_p$ dimensions in its $P$-th layer $p^{P-1}X/p^P X$, because of its free part. Adding $t$ generators can lower that layer's dimension by at most $t$. Indeed the layer kernel is an image of a submodule of the $t$-generated relation module, and such a submodule is still generated by at most $t$ elements over $O$. This proves (2). Summing the lower bound $(s_p-k_p(P-1)/2)_+$ gives at least the integral of the same decreasing function, namely $s_p^2/k_p$. $\square$

## Exact capacity of the reference model

Put $M=\sum_d w_d/u$, and suppose $w_d\le M$ for all own denominators. For $t>0$ let $S_t\subseteq W^*$ be the span of own directions with $w_d\ge t$. For $V\subseteq W^*$ define
$$
\Delta_p(V)=\sum_{\substack{d\ {\rm compact}\\\ell_d\in V}}w_d
          +\int_0^\infty\dim(V\cap S_t)\,dt-M\dim V .
$$

**Theorem 2.** With fixed scale and direction data, at $D=TM+O_{\mathcal S,I}(1)$, the pure-shortening deficiency has the asymptotic formula
$$
s_p=T\max_{V\subseteq W^*}\Delta_p(V)+O_{\mathcal S,I}(1).                \tag{3}
$$
Here the own directions are linearly independent and all spaces in the maximum are rational. If each own direction is integral as in Proposition 1, the resulting deficiency gives the actual depth bound (2).

**Proof.** For $U\subseteq W$ write
$$
F(U)=\sum_{\substack{d\ {\rm compact}\\\ell_d|_U\ne0}}w_d
          +\int_0^\infty\dim(S_t|_U)\,dt.
$$
This function is submodular on the lattice of subspaces. The compact contribution is an elementary coverage function. In the integral,
$$
\dim(S_t|_U)=\dim U-\dim(U\cap S_t^\perp),
$$
and the intersection dimension is supermodular.

An adapted basis in a coefficient space $U$ gives degree penalties $T\tau_j$ with sum
$$
T\sum_j\tau_j=T\int_0^\infty\dim(S_t|_U)\,dt.
$$
A nonzero compact-root kernel vector of shifted degree $D$, with coefficient span $U$ of dimension $k$, has $k$ independent scalar components. The Casoratian in the physical variable $x$, formed with shifts $0,\ldots,k-1$, is nonzero. Take a scalar basis with distinct leading degrees and replace shifts by successive finite differences. The leading determinant is then a Vandermonde in these degrees. The degree is at most
$$
2kD-2T\int_0^\infty\dim(S_t|_U)\,dt .
$$
An active compact orbit contributes $(2T-k+1)w_d$ distinct roots, since the integer shifts preserve its reduced denominator and stay inside the two-sided window for these points. Hence $D\ge T F(U)/k-O_{\mathcal S,I}(1)$.

Choose the largest subspace $U_1$ minimizing $F(U)/\dim U$ for $U\ne0$, and write its dimension and slope as $q_1,\sigma_1$. The possible ratios form a finite set. Submodularity implies that the sum of two minimizers is again a minimizer, so the largest is unique. In $U_1$, a polynomial module basis reduced with respect to the shifted degree has sum of shifted degrees $Tq_1\sigma_1$. At a sufficiently high cutoff, the input dimension equals $q_1(D+1)$ minus the total coordinate penalty, and scalar Lagrange interpolation gives full rank on the compact rows. Comparing with the kernel dimension gives the sum of the degrees. To obtain a shifted reduced basis, multiply each coordinate by $Y^{T\tau_j}$ and reduce polynomial columns by ordinary degree. Each resulting degree is at least $T\sigma_1-O_{\mathcal S,I}(1)$ by the Casoratian bound. Consequently all are at most $T\sigma_1+O_{\mathcal S,I}(1)$, and this block can fit arbitrary active compact data at such a cutoff.

Pass to $W/U_1$, retaining the compact directions annihilating $U_1$ and the images of the allowed coefficient subspaces $S_t^\perp$. If $E'\supseteq U_1$, projection gives
$\pi(E'\cap S_t^\perp)=\pi(E')\cap\pi(S_t^\perp)$. Thus the effective function on the quotient is $F(E')-F(U_1)$, and its first slope is strictly larger. Once the first block is surjective, quotient kernel vectors can be lifted separately in each allowed coefficient space and corrected on the remaining rows inside $U_1$. Iteration gives slopes $\sigma_i$ of multiplicities $q_i$ and proves that the reference kernel dimension is
$$
\sum_i q_i(D+1-T\sigma_i)_+ +O_{\mathcal S,I}(1)
  =\max_U\bigl((D+1)\dim U-TF(U)\bigr)+O_{\mathcal S,I}(1).
$$
The bounded errors come from bounded intervals around the slope thresholds, where a degree increase adds at most $u$ source dimensions. For the second equality, submodularity splits the upper bound for each $U$ into contributions from its intersection with $U_1$ and its quotient image. The corresponding maximizing flag prefix realizes the bound. At $D=TM+O_{\mathcal S,I}(1)$, the reference source dimension and the compact row count differ by $O_{\mathcal S,I}(1)$. Taking annihilators $V=U^\perp$ now gives (3). $\square$

### Finite rank oracle and optimization

Write $w_*=\max_{d\,{\rm own}}w_d$. If $w_*\le M$, replacing a subspace $V$ by the span of the compact directions it contains does not decrease $\Delta_p(V)$. The compact weight stays the same and the lost integral is at most $w_*$ times the lost dimension. For a compact subset $A$, write $r(A)$ for direction rank and $\mathcal S_t$ for the own denominators of weight at least $t$. The maximum in (3) therefore equals the maximum over $A$ of
$$
\sum_{d\in A}w_d-(M-w_*)r(A)
   -\int_0^{w_*}\bigl(r(A\cup\mathcal S_t)-r(\mathcal S_t)\bigr)\,dt.       \tag{4}
$$
Taking the direction closure of $A$ only increases its first term. The function in (4) is supermodular, as it is a modular weight plus nonpositive multiples of matroid rank functions. Thus its maximum is a finite submodular minimization problem.

Equivalently, multiply capacities by $u$ and make $u w_d$ parallel demand copies of each compact orbit. Take $u(M-w_*)$ copies of the direction matroid, and $u\Delta t$ copies of its contraction by $\mathcal S_t$, restricted to compact directions, for each own weight interval of length $\Delta t$. The matroid union rank formula identifies $u$ times (4), maximized over $A$, with the number of demand copies left unassigned by a largest union of independent sets. On a fixed support, every rank term is constant, so all demand copies of that support can be included in an optimal cut. [Edmonds, *Matroid Partition*](https://doi.org/10.1007/978-3-540-68279-0_7).

There is an exact rational rank oracle on downward-closed scale sets. The unreduced coordinate vectors $\Gamma_d=\sum_{d\mid m}e_m$ form a unit triangular basis. The elimination row $m^i-1$ in this basis has coordinates $J_i(d)=\sum_{a\mid d}\mu(d/a)a^i$, since $\sum_{d\mid m,\ d>1}J_i(d)=m^i-1$. If the elimination row rank is $r_0$, then
$$
r(H)=|H|-r_0+\operatorname{rank}_{\mathbb Q}(J_i(d))_{i\in I,\ d\notin H}.   \tag{5}
$$
Indeed the lost rank is the dimension of the intersection of the elimination row space with the coordinate span of $H$. For $p\nmid a$ one also has $J_i(p^v a)=p^{(v-1)i}(p^i-1)J_i(a)$. This makes (3) checkable using the actual quotient directions.

## An explicit family with growing-depth factors

**Theorem 3.** Let $31<p<q<1.1p$ be odd primes, $T\ge120$ an integer, and take
$$
\begin{gathered}
\mathcal S=\{2,p,2p,q,2q\},\quad I=\{3,5\},\quad
w_p=p-1,\quad w_q=q-1,\\
M=(2w_p+2w_q+1)/3,\qquad D=\lceil(T+2)M\rceil .
\end{gathered}
$$
At the prime $p$, the complete reduced-root evaluation has full rational row rank. Put $s=2Tw_q+Tw_p-2(D+1)$. Then $s\ge Tp/4$, and its relative factors satisfy
$$
\#\{i:e_i\ge P\}\ge s-2\lfloor(P-1)/2\rfloor,\qquad
\sum_i e_i\ge s(s+1)/2\ge T^2p^2/32.                                   \tag{6}
$$
In particular, there are order $Tp$ finite factors whose exponents are each of order at least $Tp$.

**Proof.** In the order $p,2p,q,2q,2$, the five elimination columns have entries
$$
p^i-1,\quad(2^i-1)(p^i-1),\quad q^i-1,\quad
(2^i-1)(q^i-1),\quad 2^i-1 .
$$
The second-to-first ratios are all distinct. With $\rho(m)=(m^5-1)/(m^3-1)$, this follows from $m^2<\rho(m)<m^2+1$ and the stated interval for $q$. Thus any three orbit directions are independent in the three-dimensional quotient. The determinant on the complementary columns $2,2q$, up to sign, is $217q^3(q^2-1)$, a $p$-unit. Hence $p,2p,q$ give a dual integral basis in the original saturated direction lattice.

For the full rational evaluation, any $k$-dimensional coefficient space has active weight at least $kM$: its annihilator contains at most $3-k$ orbit directions and each weighs at most $M$. The unshifted Casoratian argument gives degree at least $(T-1)M$ for every nonzero root-kernel vector. The three degrees of a reduced module basis add to the total row count $3TM$, so their maximum is at most $(T+2)M$. This proves full row rank at the given cutoff.

The compact plane spanned by $\ell_q,\ell_{2q}$ meets the own plane in one dimension. The pure model supplies at most $D-Tw_p+1$ coefficients on the common line and at most $D+1$ on a complementary line, while this compact plane asks for $2Tw_q$ rows. Thus $s_p\ge s$. The numerical estimate follows from
$$
s\ge T(2w_q-w_p-2)/3-4M-4,\qquad
M<1.4p,\qquad 2w_q-w_p-2\ge p-3.
$$
Both own denominators have valuation one. Apply (2) and sum for $P=1,\ldots,s$ to obtain (6). $\square$

The maximizing plane in (3) for this example is the $q,2q$ plane, with value $2w_q+w_p-2M$. For a line, the compact and own contributions cannot both be positive because any three directions are independent. The entire space has zero deficit. For any other plane, the compact contribution has at most two orbit weights and the own intersection has dimension one unless it is the own plane itself. This also identifies the principal shifted slopes as $p$ on a line and $w_q+w_p/2$ on the remaining two dimensions. The prime number theorem supplies arbitrarily large primes $p<q<1.1p$.

## What this mechanism requires in dense systems

Since $K$ is an exact rational kernel, $E/K$ is free and surjects onto the finite relative module in (1). Thus the number of positive exponents is at most the own row count $R_{\rm own}(p)$, even when the own directions are dependent. With all reduced denominators at most $B$,
$$
R_{\rm own}(p)\le T\sum_{\substack{d\le B\\p\mid d}}\varphi(d)=O(TB^2/p).
$$
For any $\eta>0$, retaining only depths at most $P_p=\lfloor TB/p^\eta\rfloor$ therefore gives the total bound
$$
\sum_{p\le B}(\log p)\sum_i\min(e_i,P_p)
 \ll T^2B^3\sum_{p\le B}\frac{\log p}{p^{1+\eta}}
 \ll T^2B^3(1+\eta^{-1}).                                               \tag{7}
$$
The last inequality follows from the Chebyshev bound by partial summation. Taking $\eta=(\log B)^{-1/2}$ makes (7) smaller than $T^2B^3\log B$ by a factor tending to zero, even though the depth cutoff is at least $TB\exp(-\sqrt{\log B})-1$.

In the other direction, write $\delta_p=\max_V\Delta_p(V)$. The combination of (2) and (3) would supply a contribution of order $T^2B^3\log B$ if, for a dense family with independent own directions, $\delta_p\gg B^2/p$ on primes whose $\sum(\log p)/p$ is of order $\log B$. This uses $k_p\le B/p$ and the bound $s_p^2/k_p$. The five-scale example leaves this density requirement open.

There is a useful obstruction. Suppose any $u$ distinct orbit directions are independent, all orbit weights are at most $(1-\varepsilon)M$, and the number $k_p$ of own directions is at most $\varepsilon u$. For a proper subspace $V$ with dimension $v$, let $a$ be the number of compact directions it contains. If $a+k_p\le u$, the compact span and the own span are disjoint, so $a+\dim(V\cap S_0)\le v$, where $S_0$ denotes the whole own span. If $a+k_p>u$, then $v\ge a>u-k_p$, and $(1-\varepsilon)(v+k_p)\le v$. In both cases $\Delta_p(V)\le0$, and the entire space gives equality. Thus such a system has zero first-order rational deficiency in the reference model. The conclusion still permits nonzero arithmetic factors.

This hypothesis can hold for the actual quotient directions. The high-index Jordan minor estimate shows that elimination indices at least $3B$ give independent direction subsets of the indicated size, for sufficiently large $B$. In outline, expand a Jordan minor in divisors. Its leading generalized Vandermonde dominates the terms with any proper divisor. Replacement by a smaller positive variable decreases the Schur factor, and each replaced column costs at least $2^{-3B}$, up to the absolute Vandermonde ratio. The total perturbation tends to zero uniformly in the minor. See the accompanying *High-index Jordan minors* note for the estimate. For weighted caps with a fixed gap between the maximal normalized totient and $M/B$, the condition $k_p\le\varepsilon u$ then holds at all own primes beyond a fixed threshold when $u\asymp B$. This rules out the rational-deficiency mechanism for those primes and those high-index choices.

## Compact cardinal interpolation

The following independent result controls actual depth, including the unit root factors, when there is sufficient capacity for triangular interpolation.

**Proposition 4.** Let $\mathcal D\subseteq [2,B]$ consist of denominators prime to $p$. Form their $R$ reduced positive roots through $T\ge1$, set $A=\sum_{d\in\mathcal D}\tau(d)$ and $J=\lceil\log_p(2TB^2)\rceil$. The image of scalar $\Lambda_{R-1}$ on their squares contains $p^{4(A+1)J}O^R$.

**Proof.** For each residue class modulo $p^h$, Möbius inversion on the numerator shows that the number of roots in that class differs from $T\sum_{d\in\mathcal D}\varphi(d)/p^h$ by at most $A$. Removing any one root increases the error by at most one. For the $i$-th square-node cardinal polynomial, factor each difference in its numerator evaluated at $y^2$ as $(y-x_j)(y+x_j)$. Counting these factors through depth $J$ gives the uniform lower valuation
$$
2T\left(\sum_{d\in\mathcal D}\varphi(d)\right)\sum_{h=1}^Jp^{-h}
   -2(A+1)J .
$$
The denominator evaluated at $y=x_i$ has the same upper bound with the opposite error sign. Every nonzero difference $x_i\pm x_j$ is a fraction with $p$-unit denominator and numerator of absolute value at most $2TB^2$, so the denominator has no deeper terms to include. Multiplying each cardinal polynomial by $p^{4(A+1)J}$ makes it integer valued. $\square$

Now partition the compact directions into ordered groups $\mathcal D_i$ so the directions in group $i$ involve coordinates $1,\ldots,i$, their $i$-th component $a_{d,i}$ is nonzero, and the available $i$-th input is $F_i\Lambda_{D_i}$, with $F_i$ a unit on all compact nodes. Suppose group $i$ has at most $D_i+1$ roots. Successively subtract already assigned coordinates, divide the required values by $a_{d,i}F_i(x^2)$, and apply Proposition 4. This proves the joint image contains $p^E O^{R_c}$, with
$$
E=\sum_{i:\,\mathcal D_i\ne\varnothing}
 \left(4\left(1+\sum_{d\in\mathcal D_i}\tau(d)\right)J+
       \max_{d\in\mathcal D_i}v_p(a_{d,i})\right).
$$
Take $F_i=U_d$ on shortened own coordinates to obtain $e_{\max}\le E=O_{\mathcal S,I,p}(\log T+1)$, and hence relative length $O_{\mathcal S,I,p}(T\log T)$. The triangular capacity condition is restrictive. For example, if any $u$ compact directions are independent and there are $u+\Omega(B)$ compact orbits, the first $u-1$ groups can contain at most $u-1$ directions. The final group must handle $\Omega(B)$ reduced denominators, whose total totient weight is $\Omega(B^2)$. Indeed a positive proportion have $d\gg B$, and $\sum_{d\le B}d/\varphi(d)\ll B$ follows by expanding $d/\varphi(d)=\prod_{q\mid d}(1+1/(q-1))$. Cauchy–Schwarz then gives the claimed total weight. The required degree exceeds an $O(TB)$ budget.

## A caution about translation on the integer-valued lattice

Even shifts which are small on monomial coefficients can act nontrivially on the compact integer-valued lattice. For $h\in O\setminus\{0\}$, let $k=v_p(h)$ and $C_h f(x)=(f(x+h)+f(x-h))/2$. If the physical even degree cutoff is $N$, the largest uniform valuation of $C_h-I$ on that integer-valued lattice is
$$
\min_{\substack{0\le a,b\le k\\p^a+p^b\le N}}(2k-a-b) .                    \tag{8}
$$
The empty minimum is interpreted as $+\infty$. In particular, at $N=2D$ with $D\ge p^k$, the operator is already distinguishable from the identity modulo $p$.

To see (8), let $\Delta f(x)=f(x+1)-f(x)$. In the Mahler basis,
$$
C_h-I=\tfrac12(1+\Delta)^{-h}\bigl((1+\Delta)^h-1\bigr)^2 .
$$
The estimate $v_p\binom{h}{j}\ge k-\min(k,v_p(j))$ follows from $\binom{h}{j}=(h/j)\binom{h-1}{j-1}$, and equality holds at $j=p^a$ for $a\le k$. For the smallest $j_0=p^a+p^b$ attaining the minimum in (8), the lowest valuation term of the square coefficient comes only from this unordered pair, as its base-$p$ expansion is unique for odd $p$. The two orderings contribute a unit factor when they differ. Evaluating $(C_h-I)\bigl(\binom{x}{j_0}+\binom{-x}{j_0}\bigr)$ at zero attains that valuation in the even lattice.

There is also an exact comparison for shifts that move own roots along their actual orbits. If a degree-preserving automorphism $T_0$ of the integer-valued input sends $K$ into the kernel $K'\supseteq K$ obtained by removing $b$ endpoint observations, then $K'/K$ and $K'/T_0K$ are free of the same rank, at most $b$. Both images in the compact part hence have truncated relative lengths within $bP$ of that of $C(K')$. Their truncated relative lengths differ by at most $bP$. For instance, the primitive orbits $d$ and $2d$, with $d$ odd, are interchanged by the shifts $\pm1/2$. Symmetric translations preserve the even integer-valued lattice and are triangular with unit leading coefficient. Hence the two corresponding coordinate directions may be coupled by invertible symmetric-shift matrices, at the cost of trimming only endpoint rows. This comparison limits this class of coordinate transformations even when the original compression has deep factors.

## Exact layers and degree thresholds at fixed primes

Take the integral direction lattice $W\cap O^{\mathcal S}$, and let $N_j=\#\{i:e_i\ge j\}$ refer to the relative quotient in (1). The *short absolute quotient* is the full compact value lattice modulo $C(K)$. The relative quotient is the submodule of the short absolute quotient given by the complete compact image modulo $C(K)$.

### Five scales at $p=5$

Take $\mathcal S=\{2,3,5,6,10\}$, $I=\{3,5\}$, $T=5^k$ with $k\ge3$, and $D=\lceil13(T+2)/3\rceil$. The true joint evaluation and its pure-shortening model have full rational row rank. The complete compact integral image is surjective. Put $U=T/5$. The first four relative layers are given by the table.

| Layer or difference | Even $k$ | Odd $k$ |
| --- | ---: | ---: |
| $N_1$ | $(T-1)/6$ | $(T-5)/6$ |
| $N_1-N_2$ for $k\ge4$ | $9$ | $10$ |
| $N_3$ for $k\ge4$ | $(U-59)/6$ | $(U-61)/6$ |
| $N_4$ for $k\ge5$ | $(U-113)/6$ | $(U-121)/6$ |

For $k\ge5$ the first four layers sum to $2T/5-38$ for even $k$ and $2T/5-42$ for odd $k$. The own-root factors are congruent to $1$ coefficient by coefficient modulo $5^{k+3}$. Lucas interpolation separates the residue disks in the signed variable $6x=r+Tz$. The top degree blocks then give finitely many pairing types. At the fourth pairing the component of growing dimension has zero rank. The two bounded components contribute combined ranks $9$ and $10$ in the respective parities. [First two layers](notes/odd-zeta-count-round40-hankel.md) · [Third layer](notes/odd-zeta-count-round41-hankel.md) · [Fourth layer](notes/odd-zeta-count-round44-hankel.md) · [Pairing checker](checks/odd-zeta-count-round44-hankel-check.py)

### Six-prime cap at $B=24$ and $p=7$

Use $\mathcal S=\{2\le m\le24:m\prod_{q\in \{2,3,5,7,11,13\},\ q\mid m}(1-1/q)\le 43\cdot24/100\}$ and $I=\{5,7,\ldots,23\}$. For $T=7^k$, $k\ge1$, the relative layers at the complete physical cutoff $2D+1=LT$ have the following densities and exact sample values.

| $L$ | $\lim_{k\to\infty}(N_1,N_2,N_3)/T$ | $(N_1,N_2,N_3)$ at $T=7^5$ | Maximum exponent for every $k\ge1$ |
| ---: | --- | --- | ---: |
| $25$ | $(91/20,4217/990,1171/3960)$ | $(76468,71589,4969)$ | $3$ |
| $26$ | $(1037/880,1,0)$ | $(19806,16807,0)$ | $2$ |

At $L=26$, $N_2=T$ for every $k\ge1$. At $L=27,28$ the relative quotients are elementary abelian, with dimensions $5589$ and $3247$ at $T=7^5$. At $L=29$ the short compact evaluation is surjective. An integral common-row reduction handles the 88 open phase intervals. If $C_0$ is a common short cokernel, $E_\theta$ describes the deleted rows, and $F$ spans the additional complete-image columns, the local relative length modulo $7^j$ is the difference between the lengths of $C_0/\operatorname{im}E_\theta$ and $C_0/(\operatorname{im}E_\theta+\operatorname{im}(7^jF))$. The reflected zero chart supplies the even part. Summing the phase populations gives the exact finite profiles. [Relative profiles](notes/odd-zeta-count-round47-full-law.md) · [Higher cutoffs](notes/odd-zeta-count-round45-common-rows.md) · [Profile checker](checks/odd-zeta-count-round47-full-law.py)

The minimum square degrees for the indicated conditions on the short absolute quotient are

$$
\begin{aligned}
D_{\rm surj}(T)&=\left\lfloor\frac{677T-24}{48}\right\rfloor &&(k\ge1),\\
D_{\le7}(T)&=\frac{\lfloor2221T/84\rfloor-1}{2}-3\,\mathbf 1_{\{k=2\}} &&(k\ge1),\\
D_{\le49}(T)&=\left\lfloor\frac{14011T}{1078}\right\rfloor-\mathbf 1_{\{k=2\}} &&(k\ge0).
\end{aligned}
$$

Here $D_{\rm surj}$ is the surjectivity threshold, and $D_{\le7}$ and $D_{\le49}$ are the annihilation thresholds by $7$ and $49$. The limiting complete-column ratios $(2D+1)/T$ are $677/24$, $2221/84$, and $14011/539$. One degree below $D_{\rm surj}$, the relative quotient is elementary abelian of dimension two for $1\le k\le3$ and dimension one for $k\ge4$.

For the proof, keep the Newton columns close enough to the cutoff to contribute to another local block when one base-$7$ digit is appended. On a residue $r$, local row $i$ and global column $m$ are coupled by $[t^m](1+t)^r((1+t)^p-1)^i$. If $m<pi$, its valuation is at least $\lceil(pi-m)/(p-1)\rceil$. Each decrease of at most $p-1$ from the leading degree costs one factor $p$. Thus only a bounded number of boundary columns appear at fixed precision. At precision $p^P$, a finite state records the kernel and the inverse image of $p^{P-1}C$ for the map from the boundary columns to the current cokernel $C$, together with whether those columns cover $p^{P-1}C$. The signed and reflected even states repeat, giving the exact thresholds at all subsequent depths. The modulo-$343$ computation has a ten-step cycle and detects the exceptional correction at $k=2$. Nakayama's lemma turns vanishing of the detected layer into annihilation of the absolute quotient. [Newton blocks](notes/odd-zeta-count-round47-packet-sharpness.md) · [Surjectivity](notes/odd-zeta-count-round47-fractional-threshold.md) · [Annihilation by $7$](notes/odd-zeta-count-round48-fractional-depth.md) · [Annihilation by $49$](notes/odd-zeta-count-round49-hankel.md) · [Even-state checker](checks/odd-zeta-count-round49-hankel-even.py)

## Dense grids and growing primes

### Rational capacity and arithmetic support

For the fixed six-prime cap above with $B$ increasing and $u=\lfloor0.3337B\rfloor$, the pure degree-shortening capacity at $D=TM+O_{\mathcal S,I}(1)$ is zero for all sufficiently large own primes, uniformly in the $|\mathcal S|-u$ distinct positive odd indices. A sufficient threshold for vanishing is $p\ge179946479372468597$ with $B$ sufficiently large. The generalized Vandermonde property gives orbit-direction independence when the union of their raw supports fits in $u$ coordinates. At proportional dimensions, the strict inactive-weight certificate absorbs the extra own-direction term. At a larger prime threshold the cut inequalities also force a strict coefficient-span gap. [Dense-cap proof](notes/odd-zeta-count-round38-elimination.md) · [Rank and normalization checker](checks/odd-zeta-count-round38-elimination-check.py)

The static direction lattice can itself carry nontrivial Smith exponents. For a consecutive odd block starting at $i_0$, write its length as $E Q+t$ with $Q=(p-1)/2$ and $1\le t\le Q$. Under the class-balance hypotheses and $p^2>2B$, the exponents of the full static Jordan lattice modulo its compact sublattice are $(E-i_0-2j-\mathbf 1_{\{j\ge t\}})_+$ for $0\le j<\#\{m\in\mathcal S:p\mid m\}$. A separate character-support argument, using compact cardinals multiplied by the true own-root factors, forces deep relative characters in the specified six-prime band to involve $\gg\sqrt B$ large compact orbits. Degree and positive-cycle conditions on a block assignment yield a conditional estimate for every truncated layer. [Static exponents](notes/odd-zeta-count-round39-elimination.md) · [Dual support](notes/odd-zeta-count-round40-elimination.md) · [Conditional block and cycle interpolation](notes/odd-zeta-count-round41-elimination.md)

For arbitrary distinct eliminated odd indices proportional in number to $B$, $p^2>B$, $T\ge p$, and $D=O(TB)$, a nonzero polynomial from the own-boundary residual span gives $\Omega(TBp)$ nonzero compact pivot evaluations. Exact rational matching by compact root kernels requires $\Omega(\min(T,B))$ nonpivot directions. These bounds follow from the divisor supports and the shifted Casoratian. [Rational matching obstruction](notes/odd-zeta-count-round47-pivot-obstruction.md)

### Actual integral interpolation and the own-root boundary

At fixed scales $2,\ldots,13$ and $p=13$, arbitrary values at $45T$ compact roots can be interpolated integrally while vanishing at $12T$ own roots, at square degree $(33T-1)/2$ and $T=13^k$. The same proof gives a specified square-residue selector at precision $13^{8T}$ with no fixed common eigenline for sufficiently large windows. In dense families adapted to a single prime $p$, the actual root interpolation extends to $\lfloor p/1000\rfloor$ simultaneous eliminated odd indices for sufficiently large $p$. [Fixed-scale interpolation](notes/odd-zeta-count-round40-literature.md) · [Single-prime dense construction](notes/odd-zeta-count-round41-literature.md) · [Multiple indices](notes/odd-zeta-count-round41-multiple-elimination.md)

For a common weighted-cap scale family and $D\ge\delta BT$, there is an $L\asymp\sqrt B$ such that the first $\lfloor L/10\rfloor$ odd indices starting at $3$ can be eliminated with $C(K)=C(E)$ simultaneously for every $p>L$ at a common integer window $T$. The argument transfers $p$-divisible scales to their prime-to-$p$ parts and corrects the elimination on small divisor orbits. At a number of eliminated indices proportional to $B$, the consecutive-index chart permits simultaneous integral interpolation at $\Omega(TpB)$ actual roots on $\Omega(p)$ selected low orbits, preserving the high and own-root vanishing. A different argument for arbitrary mixed indices yields a rational rank lower bound of $(0.00083+o(1))TB^2$ at the critical degree and limit stated in its proof. [Common-prime interpolation](notes/odd-zeta-count-round42-literature.md) · [Coupled low remainder](notes/odd-zeta-count-round42-elimination.md) · [Integral pivots and mixed-index rank](notes/odd-zeta-count-round43-elimination.md)

At precision $p^P$ the difference between the actual and degree-only intrinsic lengths is bounded by $\sum_{p\mid d}\operatorname{length}(\operatorname{im}(B_d\bmod p^{P+e_d}))$, where $B_d$ is the high-degree multiplication block of the true own-root factor and $e_d$ is the static direction defect. There is a corresponding generator bound for the layer counts. Exact Newton factorial valuations confine the corrections to the degree boundary. In the stated dense band with trivial static defect the normalized error is negligible at $P=o(TB)$. [True own-root remainders](notes/odd-zeta-count-round43-own-remainder.md) · [Static comparison](notes/odd-zeta-count-round44-static-remainder.md) · [Finite-depth bound](notes/odd-zeta-count-round46-elimination.md) · [Mixed-defect checker](checks/odd-zeta-count-round46-elimination-check.py)

### Scalar interpolation and the joint Smith problem

For each compact denominator $d\le B$, $p^2>B$, $T=p^k$, the saturation defect of the full signed scalar evaluation at a complete degree block is killed by $p^{O_\epsilon(B^\epsilon)}$, independently of $T$. All residue populations through level $k$ are equal. Rounding the deeper populations consistently in the residue tree bounds the loss in each Lagrange cardinal. When $p^2>2B$, summing normalized Vandermonde valuations gives a total scalar length $O(pTB(1+\log B)^3)=o(TB^2)$ on $B^{1/2+\epsilon}\le p\le B^{1-\epsilon}$.

Write $A:W_0\to Y$ for the direct compact observation and $C_0:W_0\to\mathcal E$ for elimination, with $\mathcal E=C_0(W_0)$. Put $S_A=A(W_0)$, $L_Y=A(\ker C_0)$, and $M_0=C_0(\ker A)$. The scalar and joint contributions fit into the exact sequence

$$
0\longrightarrow\mathcal E/M_0\longrightarrow S_A^{\rm sat}/L_Y
\longrightarrow S_A^{\rm sat}/S_A\longrightarrow0.
$$

In the certified cap regime, the positive slope supplies a degree margin beyond the largest scalar orbit. Local interpolation on the next digit then gives $S_A=Y$ in the growing-prime range. The full compact observation quotient is exactly the joint elimination quotient $\mathcal E/M_0$ there. [Balanced cardinal theorem](notes/odd-zeta-count-round48-balanced-cardinals.md) · [Scalar valuation checker](checks/odd-zeta-count-round48-balanced-cardinals.py)

### A unit minor for one Newton band

Assume $B^{1/2+\epsilon}\le p\le B^{1-\epsilon}$, $T=p^\nu$, $\nu\ge1$, and the chart for consecutive odd indices starting at $i_0\ge h+1$, with $h\asymp B/p$. Let $q=pT$ and $H=\lceil B/p\rceil$. For fixed $C_1>0$ and sufficiently small fixed $\delta>0$, take the full signed Newton degrees $qj+\ell$ with $J_0\le j<J_0+w$, $0\le\ell<q$, $0\le J_0\le C_1H$, and $1\le w\le\delta H$. Restrict the coefficient directions to the saturation of the composite own directions in the stated pivot chart. The true compact pivot evaluation is injective modulo $p$, hence has a unit minor. On the even part of an initial band of width $w\asymp B/p$, its rank is $\Theta(TB^2/p)$ in the dense family. Before static saturation, the exponents are the static exponents repeated for each scalar basis degree and are bounded by $i_0-h+2(o-1)$, where $o$ counts the own scales.

The normalized own-column differences give unit Vandermonde moments on the squares of the unit parts. Their coefficient-sum condition cuts out a primitive hyperplane. The static block is the diagonal map with weights $1,p^2,\ldots,p^{2(o-1)}$ on that hyperplane, times $p^{i_0-h}$. Every nonzero saturated direction modulo $p$ activates compact pivot support of weight $\gg B^2$. On a disk modulo $q$, Lucas factorization leaves $\binom{z}{J_0}G(z)$ in the next digit, with $\deg G<w$. A pair-counting argument shows that the zeros of the initial binomial remove few true roots except at $o(B)$ denominators. An active pivot outside this exceptional set has more than $w-1$ surviving distinct digits, forcing any polynomial vanishing on them to be zero. This gives injectivity at every precision. Sparse nonpivot contributions are covered modulo $p$ under the support condition in the detailed proof. Arbitrary mixing of several bands with dense nonpivot relations remains open. [Isolated-band theorem](notes/odd-zeta-count-round49-elimination.md) · [Static and residue-disk checker](checks/odd-zeta-count-round49-elimination-check.py)

## Exact checks and scope

The reference rank oracle, finite matroid cuts, actual relative Smith factors, and compact cardinal bounds can all be verified with rational arithmetic and modular Smith elimination. The following sample values concern actual joint full-rank evaluations:

| $p,q,T,D$ | Joint root rows | Reference deficit | Max. relative exponent |
|---|---:|---:|---:|
| $5,7,4,30$ | 84 | 2 | 11 |
| $7,11,5,63$ | 165 | 2 | 11 |
| $5,7,5,38$ | 105 | 2 | 13 |

The exact checks also include 544 Jordan rank identities, scalar cardinal tests on 183 rational-square nodes, and two triangular systems with 34 and 51 rows. They provide independent finite instances of the stated results.

**Companion material.** The long proofs and certificates may be grouped as *Projective packets and degree convexity*, *High-index Jordan minors*, *Compact cardinal interpolation*, *Reference capacity and relative Smith depth*, and *Projective shifts on the integer-valued lattice*. The relevant exact-check families are the projective packet and degree-convexity checks, the compact-cardinal check, the capacity matroid and cut check, and the own-rank-defect check. The dense regime still requires a bound on the intrinsic tails or a construction that realizes leading-order capacity on sufficiently many primes.
