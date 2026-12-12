# Support order statistics and Möbius inversion for full grids of odd zeta values

JanaHesse580 · 13 December 2026 · Round 50

## Result and scope

For odd $s\ge 3$, let $N_s$ count the irrational numbers among $\zeta(3),\zeta(5),\ldots,\zeta(s)$. We give a new uniform estimate for the loss of active denominator orbits. Together with the fixed-span argument of the [full-grid paper](../paper.tex), it gives

$$
\mathcal L=\liminf_{\substack{s\to\infty\\s\ \mathrm{odd}}}
 N_s\frac{(\log s)^{1/3}}{s^{2/3}}
 >1.730833924012.
$$

The new estimate uses the $(h+1)$-st smallest support among the cancelling rows, where $h$ is their rank modulo the elimination rows. It reduces the proof to one weight allocation for each integer $q\ge2$. Only $q=2$ requires a refined estimate for the Euler factors outside the first eight primes.

The purpose is to quantify what the full-grid method achieves. In a [separate preprint](https://github.com/openai/math/blob/main/preprints/Algebraic-independence-of-odd-zeta-values-December-11-2026/README.md) [released on 12 December 2026](https://github.com/openai/math/blob/main/history.md#december-12-2026), OpenAI reports algebraic independence of all odd zeta values together with $\pi$. That assertion would imply $N_s=(s-1)/2$. The argument below does not use it.

## 1. The rank estimate

Use the exact parameters

$$
\mathcal P=\{2,3,5,7,11,13,17,19\},\qquad
 c=0.396157,\qquad \gamma=0.330480387709.
$$

Let $B$ tend to infinity through the positive integers. Write

$$
\begin{aligned}
 f_m&=\prod_{\substack{p\mid m\\p\in\mathcal P}}(1-1/p),&
 S&=\{2\le m\le B: m f_m\le cB\},\\
 K&=|S|,& u&=\lfloor\gamma B\rfloor,\\
 Z&=\sum_{m\in S}\varphi(m),& W&=\sum_{m\in S}\varphi(m)^2.
\end{aligned}
$$

Multiplying $m$ by a prime $p$ multiplies $mf_m$ by $p$ or $p-1$. Thus $S$ contains every divisor greater than one of its members. Denote the limits of $K/B,Z/B^2,W/B^3$ by $K_\ast,Z_\ast,W_\ast$, respectively. We establish their formulas in Section 3 and check $0<\gamma<K_\ast$ and $c\gamma<Z_\ast$ in Section 7. In particular, for all sufficiently large $B$,

$$
 w_m=\varphi(m)/B\le c<D,\qquad z=Z/B,\qquad D=z/u=O(1).
$$

Choose $r=K-u$ distinct positive integer exponents $i$ and form the elimination matrix $E=(m^i-1)_{i,m}$. Every $r$ columns are independent. Otherwise some nonzero $\sum_i c_i(X^i-1)$ would vanish at the $r$ chosen scales and at $1$, contradicting Descartes' rule of signs.

Let $(P_m)_{m\in S}$ be a nonzero tuple of polynomials over the rationals satisfying $EP=0$ coefficientwise. Put

$$
 Q_d=\sum_{\substack{m\in S\\d\mid m}}P_m,\qquad
 J=\{d\in S:Q_d\ne0\},\qquad I=\{d\in S:P_d\ne0,\ Q_d=0\}.
$$

Let $b$ count the identically zero $P_m$. Restrict the columns to the $K-b$ nonzero $P_m$. For $d\in I$, take the indicator row of multiples of $d$ on these columns. Let $h$ be the dimension of the span of these rows in the quotient by the restricted row space of $E$. If the span of the $P_m$ has dimension $k$, then $b+h\le u-k$. Indeed, $EP=0$ and the column independence imply $K-b>r$. The restricted rows of $E$ still have rank $r$, and the polynomial coefficient vectors lie in the common kernel of $r+h$ independent rows.

**Proposition.** Uniformly in the exponents and the polynomial tuple,

$$
 Z-\sum_{d\in J}\varphi(d)\ \le\ \frac{Z}{u}(b+h)+O(B\log B).
 \tag{1}
$$

If $|I|\le h$, at most $b+h$ rows vanish and $w_d\le D$ proves (1). Otherwise, write

$$
 t_m=\#\{j\ge1:jm\in S\}.
$$

This is the full support size, including columns with $P_{jm}=0$ and multipliers divisible by squares. Sort the $t_m$ for $m\in I$ with repetitions. Set $q=t_{(h+1)}$. Each $m\in I$ has a nonzero proper multiple in the tuple, so $q\ge2$.

Any $h+1$ of the restricted indicator rows are independent before passage to the quotient. Their own columns give an upper triangular minor with diagonal entries one in increasing order of scale. Their images in the quotient are dependent. Hence their supports together contain the support of a nonzero vector in the restricted row space of $E$. Such a vector has at least $K-b-r+1=u-b+1$ nonzero coordinates by column independence. Taking the $h+1$ smallest full supports and writing $v_+=\max(v,0)$ gives

$$
 \sum_{m\in I}(q-t_m)_+
 =q(h+1)-\sum_{i=1}^{h+1}t_{(i)}
 \le q(h+1)-(u-b).
 \tag{2}
$$

We used only the sum of the support sizes, so no estimate of their intersections is needed.

## 2. A sufficient allocation inequality

For each $q\ge2$ we will choose $a_m\ge0$ satisfying

$$
\begin{aligned}
 a_m &\le D(1-1/q),\\
 a_d+\sum_{\substack{m\in S,\ m\mid d,\ m<d\\ \mu(d/m)\ne0}}
 \left(a_m-\frac Dq(q-t_m)_+\right)_+&\le w_d \qquad(d\in S),\\
 \sum_{m\in S} a_m &\ge (1-1/q)z-O(\log B).
\end{aligned}
\tag{3}
$$

Here $\mu$ is the Möbius function. The error must be uniform in $q$. For $m\in J$ with $P_m\ne0$, assign $a_m$ to row $m$. For each $m\in I$, divisor closure gives

$$
 P_m=\sum_{jm\in S}\mu(j)Q_{jm}.
$$

Choose one $j>1$ with $\mu(j)\ne0$ and $jm\in J$, and assign the positive part in (3) to that row. The second line of (3) bounds the amount assigned to every active row. The $b$ zero polynomials need no assignment. By (2),

$$
\begin{aligned}
 \sum_{d\in J} w_d
 &\ge (1-1/q)z-D(1-1/q)b\\
 &\qquad -\frac Dq\big(q(h+1)-(u-b)\big)-O(\log B)\\
 &=z-D(b+h+1)-O(\log B).
\end{aligned}
$$

We used $Du=z$. Multiplying by $B$ proves (1) once (3) is verified.

## 3. Normalization and averages

For a set $M\subseteq\mathcal P$ of prime divisors define

$$
 f_M=\prod_{p\in M}(1-1/p),\quad
 \rho_M=\prod_{p\in M}\frac1p\prod_{p\in\mathcal P\setminus M}(1-1/p),
 \quad T_M=\min(1,c/f_M).
$$

Write $x=m/B$, $v_m=f_m x$ and $Y_m=\prod_{p\mid m,\ p\notin\mathcal P}(1-1/p)$, so $w_m=Y_m v_m$. The truncated moments and their full counterparts are

$$
\begin{aligned}
 K_\ast&=\sum_M\rho_M T_M,\\
 Z'&=\tfrac12\sum_M\rho_M f_M T_M^2,&
 Z_\ast&=Z'\prod_{p\notin\mathcal P}(1-p^{-2}),\\
 W'&=\tfrac13\sum_M\rho_M f_M^2 T_M^3,&
 W_\ast&=W'\prod_{p\notin\mathcal P}(1-2p^{-2}+p^{-3}).
\end{aligned}
\tag{4}
$$

For a fixed finite prime set these formulas follow by the Chinese remainder theorem and integration in $x$. For either moment the mean error from omitting primes above $H$ is bounded by $2\sum_{n>H}n^{-2}$, by counting multiples of each prime. This proves the limits.

For the linear moment we need an error estimate. Let $R$ be a fixed modulus, $U$ a set of residue classes modulo $R$, and $g$ a function of bounded variation on $[0,1]$. Put $Y_m^{(R)}=\prod_{p\mid m,\ p\nmid R}(1-1/p)$. Then

$$
 \sum_{\substack{2\le m\le B\\m\bmod R\in U}}Y_m^{(R)}g(m/B)
 =B\frac{|U|}{R}\prod_{p\nmid R}(1-p^{-2})\int_0^1 g(x)\,dx
 +O_R\big((\|g\|_\infty+\mathrm{Var}(g))\log B\big).
 \tag{5}
$$

Expand $Y_m^{(R)}=\sum_{d\mid m,\ (d,R)=1}\mu(d)/d$. For each $d$ and residue class, summation on an arithmetic progression of step $dR$ has error bounded by a constant times $\|g\|_\infty+\mathrm{Var}(g)$. Summing with weight $1/d$ gives (5), since extending the main sum in $d^{-2}$ costs $O(1)$ times the norm. In particular $z=B Z_\ast+O(\log B)$.

The next three sections verify (3), beginning with the larger values of $q$.

## 4. Allocations for $q\ge4$

Set $a_m=\min\{w_m,c(1-t_m/q)_+\}$. All proper-divisor terms in (3) vanish, and the loss satisfies

$$
 w_m-a_m\le Y_m\big(f_m x-c(1-t_m/q)_+\big)_+.
$$

For $4\le q\le63$, charge the entire weight for $x\le1/33$. In the remaining range, for each $M$ the possible multipliers are at most 32. Put

$$
 b_j=j f_{M\cup\{p\in\mathcal P:p\mid j\}},\qquad
 T_j=\min(1/j,c/b_j).
$$

Here $T_1=T_M$. Sort the $T_j$ above $1/33$. Between consecutive endpoints, starting at $1/33$, let $t$ be the number of endpoints still to the right, counting multiplicity. Then $t=t_m$ on this open interval. With $a=c(1-t/q)_+$ the integral on $(l,r)$ is

$$
 \int_l^r(f_M x-a)_+\,dx=
 \frac{(f_Mr-a)_+^2-(f_Ml-a)_+^2}{2f_M}.
$$

Let $L_q$ denote the sum of these integrals and $f_M/(2\cdot33^2)$, averaged with weights $\rho_M$. The maximum of $qL_q/Z'$ over this range occurs at $q=4$ and is less than $0.893224$. Applying (5) yields the last line of (3).

For $q\ge64$ and $x>2/q$, we have $t_m\le1/x<q/2$. Positive loss then implies $f_m x>c/2$, whence $x>1/6$ and $t_m\le5$. We can bound the loss divided by $Y_m$ throughout $0<x\le T_M$ by

$$
 f_M x\,\mathbf 1_{\{x\le2/q\}}+(f_M x-c(1-5/q))_+.
$$

The first integral is at most $2/q^2$. The second is at most $25c^2/(2f_Mq^2)$ since $f_M T_M\le c$. With $G=\sum_M\rho_M/f_M=\prod_{p\in\mathcal P}(1+1/(p(p-1)))$, the check gives

$$
 \frac{2+16c^2 G}{64 Z'}<0.806659.
$$

Thus the averaged integral is at most $Z'/q$. Both functions, extended by zero off the selected interval, have variation bounded independently of $q$. Formula (5) applies with a uniform $O(\log B)$ error even when $q$ grows with $B$.

## 5. A direct construction for $q=3$

This construction also works for $q=2$ at the alternative parameters in Section 7. For both values of $q$ assign zero when $m\le B/6$. For larger $m$, only the squarefree multipliers in $\{1,2,3,5\}$ can contribute to (3). Each of them leaves $Y_m$ unchanged. It suffices to construct truncated amounts $a'_m$ using $v_m$ in place of $w_m$ and $c$ in place of $D$, and then set $a_m=Y_m a'_m$. Indeed, for $r\ge0$ one has $(Y_m a'_m-Dr)_+\le Y_m(a'_m-cr)_+$.

For $m\in S$, $x>1/6$, use $b_j,T_j$ as in Section 4. Define

$$
 H=\{1\le j\le5:x\le T_j\},\quad
 e=\frac cq(q-|H|)_+,\quad e_2=\frac cq(q-2),\quad
 \lambda=c(1-1/q).
$$

We have $|H|=t_m$. In particular the multiplier 4 can affect $e$. Start with $a'_m=\min(\lambda,b_1x)$ and decrease it by the following rules.

* If $3\in H$ and $2\mid m$, or if $5\in H$ and $\gcd(m,6)>1$, take the minimum with $e$ and stop.
* Otherwise, when $2\in H$, take the minimum with $e+b_2x-A_2$. Here $A_2=\min(\lambda,b_2x)$, further minimized with $e_2+(b_4x-\lambda)_+$ when $4\in H$.
* Unless the first rule stopped the calculation, for each $j\in\{3,5\}\cap H$ take the minimum with $e+(b_jx-\lambda)_+$.

To check the capacity of row $d$, only the smallest available prime multiplier $j\in\{2,3,5\}$ with $m=d/j>B/6$ can give a nonzero proper-divisor term. For any larger multiplier the first rule applies. For $j=2$, the scale $d=2m>B/3$ can have only $2d$ as a proper multiple. Its own assigned amount is bounded by $A_2$, so the second rule leaves enough room. For $j=3,5$, $d>B/2$ and its own amount is at most $\min(\lambda,b_jx)$. The third rule bounds the remaining term by $(b_jx-\lambda)_+$. This proves the capacity inequality.

Within each interval of constant $H$ the assigned amount is a continuous selection from the family

$$
\begin{gathered}
 \lambda,\quad e,\quad b_1x,\quad b_2x+e-\lambda,\quad b_2x+e-e_2,\\
 (b_2-b_4)x+e-e_2+\lambda,\quad b_3x+e-\lambda,\quad b_5x+e-\lambda.
\end{gathered}
$$

Cutting at every pairwise intersection permits exact midpoint integration. For $q=3$ the 256 prime masks give 2,321 intervals. The integral averaged with weights $\rho_M$ and divided by $Z'$ exceeds $0.67406868582599430>2/3$. Applying (5) proves (3).

## 6. The case $q=2$

For this case we omit all deductions inside the positive parts in (3). We construct an allocation satisfying the stronger row inequalities

$$
 \sum_{\substack{j\mid d\\j\in T}} a_{d/j}\le w_d,
 \qquad T=\{1,2,3,5\}.
$$

As before, unselected scales and scales $m\le B/6$ receive zero.

### Greedy allocation at a fixed threshold

Given $L>0$, take the remaining scales in decreasing order and set

$$
 g_m(L)=\min\left\{L,\
 \min_{\substack{j\in T\\jm\in S}}
 \left(v_{jm}-\sum_{\substack{k\in T,\ k<j\\k\mid jm}}g_{jm/k}(L)\right)\right\}.
$$

The inner sum is exactly the amount previously assigned to row $jm$. Every update respects all affected capacities. Induction gives nonnegative amounts and final expenditure at most $v_d$ on each row.

Each recursive step increases the scale by a factor $j/k\ge3/2$. Since $(3/2)^5>6$, a path has at most four steps. The only possible prime factors in the denominators of these ratios are 2 and 3. Hence it suffices to know the 2-adic and 3-adic valuations of $m$ truncated at 5 and divisibility by each of the other six primes in $\mathcal P$. These give $6^2\cdot2^6=2304$ types modulo

$$
 R=2^5 3^5 \prod_{\substack{p\in\mathcal P\\p\ge5}} p.
$$

For $p=2,3$ the multiplicity modulo $p^5$ of valuation $i<5$ is $(p-1)p^{4-i}$ and the remaining class has multiplicity one. The other six primes give multiplicities $1,p-1$ for divisibility and nondivisibility.

Within each type the computation is piecewise affine in $x$. A scale at ratio $a$ to the starting scale leaves the selection at $\min(1/a,c/(a f))$, with $f$ its own truncated factor. At the left endpoint of a piece, choose the smallest candidate value and, in a tie, the smallest slope. This gives the minimizing line immediately to the right. End the piece at the first exit of a participating row, intersection with a competitor of smaller slope, or change in a recursive dependency. Each such interval is integrated by the trapezoid formula. The check uses integer cross-products at all comparisons and rounds each nonnegative area down in units of $10^{-36}$. It rounds the normalizing denominator up.

### Interpolation using the remaining primes

Use ten nodes

$$
 t_i\in\{0,0.01,0.02,0.03,0.05,0.08,0.12,0.20,0.30,0.40\},
 \qquad L_i=(1+t_i)c/2.
$$

For each node let $F_i$ be a certified lower bound for the type-averaged integral of $g_m(L_i)$ divided by $Z'$. Write $F$ for the linear interpolant of the lower bounds, extended constantly after $0.40$. Set

$$
 V_m=\prod_{\substack{19<p\le10^5\\p\mid m}}(1-1/p),\qquad
 t=1/V_m-1.
$$

Interpolate the actual allocations at the same $t$, using the last one for $t\ge0.40$, and multiply by $Y_m$. All entries of a row share $V_m$ and $Y_m$. Thus the interpolation preserves the row bound, and each resulting $a_m$ is at most $Y_m(1+t)c/2\le c/2$.

Let $V$ denote the random finite product in which each prime $19<p\le10^5$ is included independently with probability $1/p$. The Chinese remainder theorem makes these choices independent of the 2,304 types. In (5) enlarge $R$ to include these primes. The remaining common Euler factor cancels between the assignment and the normalizing moment. Consequently, for $A=\lim B^{-1}\sum_m a_m$,

$$
 \sum_m a_m=BA+O(\log B),\qquad
 \frac{A}{Z_\ast}\ge
 \frac{\mathbb E[V F(1/V-1)]}{\mathbb E[V]}.
$$

The additional modulus is fixed as $B$ grows.

### A global polynomial bound

Write $\alpha=0.13765$, $\beta=0.085$ and $\delta=0.18$. On each interval starting at $t_i$, including the last half-line, the verifier checks the quadratic inequality

$$
 F(t)-F_0-\alpha t+(\beta+\delta t_i)t^2\ge0
$$

at the vertex if it lies in the interval, or at the nearest endpoint otherwise. Hence $F(t)\ge F_0+\alpha t-\beta t^2-\delta t^3$ everywhere on $t\ge0$.

For $j=1,-1,-2$ compute

$$
 M_j=\mathbb E[V^j]=
 \prod_{19<p\le10^5}\left(1+\frac{(1-1/p)^j-1}{p}\right).
$$

Multiplying the cubic by $V$ and taking expectations gives

$$
 \frac{A}{Z_\ast}\ge F_0+
 \frac{\alpha(1-M_1)-\beta(M_{-1}-2+M_1)
 -\delta(M_{-2}-3M_{-1}+3-M_1)}{M_1}.
$$

With outward rounding at scale $10^{36}$ the check gives $F_0>0.498606793431$ and a correction greater than $0.001393487042$. Summing at full precision gives

$
 \frac{A}{Z_\ast}>0.50000028047375852579.
$

This proves the last case of (3), completing the proof of (1).

## 7. Transfer to the count and computation of the constant

Since $b+h\le u-k$, (1) gives the uniform orbit loss required in equations (1) and (2) of the [full-grid paper](../paper.tex). We use that paper's common-minor divisibility, Casoratian and [fixed-span](../notes/odd-zeta-count-fixed-span.md) arguments, including the [limiting exponent estimate](../notes/odd-zeta-count-fixed-span-limit.md). In particular $B\asymp(s^2/\log s)^{1/3}$ gives $B\log B=o(s)$, which absorbs the error in (1) in the degree estimate. The resulting bound is

$$
 \mathcal L\ge C,\qquad
 C=(K_\ast-\gamma)
 \left(\frac{3\pi^2}{16(Z_\ast^2/\gamma-W_\ast)}\right)^{1/3}.
$$

To enclose (4), use the full Euler products and divide out the factors in $\mathcal P$. The first product is $6/\pi^2$. For the second use

$$
 \prod_p(1-2p^{-2}+p^{-3})=
 \frac{36}{\pi^4}\prod_p\left(1+\frac{1}{(p-1)(p+1)^2}\right).
$$

The rightmost product is rounded outwards at scale $10^{35}$ up to $H=10^6$. Its tail lies between $1$ and $(1-1/(2H^2))^{-1}$ because $(p-1)(p+1)^2>p^3$ and $\sum_{n>H}n^{-3}\le1/(2H^2)$. The alternating series for $\pi=16\arctan(1/5)-4\arctan(1/239)$ supplies rational endpoints. The checks give

$$
\begin{aligned}
 0.707880018184&<K_\ast<0.707880018185,\\
 0.130922118954&<Z_\ast<0.130922118955,\\
 0.032681710902&<W_\ast<0.032681710903.
\end{aligned}
$$

The unrounded bounds verify $c\gamma<Z_\ast$ and $Z_\ast^2/\gamma>W_\ast$. Comparing rational cubes gives

$$
 1.730833924012<C<1.730833924013.
$$

The upper endpoint applies to $C$ at the specified parameters.

## Reproduction

Run these commands in the directory containing this note with Python 3.9 or later, assertions enabled, and Node.js 18 or later.

~~~text
python -B odd-zeta-count-round50-opt.py
node odd-zeta-count-round50-independent.js
python -B odd-zeta-count-round50-rank.py
~~~

The [main script](odd-zeta-count-round50-opt.py) invokes the [integer integration for $q=2$](odd-zeta-count-round50-cover-opt.js), verifies the remaining support cases, and computes the coefficient. The [independent check](odd-zeta-count-round50-independent.js) recomputes the moments and coefficient via a second Euler factorization. The [Python-only check](odd-zeta-count-round50-rank.py) uses the direct rule in Section 5 for both small cases with $c=0.402$ and $\gamma=0.332868524185$. It gives $1.730166314312<C<1.730166314313$.

The scripts check the finite arithmetic in the proof. The mathematical argument for the limiting estimates and the transfer to odd zeta values is given above and in the cited paper.
