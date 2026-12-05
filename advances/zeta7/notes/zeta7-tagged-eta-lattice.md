# Auxiliary primes for bounded-coefficient combinations of alternating Padé forms

将辅助素数 $p$ 和清分母素数 $q$ 放在不相交的区间，就可以在同一批 Padé 形式中选择多项式有界的整数系数。若 $\zeta(7)$ 有理，组合在专属素数处具有负赋值，因此非零。对下面的参数，充分分母的指数约为 $31.35417n$，实数端的衰减指数约为 $1.56974n$。归一化上界仍有约 $29.78442n$ 的正缺口。

The prime $p$ assigned to each shift lies above every earlier profile's support. The denominator-clearing primes $q$ lie below $n$. This separation makes the rational-specialization nonvanishing test exact while allowing polynomially growing coefficients. In one explicit family the certified normalized exponent improves over the fastest individual form with the same support and the same initial two free layers.

## What transfers from the Goldbach countermodels

Goldbach desk PR #7983 registers six frozen tasks. Its four Red A tasks ask whether a surrogate weight can pass restricted families of tests while its target coefficient vanishes. Its two Red B tasks retain actual arithmetic and try to bound stronger quantities on ranges that can be used for the target. Acceptance of the task split provides fixed statements and interfaces. [Goldbach task split #7983](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/7983).

The Liouville family shadow gives a single reflection-free subset that controls all specified progression windows, square-divisor layers, and damped Liouville and Möbius weights for every real damping parameter in $[0,1]$. Its proof adds finitely many cumulative factor-count rows and uses summation by parts for the damping. This supports using a separate target-sensitive test after satisfying many uniform controls. In the Padé lattice below the prime incidence is triangular and yields that test exactly. [Frozen Liouville statement](https://raw.githubusercontent.com/CGandGameEngineLearner/goldbach-proofs/main/research/problems/goldbach/routes/rough-fifth-parity/tasks/L-goldbach-red-team-a-liouville-family-shadow.json), [Lean proof on the desk's main branch](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/main/lean/Conjectures/Goldbach/RedTeamALiouvilleFamilyShadow.lean#L1681).

The role of preserving a specific nonzero coordinate rather than making all coordinates independent also occurs in Proposition 1 of Fischler's Siegel paper. The elementary auxiliary-prime proof below applies directly to a rational specialization and does not use his multiplicity estimate. [Fischler, Linear independence of odd zeta values using Siegel's lemma](https://arxiv.org/abs/2109.10136).

## The alternating Padé family

Take even positive $n$, let $u=-\log x$, and set
$$
A_n(x)=\sum_{j=0}^n\binom nj^2x^j,\qquad
B_n(x)=2\sum_{j=0}^n\binom nj^2(H_{n-j}-H_j)x^j.
$$
Its real form is
$$
L_{n,m}=\int_0^1\frac{x^m u^2}{1+x}(u^2A_n(x)^2-B_n(x)^2)^2\,dx
=C_{n,m}\eta(7)-P_{n,m},\quad C_{n,m}=720(-1)^m A_n(-1)^4.
$$
Here $\eta(7)=63\zeta(7)/64$. The rational part $P_{n,m}$ is obtained by pairing the signed coefficients of the three polynomials $x^m A_n^4, x^m A_n^2B_n^2, x^m B_n^4$ with $H_j^{\eta,w}=\sum_{k=1}^j(-1)^{k-1}/k^w$ at weights $w=7,5,3$ and multipliers $720,-48,2$. Since $B_n(-1)=0$, the two lower odd weights disappear. The common bound is $d_{m+4n}^7P_{n,m}\in\mathbb Z$, where $d_M=\operatorname{lcm}(1,\ldots,M)$. This follows from $d_nB_n\in\mathbb Z[x]$ and the common weight sum $w+\deg_{B}=7$ in the three terms. [Rivoal's primary source for the logarithm Padé remainder](https://ems.press/content/serial-article-files/38218?nt=1).

We use the real estimate already proved via the two positive Padé saddles. For $m/n\to\delta>0$, the real decay exponent is
$$
g(\delta)=(4+\delta)\log(4+\delta)-\delta\log\delta-4\log 4.
$$
The estimate at $m=\lceil n/2\rceil$ suffices for the upper bound on all profiles below, since the positive integral is decreasing in $m$. The division by $1+x$ changes neither saddle rate.

## Separate primes prevent a short combination from vanishing under rationality

For each prime $p_i$ in
$$
J_n=(9n/2,55n/12],
$$
take $m_i=p_i-4n$ and order the primes increasingly. The largest head index in this profile is exactly $p_i$. At $p_i>n$, the Padé numerators are integral locally. Consequently the only contribution to $p_i^7P_{n,m_i}\pmod{p_i}$ comes from the top coefficient of $x^{m_i}A_n^4$, which is 1. As the exponent $p_i$ is odd, this gives
$$
p_i^7 P_{n,m_i}\equiv-720\pmod{p_i}.
$$
All profiles with smaller tags have head index strictly below $p_i$, so their rational parts are integral at $p_i$. If $c=(c_i)\in\mathbb Z^{|J_n\cap\mathbb P|}$ is nonzero with $|c_i|<n^7$, let $i_*$ be the largest nonzero index. Then for every $X\in\mathbb Q$ integral at $p_{i_*}$,
$$
 v_{p_{i_*}}\left(\sum_i c_i(C_{n,m_i}X-P_{n,m_i})\right)=-7+v_{p_{i_*}}(c_{i_*})<0.
$$
Indeed all coefficient terms $C_{n,m_i}X$ are locally integral, and $0<|c_{i_*}|<n^7<p_{i_*}^7$. For every fixed rational $X$, all the growing primes are eventually prime to its denominator. The conclusion needs neither separation between the real values nor a nonzero sum of the target coefficients. That is sufficient for nonvanishing under a rationality hypothesis. It gives no unconditional claim about the true real specialization when $\eta(7)$ is irrational.

## Clear an entire band and all sufficiently small primes

Put $M=\lfloor55n/12\rfloor$ and $I_n=(11n/12,n)$. At any prime $q\in I_n$, write $n=q+a$, so $a$ is odd and every profile has $0\le m_i<q$. The inequality $m_i+4a<q$ follows from $m_i+4n\le55n/12<5q$. The usual two-layer compression then gives $q^5 P_{n,m_i}\in\mathbb Z_{(q)}$. For completeness, normalize $B_n$ by $q$. In the signed coefficient series for $A_n$ and $qB_n$, every coefficient whose base-$q$ residue digit exceeds $a$ is zero modulo $q^2$ by the squared binomial. The low block reduces to a scalar times $A_a(-x)$ and its sum is zero modulo $q$ because $a$ is odd. In all three terms the product has four low factors, and the shift and low degrees cause no carry across a $q$-block. After normalizing $P_{n,m_i}$ by $q^7$, the harmonic weight in a block is constant modulo $q^2$. The signed block products thus yield zero modulo $q^2$.

Impose $\sum_i c_i q^5P_{n,m_i}\equiv0\pmod{q^5}$ for every such prime. Also impose exact integrality of $\sum_i c_i P_{n,m_i}$ at all primes $q\le n/48$, charging the full sufficient order $q^{7\lfloor\log_q M\rfloor}$. Each congruence row contributes at most its modulus to the index of the common kernel, so by the prime number theorem this index is at most
$$
\exp\!\left(\left(\frac5{12}+\frac7{48}+o(1)\right)n\right)=\exp\!\left(\left(\frac9{16}+o(1)\right)n\right).
$$
Prime-power contributions beyond the first in the small region are $o(n)$. The number of tag primes is $(1/12+o(1))n/\log n$, making the logarithm of the box radius product $(7/12+o(1))n$. The strict inequality $7/12>9/16$ permits Minkowski's theorem on the open cube $\|c\|_\infty<n^7$. The resulting vector is nonzero and retains the triangular-prime certificate above.

Thus a sufficient denominator for the combined rational part is
$$
D_n=\frac{d_M^7}{\displaystyle \prod_{q\in I_n\cap\mathbb P}q^7\prod_{q\le n/48,\,q\in\mathbb P}q^{7\lfloor\log_q M\rfloor}}.
$$
Its log rate is $7(55/12-1/12-1/48)=1505/48$. The combined real form remains bounded above in absolute value by $e^{-n g(1/2)+o(n)}$, by the polynomial coefficient bound and positive monotonic integrals.

## Comparison and limit

An individual form with maximal support in this family has decay rate $g(7/12)$, and the same initial two layers in $I_n$ give the certified sufficient denominator rate $7(55/12)-2/12$. The additional denominator saving above is $9/16$. The real loss is at most $\log(9)/12$ since $g'(v)=\log(1+4/v)$ for $v\in[1/2,7/12]$. The certified normalized exponent therefore improves by at least
$$
\frac9{16}-\frac{\log9}{12}>0.37.
$$
With these parameters the exact expression for the certified gain is $9/16-[g(7/12)-g(1/2)]$, approximately $0.38522$ per $n$. The comparison uses the same maximal support and the same initial two-layer denominator information. The individual form could have other arithmetic savings. The total rate $1505/48-g(1/2)$ is about $29.78442$, so irrationality of classical ζ(7) remains unresolved.

The standalone checker `zeta7_tagged_eta_lattice_check.py` uses only Python's standard library. It verifies 28 exact triangular residues at the tags, then constructs six exact congruence lattices and verifies 25 clearance rows and a surviving tag in every example. In two finite examples the reduced vector also lies inside the asymptotic $n^7$ box. The existence proof for all sufficiently large even $n$ is the PNT and Minkowski argument above.
