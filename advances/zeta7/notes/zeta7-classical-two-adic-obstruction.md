# 经典四阶导数行列式的 2 进分母障碍

对四分之一平移、维数 $K=3n/2$ 的经典核，可以精确求出行列式多项式最高次系数的 $2$ 进赋值。仅素数 $2$ 就使逐系数清分母的对数成本至少为 $(18\log 2+o(1))n^2=(12.476649\ldots+o(1))n^2$，超过现有实衰减界留给 $p\le 2n$ 的 $7.917n^2$ 预算。假定 $\zeta(7)$ 为确定的有理数后，代入可能产生另外的约分。实际实衰减指数的上界也仍待确定。

## Setting and exact statement

Use the [classical four-derivative kernel](zeta7-classical-derivative-gate.md), with $4\mid n$, $N=3n$, $M=N/2$, and $Y=x^2$. The row basis in the determinant is $Y^i/(2i)!$, $0\le i<K$. Include the kernel scalar $(n!)^6$, as in the real-rate calculation. If $D_{n,K}(X)$ is the affine-moment determinant with formal target $X$, then
$$
v_2([X^K]D_{n,K})=
 K\bigl(4+6v_2(n!)-6n\bigr)
 +\sum_{i=0}^{K-1}\left[v_2(i!)+v_2((2N-2K+2+i)!)-6v_2((N-i)!)-2v_2((2i)!)\right].\tag{1}
$$
The conclusion holds for $K=M$, and the coefficient identity itself applies to the target matrix for $1\le K\le N+1$ if the target is defined by the order-three residues. In the original classical series, keep the supported degree range so that the fourth-derivative sum has the stated affine expansion. The cutoff shift does not affect this coefficient: the coefficient of $X$ is $360$ times the sum of the third-order Laurent coefficients.

## Exact base moment evaluation

Let $P_N(x)=\prod_{k=0}^N(x-k+M)$. First use the easier kernel $2x(n!)^6/(2^{6n}P_N(x)^4)$ and let $\mathcal B_0(R)$ be its classical target coefficient for the multiplier $R(Y)$. For $0\le i\le N+1$ define the monic polynomials
$$
Q_i(Y)=\prod_{r=0}^{i-1}\bigl(Y-(M-r)^2\bigr).
$$
The Gram entries, for $i,j\le N$, are
$$
\mathcal B_0(Q_iQ_j)=C_0\frac{(-1)^{i+j}}{(N-i)!^2(N-j)!^2}\frac{(2N-i-j)!}{(N-i-j)!},
\qquad C_0=\frac{720(n!)^6}{2^{6n}N!}.\tag{2}
$$
The factorial ratio is interpreted as zero when $i+j>N$.

To prove (2), at the pole $x=k-M$ write the order-three Laurent coefficient as the first derivative of the analytic regular factor. The logarithmic derivative of the other pole factors at this point is $-4(H_k-H_{N-k})$. It agrees with the derivative in $\epsilon$ of $\Gamma(k+1+\epsilon)^{-4}\Gamma(N-k+1-\epsilon)^{-4}$ divided by its value. Thus
$$
\mathcal B_0(R)=\frac{360(n!)^6}{2^{6n}}\left.\frac{d}{d\epsilon}\sum_{k=0}^N
\frac{(2k-N+2\epsilon) R((k-M+\epsilon)^2)}{\Gamma(k+1+\epsilon)^4\Gamma(N-k+1-\epsilon)^4}\right|_{\epsilon=0}.\tag{3}
$$

Put $a=-N+2\epsilon$ and $b=c=d=-N+\epsilon$. Apart from a common gamma factor, the weights of the sum in (3) are $(-N+\epsilon)_k^4/(1+\epsilon)_k^4$. For its first derivative at zero they can be replaced by the very-well-poised weights
$$
w_k(\epsilon)=\frac{(a)_k(b)_k(c)_k(d)_k}{k!(1+a-b)_k(1+a-c)_k(1+a-d)_k}.
$$
In fact their logarithmic derivative differs from the original by $H_k+H_{N-k}-H_N$, which is symmetric under $k\mapsto N-k$. Its contribution is therefore zero against the odd center factor and the even test polynomial. The derivative of the common gamma factor likewise multiplies a zero sum. For $k>N$, each of the four upper Pochhammer symbols in $w_k$ vanishes at $\epsilon=0$, so extending the derivative sum to infinity causes no change. The series with the polynomial factors converges normally near zero. For $i,j\le N$ the summand after inserting $Q_iQ_j$ is $O(k^{-3+\eta})$ for arbitrarily small fixed $\eta>0$, by the gamma-ratio estimates.

Shifting $b\mapsto b+i$ multiplies the $k$-th term by $Q_i((k+a/2)^2)/T_i$, with $T_i=(b)_i\Gamma(1+a-b)/\Gamma(1+a-b-i)$. Here $b-a/2=-M$, independently of $\epsilon$. Shifting $c$ analogously inserts $Q_j$. Dougall's sum then evaluates the series whose terms are $(a+2k)w_k(\epsilon)Q_iQ_j$ as
$$
\frac{a(b)_i(c)_j\Gamma(1+\epsilon)^3\Gamma(1+2N-i-j-\epsilon)}
 {\Gamma(1-N+2\epsilon)\Gamma(1+N-i-j)\Gamma(1+N-i)\Gamma(1+N-j)}.
$$
Differentiating at zero, the only surviving term comes from the simple zero of $1/\Gamma(1-N+2\epsilon)$. Since $N$ is even it gives $2(-1)^{i+j}(N!)^3(2N-i-j)!/[(N-i-j)!(N-i)!^2(N-j)!^2]$. For $i+j>N$ the expression vanishes by the fixed reciprocal gamma factor. Applying the common factor $(N!)^{-4}$ in (3) gives (2). This uses the nonterminating very-well-poised ${}_5F_4(1)$ sum, with the first derivative recovering the finite residue sum. [Dougall's original paper](https://www.cambridge.org/core/journals/proceedings-of-the-edinburgh-mathematical-society/article/on-vandermondes-theorem-and-some-more-general-expansions/08C00E935E5D3139F9FEDED470EBDB20), [DLMF 16.4.9](https://dlmf.nist.gov/16.4.E9).

## Base Gram determinants and the integral multiplication matrix

Let $A_{ij}=(2N-i-j)!/(N-i-j)!=N!\binom{2N-i-j}{N}$. Applying unit triangular forward differences of order $i$ to row $i$ gives $(-1)^i N!\binom{2N-i-j}{N-i}$. Factor $(N-i)!^{-1}$ from row $i$ and $(N-j)!^{-1}$ from column $j$ of the transformed matrix and reverse both rows and columns. The determinant reduces to a factorial Hankel determinant with moments $(2N-2k+2+i+j)!$. Its value is $\prod_{i=0}^{k-1}i!(2N-2k+2+i)!$, by monic Laguerre norms for the gamma weight. Set $C=C_0N!=720(n!)^6/2^{6n}$. Including the factors in (2), the base Gram determinant in any monic basis is
$$
\det\mathcal B_0^{[k]}=(-1)^{k(k-1)/2}C^k\prod_{i=0}^{k-1}\frac{i!(2N-2k+2+i)!}{(N-i)!^6},\qquad k\le N+1.\tag{4}
$$
In particular the norms of the monic orthogonal polynomials $\pi_m$, defined algebraically by the nonsingular Gram determinants, are
$$
h_m=C(-1)^m\frac{m!(2N-2m)!(2N-2m+1)!}{(N-m)!^6(2N-m+1)!},\qquad 0\le m\le N.\tag{5}
$$

Write $\pi_m=Q_m+c_mQ_{m-1}+\cdots$. To get $c_m$, apply the same row differences to the $m$ orthogonality equations in the $Q_j$ coefficients $u_j$ of $\pi_m$. Write $w_j=(-1)^j/(N-j)!^2$ and reverse the column order. The polynomial with coefficients $v_{j'}=w_{m-j'}u_{m-j'}/(N-m+j')!$ is orthogonal to degrees below $m$ for the gamma weight of exponent $2N-2m+1$, by reversal of the rows as well. The ratio of its linear and constant coefficients is $-m/[2(N-m+1)]$ by the Laguerre coefficient formula. In terms of the original coefficients that ratio is $-c_m/(N-m+1)^3$, so
$$
c_m=m(N-m+1)^2/2.
$$
The annihilator of the residue functional is $Y\prod_{j=1}^M(Y-j^2)^2=Q_{N+1}(Y)$: it kills the value term at zero and both value and derivative at every other node. Thus the finite quotient of dimension $N+1$ is nondegenerate by (4), and $\pi_{N+1}=Q_{N+1}$ is admissible in the terminal recurrence with $c_{N+1}=0$.

Multiplication by $Y$ in the monic orthogonal basis has the usual three-term form. From the subleading coefficients and (5), its diagonal and subdiagonal coefficients are respectively
$$
\alpha_m=\frac{N^2}{4}+\frac{m-(N-m)^2}{2},\qquad
\beta_m=-\frac{m(N-m+1)^4(2N-m+2)}{4(2N-2m+1)(2N-2m+3)}\quad (m\ge1).
$$
These are 2-integral for even $N$. For $\alpha_m$ the parity of $(N-m)^2$ is that of $m$. For $\beta_m$, if $m$ is odd the fourth power in the numerator supplies a factor 16; if $m$ is even the two outer factors supply a factor four. The leading off-diagonal coefficient is one. In particular the full multiplication matrix is integral in the 2-local ring, including paths that pass above the cutoff dimension $K$. [DLMF Laguerre orthogonality and norms](https://dlmf.nist.gov/18.3), [Laguerre coefficients, DLMF 18.5.12](https://dlmf.nist.gov/18.5.E12).

## Restoring the true numerator and deriving the obstruction

The true target functional is $R\mapsto\mathcal B_0(U R)$, with
$$
U(Y)=\prod_{j=0}^{n/2-1}\bigl((2j+1)^2-4Y\bigr)^6,
$$
because the paired half-integer numerator factors yield exactly this polynomial after taking out $2^{-6n}$. Its constant coefficient is a unit and its other coefficients are divisible by four. If $J$ denotes the full integral multiplication matrix from the preceding section, then $U(J)\equiv U(0)I\pmod4$. In the $\pi_i$ basis, the top $K\times K$ block of the true target Gram matrix is the norm diagonal from (5) times the top block of $U(J)$. This top block has unit determinant. Therefore the target determinant has exactly the base valuation, with no unproved cancellation or truncation of multiplication paths. Returning from monic to factorial-normalized rows and columns gives (1).

For $K=3n/2$, substituting $v_2(m!)=m+O(\log n)$ into (1) gives $-4NK+O(n\log n)=-18n^2+O(n\log n)$. For the Gauss valuation of $D_{n,K}$ one has $v_2(D_{n,K})\le v_2([X^K]D_{n,K})$. Hence every integer multiplier that clears all coefficients has 2-part logarithm at least $(18\log 2+o(1))n^2$, already beyond the current coefficientwise allowance $7.917n^2$. This argument measures a coefficientwise denominator. It neither excludes extra divisibility after substituting one fixed rational number for $X$, nor supplies an upper bound on the true real decay exponent, nor bounds any cancellation by positive primitive content at other primes.

The [standalone exact checker](../checks/zeta7-classical-two-adic-obstruction-check.py) compares (2) to the original Laurent target functional, then computes the true target determinant valuations independently by modular elimination and compares them to (1).
