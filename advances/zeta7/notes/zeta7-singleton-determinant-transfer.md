# A classical singleton auxiliary-prime gate and its real-scale obstruction

## What the two preprints supply

Liu v1, dated 6 October 2026, constructs a $2n\times2n$ matrix whose entries are rational affine forms in the seven classical values $\zeta(7),\ldots,\zeta(19)$ at odd arguments. Its normalization is primitive content of a polynomial in all seven variables. The auxiliary prime $p=55n+1$ gives a matrix congruence $p^2H_n(X)=VWV^T$ with invertible Vandermonde factor when all seven rational coordinates are $p$-integral. That is enough to prove nonvanishing under joint rationality. It does not isolate the first coordinate. I read the author's PDF and checked the registered theorem statement, without rerunning the full Lean build. [Liu manuscript](https://github.com/AlexxxxxLiu/odd-zeta-seven-lean/blob/main/paper/seven-odd-zeta-values-v1.pdf), [statement and proof overview](https://github.com/AlexxxxxLiu/odd-zeta-seven-lean/blob/main/RESULT.md).

I. K. v2 claims an irrationality theorem for $\zeta_2(7)$, the Kubota–Leopoldt value. Its moment functional uses a Volkenborn integral. The quantitative mechanism couples an $n^2$-scale 2-adic gain with an archimedean energy upper bound and an odd-prime denominator upper bound. The extra quadratic term arises from the factorials in the integer-valued Vandermonde basis. The numerical balance applies to the 2-adic form and its specific nodes. The manuscript says it did not investigate a transfer to archimedean zeta values. [I. K. v2](https://zenodo.org/records/23058762).

## Exact one-coordinate Hankel reduction

Define $h_j=\sum_{l=1}^j l^{-7}$, $h_0=0$, and the $d\times d$ Hankel matrix $H_d(X)=(X-h_{i+j})_{0\le i,j<d}$. The measure
$$
d\mu(x)=\frac{(-\log x)^6}{720(1-x)}\,dx\qquad (0<x<1)
$$
has moments $\zeta(7)-h_j$. This follows by expanding $(1-x)^{-1}$ and evaluating the logarithmic elementary beta moment. Hence $H_d(\zeta(7))$ is the positive-definite Gram matrix of the powers in this measure. The change of basis to $1,(1-x),x(1-x),\ldots,x^{d-2}(1-x)$ is unimodular. With $q=d-1$, the transformed formal matrix is
$$
\begin{pmatrix} X&U^T\\ U&B_q\end{pmatrix},\qquad
U_i=(i+1)^{-7},\quad (B_q)_{ij}=(i+j+1)^{-7}-(i+j+2)^{-7},\quad 0\le i,j<q.
$$
Here $B_q$ is positive definite over $\mathbb R$, and the Schur complement gives
$$
\det H_d(X)=\det B_q\,(X-A_d),\qquad A_d=U^T B_q^{-1}U\in\mathbb Q.\tag{1}
$$
Thus primitive normalization is exactly the primitive integer linear form $b_dX-a_d$, with $A_d=a_d/b_d$ reduced and $b_d>0$. If one uses this determinant for irrationality, the relevant real error is $b_d(\zeta(7)-A_d)$.

## Auxiliary-prime gate for the singleton

Let $q=p+r$, where $p$ is a prime other than 2 and 127, $0\le2r<p$, and $2q<p^2$. Suppose the small rational matrix $B_r$ has p-adic unit determinant, with the empty determinant equal to one. Then
$$
p^7 A_d\equiv\frac{128}{127}\pmod p,\qquad v_p(A_d)=-7.\tag{2}
$$
In particular $\det H_d(X)\ne0$ for every p-integral rational $X$ at $d=p+1$, or at any admissible offset with the stated unit condition. This is a direct one-coordinate analogue of the auxiliary-prime gate.

To prove (2), remove the active pole terms exactly, writing $B_q=p^{-7}S+T$ with $T$ p-integral, and $U=p^{-7}e_{p-1}+u$ with $u$ p-integral. Let $\eta=2^{-7}$. The only nonzero anti-diagonals of $S$ have sums $p-2,p-1,2p-2,2p-1$ and coefficients $-1,1,-\eta,\eta$, respectively. For $0\le i<r$, row $p+i$ is $\eta$ times row $i$. The top-left $p\times p$ block $S_0$ is p-integrally invertible. Indeed reversing columns yields the equations $v_i-v_{i+1}$ for the first $p-1$ rows and $v_{p-1}-\eta v_0$ for the last. Thus
$$
e_{p-1}^T S_0^{-1}e_{p-1}=\frac1{1-\eta}.
$$
Complete the first $p$ standard basis vectors by the radical vectors $e_{p+i}-\eta e_i$, $0\le i<r$. This is a p-integral unimodular change of basis, and the singular part of the new matrix is supported only in its leading block. Its radical block is congruent to $(1-\eta)^2 B_r$: each non-p denominator in that block reduces to the corresponding small denominator, since $i+j+2\le2r<p$, and the pole terms cancel exactly. The radical block is therefore p-integrally invertible. The Schur complement of that block has form $p^{-7}(S_0+p^7 C)$ with $C$ p-integral. The corresponding effective vector is $p^{-7}(e_{p-1}+p^7 v)$, with $v$ p-integral, since the singular vector annihilates the radical. Equation (2) follows by multiplying the quadratic form by $p^7$ and reducing modulo $p$.

## Why the real scale changes after primitive normalization

Equation (1) identifies the exact normalized error with the endpoint Christoffel function,
$$
\zeta(7)-A_d=\min_{\deg P<d,\ P(1)=1}\int_0^1P(x)^2\,d\mu(x)=\Theta(d^{-12}).\tag{3}
$$
The minimization identity is the same Schur complement in the polynomial basis above. For the order, compare the density of $\mu$ below by $(1-x)^5/720$ and above by $C x^{-1/2}(1-x)^5$. The lower bound uses $-\log x\ge1-x$; the upper uses boundedness of $x^{1/2}((-log x)/(1-x))^6$. For the two Jacobi weights $(1-x)^5x^\beta$, $\beta=0,-1/2$, the reciprocal endpoint Christoffel function is the sum of squared normalized Jacobi polynomials at 1 over indices $0,\ldots,d-1$. The unnormalized values there are $\binom{j+5}5$, and their squared norms are of order $j^{-1}$ by the Jacobi norm formula. The sum is of order $d^{12}$. Monotonicity of the variational minimum in the weight proves (3). The factor $\det B_q$ carrying the raw determinant's extra real scale is also its rational leading coefficient. [Jacobi endpoint values and norms](https://dlmf.nist.gov/18.3).

There are subsequences where this actual rational normalization provably prevents the desired strict smallness. Fix $M\ge2$. By Maynard's bounded-cluster theorem, arbitrarily large intervals of a fixed bounded length contain $M$ primes. For each chosen cluster take $q$ to be its largest prime. At its other primes, $r=q-p$ belongs to a fixed finite set. Since each $B_r$ is positive definite rational, its determinant is p-integral and a unit outside finitely many primes depending on the finite set. For large clusters, (2) applies at every selected prime. Consequently $b_d\gg_M d^{7M}$ and $b_d(\zeta(7)-A_d)\gg_M d^{7M-12}$ there. The obstruction is for these determinant approximants along those subsequences. It is not a statement about every index or a different moment kernel. [Maynard, Small gaps between primes](https://annals.math.princeton.edu/2015/181-1/p07).

## Classical pole transfer from the 2-adic paper

There is also a direct pole-level transfer, separate from the simple Hankel example above. Keep the rational kernel from I. K.,
$$
W_n(t)=(2t+n)\bigl((t+1/2)_n\bigr)^6\Big/\prod_{k=-n}^{2n}(t+k)^4,
$$
where $(t+1/2)_n$ is the rising factorial, then use the real fourth-derivative sum
$$
\mathcal L(P)=\sum_{t=n+1}^{\infty}\bigl(P(t+n/2)W_n(t)\bigr)^{(4)}.
$$
For even $P$ of degree at most $6n+1$, this convergent series lies in $\mathbb Q+\mathbb Q\zeta(7)$. Indeed the entry kernel is odd under $t\mapsto-n-t$, all its poles have order at most four, and its degree at infinity is at most $-2$. Reflection cancels sums of Laurent coefficients of even orders. The sum of the simple-pole coefficients is zero from the decay. Summing the fourth derivatives of the remaining third-order poles gives only $\zeta(7)$ and rational harmonic corrections. Explicitly, with $w_{k,\ell}$ the Laurent coefficients of $W_n$ at $-k$, its $\zeta(7)$ coefficient is
$$
360\sum_{k=-n}^{2n}\left(w_{k,3}P(n/2-k)+w_{k,4}P'(n/2-k)\right).
$$
Thus even monomial products yield an explicit classical singleton determinant of size at most $\lfloor(6n+5)/4\rfloor$. This degree restriction comes from the monomial basis $x^{2i}$, $0\le i<K$, which requires $4(K-1)\le6n+1$. It is distinct from the larger moment matrix in the 2-adic proof. No classical denominator budget or normalized real decay sufficient for irrationality follows from this transfer. The companion checker verifies the pole cancellation and nonzero coefficient in exact finite examples, and separately checks (2) using exact rational inversion.
