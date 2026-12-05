# 比例短区间中的二元素数补全

固定正比例区间 $I_1,I_2,J$，各区间是规模参数 $d$ 乘以一个固定的、远离零的区间。假定对每个 $n\in J$，
$$
\left|I_2\cap\tfrac12(n+I_1)\right|\ge\eta d
$$
对某个固定 $\eta>0$ 成立。则对任意固定 $A>0$，除至多 $O_A(d(\log d)^{-A})$ 个素数 $q\in J$ 外，方程
$$
2P_2-P_1=q,\qquad P_1\in I_1,\quad P_2\in I_2
\tag{1}
$$
有至少 $c d/(\log d)^2$ 组素数解。这个几乎处处结论是无条件的，常数可以依赖固定区间及 $\eta$。同一个 $q$ 可以同时满足任意固定有限组区间条件，只需取各例外集的并。

## 圆法证明

令 $e(z)=e^{2\pi iz}$，$S_i(\theta)=\sum_{m\in I_i\cap\mathbb Z}\Lambda(m)e(m\theta)$，其中 $\Lambda$ 是 von Mangoldt 函数。带权表示数是 $S_1(-\theta)S_2(2\theta)$ 的第 $n$ 个 Fourier 系数。用参数 $P=(\log d)^B$ 和分母 $b\le P$ 划分主弧 $|\theta-a/b|\le2P/d$（模 1），其中 $(a,b)=1$。当 $d$ 充分大时，主弧两两不相交。

**次弧。** 取 Dirichlet 逼近，其分母 $b\le\lfloor d/P\rfloor$，误差至多 $1/(b\lfloor d/P\rfloor)$。若 $\theta$ 不在主弧，则 $b>P$。Vinogradov–Vaughan 估计对区间的两个端点分别应用，给出
$$
\sup_{\theta\in\mathfrak m}|S_1(-\theta)|
\ll (dP^{-1/2}+d^{4/5})(\log d)^4.
$$
这里仅第一个因子需要次弧一致界。因为 $\theta\mapsto 2\theta$ 保持圆上的归一化测度，Parseval 给出 $\int_0^1|S_2(2\theta)|^2d\theta\ll d\log d$。记次弧系数为 $E(n)$。再用 Bessel 不等式，
$$
\sum_{n\in\mathbb Z}|E(n)|^2
\ll (d^3/P+d^{13/5})(\log d)^9 .
\tag{2}
$$
只要 $B>A+10$，满足 $|E(n)|>c_0d$ 的整数就至多有 $O_{A,c_0}(d(\log d)^{-A})$ 个。 [Vinogradov–Vaughan 估计的具体形式，命题 4.1](https://arxiv.org/html/2607.27282v2#S4.SS3)

**主弧。** 写 $\theta=a/b+\beta$，$b_2=b/\gcd(2,b)$，并记 $V_i(\xi)=\int_{I_i}e(x\xi)\,dx$。对模 $b$ 或 $b_2$ 的每个既约剩余类使用 Siegel–Walfisz 定理和分部求和，得到
$$
S_1(-\theta)=\frac{\mu(b)}{\varphi(b)}V_1(-\beta)+O_C(d(\log d)^{-C}),\qquad
S_2(2\theta)=\frac{\mu(b_2)}{\varphi(b_2)}V_2(2\beta)+O_C(d(\log d)^{-C}).
$$
与模数不互素的非零项来自其素因子的幂，其总权可并入误差。参数 $B$ 固定后，误差的对数幂 $C$ 可以任意大。所有弧长之和为 $O(P^3/d)$，因此乘积展开后的总主弧误差是 $o(d)$。 [Walfisz 原论文](https://link.springer.com/article/10.1007/BF01218882) · [带权主弧中使用的形式](https://arxiv.org/html/2607.27282v2#S4.SS1)

主弧积分的算术系数是
$$
\sum_{b\le P} c_b(n)\frac{\mu(b)}{\varphi(b)}\frac{\mu(b_2)}{\varphi(b_2)},
$$
其中 $c_b$ 是 Ramanujan 和。因为目标 $n=q$ 是与 $d$ 同阶的奇素数，对充分大的 $d$，每个 $b\le P$ 都和 $q$ 互素，所以 $c_b(q)=\mu(b)$。写 $b=h$ 或 $2h$，其中 $h$ 是奇数，两种情形分别给出相同的 $\mu(h)/\varphi(h)^2$。因此上式在目标素数上一致趋于
$$
\mathfrak S_*=2\prod_{\ell>2\atop\ell\text{ 素数}}\left(1-\frac1{(\ell-1)^2}\right)>0.
\tag{3}
$$
乘积与级数绝对收敛。系数 2 来自奇偶局部条件。对大的素数 $P_1,P_2$，$2P_2-P_1$ 必为奇数。

**实数重叠。** 利用 $|V_i(\beta)|\ll\min(d,|\beta|^{-1})$，将积分扩到整个实轴的代价为 $O(d/P)$。Fourier 反演给出
$$
\int_{\mathbb R}V_1(-\beta)V_2(2\beta)e(-n\beta)\,d\beta
=\left|I_2\cap\tfrac12(n+I_1)\right|.
$$
这可以直接对区间示性函数的卷积验证。由 (3)，主弧项至少为某个正的 $c_1d$。在 (2) 排除的整数之外，次弧项不改变这个正下界，至多把常数缩小一半。涉及至少一个非素数的素数幂的项总权为 $O(\sqrt d(\log d)^3)$，因为固定 $n$ 后每个素数幂至多决定另一个变量。去掉这些项后仍有正的线性带权下界。每组素数解的权至多 $O((\log d)^2)$，即得所述解数。

## Euler 三层素数带中的两类补全

沿用 [Euler 三层算术](zeta7-euler-pure-six-triple-band.md) 的记号，写 $b_q=d-3q$，且 $R/d\to1/3$、$L/d\to0.04$。将 $q/d\in[.252,.292]$ 切成 800 段，每段宽 $\epsilon=1/20000$，中心记为 $x_c$。下表给出各段内使用的缩放区间，半径是区间全长的一半。

| 位置 | $I_2/d$ 中心、半径 | $I_1/d$ 中心、半径 |
|---|---|---|
| $t$ | $(.5+x_c)/2,\ \epsilon$ | $.5,\ 4\epsilon$ |
| $v$ | $(3x_c+.0406)/2,\ \epsilon$ | $2x_c+.0406,\ 4\epsilon$ |

因为 $|q/d-x_c|\le\epsilon/2$，每个 $P_2\in I_2$ 算出的 $2P_2-q$ 都在 $I_1$ 内。两种重叠长度均为 $2\epsilon d$。所有区间的 $P_1/d,P_2/d$ 都大于 $1/3$ 并有固定余量，因此如果删去含有大于 $p$ 的素因子的根，且 $p/d\to1/3$，则这些 $P_1,2P_2$ 都是在删根集合中的整数。

- 第一种令 $t=2P_2-2q$。有 $t+q=P_1$、$t+2q=2P_2$，并且 $t/d=.5-q/d+\delta$，$|\delta|\le5\epsilon/2$。所以 $t-b_q$ 和 $q-t$ 都至少为 $.003875d$，确保是要求的三根类。
- 第二种令 $v=2P_2-3q$。有 $v+2q=P_1$、$v+3q=2P_2$，且 $v/d\in[.040425,.040775]$，$(v+q)/d\le.332775<1/3$。所以对充分大的 $d$，有 $v>L$、$v+q<R$，并由 $R<d-2q$ 得 $v<b_q$。

同样的选择适用于任意固定紧区间 $J/d\subset(1/4,1/3-\lambda)$，其中 $L/d\to\lambda$。可把表中常数 $.0406$ 换成任何固定 $\tau\in(\lambda,1/3-\sup(J/d))$，再取足够细的固定分段。

对表中的 800 段以有理数复核了 6400 组端点。所有区间条件都是仿射不等式，因此端点复核也覆盖整段。

因此在指定素数带上，两类位置同时存在，只有 $O_A(d/(\log d)^A)$ 个素数可能例外。例外素数的对数权至多 $O_A(d/(\log d)^{A-1})$。这一步解决的是局部修复所需的素数位置存在性，后续的实际分母比较仍依赖该核的局部计算。
