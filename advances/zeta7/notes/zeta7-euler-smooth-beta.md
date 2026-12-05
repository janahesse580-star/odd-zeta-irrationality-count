# ζ(7) 的整数归一化 Beta–Euler 形式

用整数 Beta 累积分布代替不完全积分，可以把 Euler 形式的目标系数固定为 $1$，消除由归一化常数引入的大素数。这里构造了一个非平凡的整数四次映射，使一段比例素数上的第七层统一消失。最简单的单项式映射则有可证明的实际分母障碍。

## 整数归一化与模素数压缩

令 $a,n$ 为正整数，$S=a+n$，记
$$
I_v=I_v(a,n+1)=\sum_{j=a}^{S}\binom S j v^j(1-v)^{S-j}.
$$
若 $\sigma\in\mathbb Z[u]$ 满足 $\sigma(0)=0,\ \sigma(1)=1$，取 $P(u)=I_{\sigma(u)}/u$。它是整系数多项式，且 $P(1)=1$。写 $P(u)=\sum_j b_ju^j$，定义
$$
 E_j(s)=\prod_{i=1}^j(1-s/i),\qquad Q(s)=\sum_j b_j E_j(s),\qquad
 J=[1/Q]_{\le6},\qquad A=-\mathcal E\bigl((QJ-1)/s^7\bigr).
$$
这里 $\mathcal E$ 是交错 Euler 泛函。由 Euler 变换，$\eta(7)-A$ 是 $R(x)=(1-u)P(u)$、$u=x/(1+x)$ 的对数矩组合，系数来自 $J$。归一化量恰为 $Q(0)=P(1)=1$。 [Euler 变换及积分公式](zeta7-euler-jet-two-boosters.md)

对奇素数 $p$ 假设 $p^2>\deg P$，令 $B_r=\sum_{rp\le j<(r+1)p}b_j$，并定义
$$
 Q_p(z)=\sum_r B_r E_r(z),\qquad J_p=[1/Q_p]_{\le6}.
$$
则 $p^7 A$ 在 $p$ 处为整，而且
$$
 p^7A\equiv -\mathcal E\bigl((Q_pJ_p-1)/z^7\bigr)\pmod p.
$$
事实上，$Q(pz)\equiv Q_p(z)\pmod p$，因为 $E_j(pz)$ 中指标为 $p$ 倍数的因子给出 $E_{\lfloor j/p\rfloor}(z)$，其余因子约化为 $1$。因此 $J(pz)$ 在 $p$ 处为整且约化为 $J_p$。若 $s$ 是正整数且 $p\nmid s$，$Q(s)$ 是整数，$p^7(Q(s)J(s)-1)/s^7$ 被 $p$ 整除。若 $s=pz$，它约化为上述压缩多项式。用 $\mathcal E(F)=\tfrac12\lim_{r\to\infty}\sum_{s=1}^{p^r}(-1)^{s-1}F(s)$，保留 $p$ 的倍数时交错符号不变，即得同余。

在 $\max(a,n)<p\le S$ 时，$I_v\equiv v^p\pmod p$。确实，$v^{a+j}$ 的系数是 $(-1)^j a\binom S n\binom n j/(a+j)$。其中 $\binom S n$ 恰含一层 $p$，只有 $a+j=p$ 的一项可以贡献。它的系数在模 $p$ 下为 $1$，因为 $I_1=1$。于是 $P(u)\equiv \sigma(u^p)/u\pmod p$，压缩后的 $Q_p$ 就是固定多项式 $\sigma(u)/u$ 的 Euler 变换。

## 一个精确消去第七层的四次映射

取
$$
 \sigma(u)=u(2-7u+12u^2-6u^3).
$$
它把 $[0,1]$ 递增地映到 $[0,1]$，因为 $\sigma'(u)=2(1-u)(12u^2-6u+1)$，并且 $\sigma(1/2)=3/8$。多项式 $\sigma(u)/u$ 的 Euler 变换恰为 $1+s^3$，逆截取是 $1-s^3+s^6$，两者乘积为 $1+s^9$。由于 $\mathcal E(s^2)=0$，压缩有理头严格为零。因此在 $\max(a,n)<p\le S$ 的比例素数带，原有理头 $A$ 的分母深度至多为六。

设 $a/S\to\theta\in(3/8,1)$，并令 $u_0=\sigma^{-1}(\theta)>1/2$。Beta 累积分布在固定内部点趋于 $\mathbf1_{u>u_0}$，故在 $s=0$ 的一个固定小圆盘上，
$$
 Q(s)\longrightarrow \frac{\sin\pi s}{\pi s}\left(\frac{1-u_0}{u_0}\right)^s .
$$
可先在 $\Re s>0$ 代入 Beta 变换，再对差值延拓。两端的差分别由 $2^S\sigma(u)^a$ 和 $2^S(1-\sigma(u))^{n+1}$ 控制，在足够小的端点邻域可支配地积分。极限的倒数是 $\pi s/\sin\pi s$ 乘以正系数指数级数，前七个 Taylor 系数均为正。由此 $J$ 的各系数最终为正，且
$$
 0<\eta(7)-A,\qquad
 \log(\eta(7)-A)=-S\,D(\theta\|3/8)+o(S),
$$
其中 $D(x\|y)=x\log(x/y)+(1-x)\log((1-x)/(1-y))$。上界来自 $[0,1/2]$ 的最大 Beta 尾。下界来自任意充分靠近 $1/2$ 的固定内部子区间及 $J_0=1$。固定区间上 Beta 尾的指数由第一项和 Stirling 公式给出。这里尚未界定 $p>S$ 的实际分母，也未得到所需的全部小素数节省。

## 单项式映射的实际分母

先取 $\sigma(u)=u$，并设 $a/S\to\theta\in(1/2,1)$。实衰减率为 $D(\theta\|1/2)=\log 2-H(\theta)$，其中 $H(\theta)=-\theta\log\theta-(1-\theta)\log(1-\theta)$。对 $S/2<p<a$，$P$ 的每个有支撑次数都在 $[p,2p)$，所以 $Q_p(z)=1-z$。压缩公式给 $p^7 A\equiv1/2\pmod p$，从而恰有七层。另一方面，对 $a<p\le S$，$P\equiv u^{p-1}\pmod p$，且其次数小于 $2p$。因此 $Q$ 在 $p$ 处有整系数，该区间全部消失。实际分母仍满足
$$
 \log\operatorname{den}(A)\ge 7(\theta-1/2)S+o(S).
$$
由凸性，$\log 2-H(\theta)\le(2\theta-1)\log2$。分母下界已超过实衰减率。

再固定 $d\ge2$，取 $\sigma(u)=u^d$，允许小偏移 $P_\ell(u)=u^{\ell-1}I_{u^d}$，其中 $W\le\ell<2W$，$W\to\infty$、$W=o(S)$。若 $a/S\to\theta\in(2^{-d},1)$，实衰减率为 $D(\theta\|2^{-d})\le d\log2$。此处 $Q(s)$ 在固定小圆盘上指数接近 $E_{\ell-1}(s)$。在 $u$ 小于一个固定内部上界时，差由 $u^\ell$ 抑制。在靠近 $1$ 时，由 Beta 尾 $1-I_{u^d}$ 抑制。因而 $J$ 的前七项最终为正且只有对数增长，偏移不改变实衰减率。

对于远离端点的 $dS/2<p<dS$，$p>S$，压缩多项式只有一次项。设 $F(k)=\sum_{j=k}^n w_j$ 是位于 $p$ 以上的系数和，其中 $w_j=(-1)^j a\binom S n\binom n j/(a+j)$，截断位置随 $\ell$ 移动。若全部支撑都在 $p$ 以上，那么 $F(0)=1$。否则 $p^7 A\equiv F(k)^7/2\pmod p$。固定 $p$ 时，若 $F(k)$ 和 $F(k+r)$ 同为零，利用
$$
 \frac{w_{j+1}}{w_j}=-\frac{(n-j)(a+j)}{(j+1)(a+j+1)}
$$
把 $\sum_{j=k}^{k+r-1}w_j/w_k=0$ 清分母，得到次数 $O(r)$ 的多项式。清分母前的各项在 $k\to\infty$ 时趋于 $1$，所以所得多项式的最高次系数是 $r$，对所需的 $r<p$ 为单位。分开计数小于 $W^{1/3}$ 的间隔与大间隔，每个 $p$ 最多有 $O(W^{2/3})$ 个例外偏移。双计数及素数定理给出相对密度为一的偏移集合，在该集合上
$$
 \log\operatorname{den}(A)\ge (7d/2-o(1))S.
$$
因此小偏移下的单项式映射仍缺少足够的归一化节省。这个结论留有稀疏的例外偏移，也不涵盖四次零头映射。

[精确校验器](../checks/zeta7-euler-smooth-beta-check.py) 用标准库验证了 236 个压缩有理头、12 个四次映射的消层素数、9 个完整高带消除，以及 61 个具有精确七层的素数。有限校验用于核算，比例区间依赖上述符号推导。
