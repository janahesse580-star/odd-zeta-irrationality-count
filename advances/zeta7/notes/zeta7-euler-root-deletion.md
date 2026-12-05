# 删去 Euler 多项式的整数根后得到的正形式

可以同时限制有理项的素数支撑、把二进制分母深度压到支撑上界的同一量级，并保持一个可精确计算的实衰减指数。尚缺小奇素数实际分母的充分估计。

## 正核与删根

沿用[双因子构造](zeta7-euler-jet-two-boosters.md)中的 $E_d(s)=\prod_{j=1}^d(1-s/j)$ 和交错 Euler 泛函 $\mathcal E$。设 $I\subseteq\{1,\ldots,d\}$ 是保留指标，定义
$$
B(s)=\prod_{j\in I}(1-s/j),\qquad J=[1/B]_{\le6},\qquad
U=(BJ-1)/s^7,\quad A=-\mathcal E(U).
$$
写 $x=e^y$、$u=x/(1+x)$，令 $S_B(y)=xR_B(x)$，其中 $R_B$ 是 $B$ 的交错生成函数。对完整的 $E_d$，有 $S_{E_d}(y)=u^{d+1}$。删去因子 $1-s/j$ 相当于对 $S$ 解 $(1-(1/j)\partial_y)\widetilde S=S$。由于有理生成函数对应的 $\widetilde S$ 在 $y\to+\infty$ 有界，解为
$$
\widetilde S(y)=\int_0^\infty je^{-jv} S(y+v)\,dv.
$$
所以令 $X_j$ 为独立的速率 $j$ 指数变量、$T=\sum_{j\notin I}X_j$，即可写成
$$
S_B(y)=\mathbb E(1+e^{-y-T})^{-d-1}>0.
$$
$J$ 的系数非负，且 $J_0=1$。由分部积分，$L=\eta(7)-A$ 等于 $S_B$ 在 $y\le0$ 上几个非负对数矩的组合，故严格为正，目标系数恒为 1。

## 同时删除大素数和偶数尾

令 $d/r\to C>1$（$C$ 固定），保留所有 $j\le r$，以及 $r<j\le d$ 中全部素因子不超过 $r$ 的奇数。于是有理项分母没有 $p>r$。二进制方面，$B$ 的系数分母深度至多 $v_2(r!)$，$[s^i]J$ 的深度至多 $i\lfloor\log_2 r\rfloor$。在单项式基上，$\mathcal E(s^k)=(1-2^{k+1})\zeta(-k)$，由 Bernoulli 数的分母，二进制深度至多 $1+\lfloor\log_2(k+1)\rfloor$。因此
$$
 -v_2(A)\le r+O(\log r).
$$
在这个结论中，$C$ 可以是任意固定常数。 [Bernoulli 数分母公式](https://dlmf.nist.gov/24.10)

记 $H(t)=-t\log t-(1-t)\log(1-t)$。在此保留规则下，真实衰减率为
$$
 \log L=-\phi(C)r+o(r),\qquad
 \phi(C)=\tfrac12[(C+1)\log(C+1)-C\log C].
$$
证明中先只删 $r<j\le d$ 的偶数。对任意 $0<\lambda<r$，用 $-\log(1+e^{-y})$ 的切线给出整体界
$$
 (1+e^{-y-T})^{-d-1}\le
 \exp[-(d+1)H(\lambda/(d+1))+\lambda(y+T)].
$$
指数变量的矩母函数给出 $\mathbb E e^{\lambda T}=\prod_{j\notin I}j/(j-\lambda)$。取 $\lambda=dr/(d+r)$，删偶数部分的对数主项为 $\tfrac12\int_r^d\log(t/(t-\lambda))dt$。把它从切线指数中减去得到 $\phi(C)r+o(r)$。所删的额外奇数都形如 $kp$，其中 $p>r$ 为素数、$k\le C+o(1)$。对固定 $C$ 它们只有 $O_C(r/\log r)$ 个，每个在矩母函数中贡献有界，故上界的指数不变。$[s^i]J$ 至多有对数幂大小，也不改指数。

下界只用删偶数所得的正核，因为额外的正时间偏移会增大 $S_B$。对删偶数的 $T$ 以 $e^{\lambda T}$ 倾斜测度，它的均值趋于 $\frac12\log((d-\lambda)/(r-\lambda))=\log((d-\lambda)/\lambda)$，方差为 $O_C(r^{-1})$。于是 $T$ 在切点的任意固定邻域内有趋于一的倾斜概率。取靠近零且位于负半轴的一个固定 $y$ 区间，用 $J_0=1$ 的正贡献得到同一个下指数，再把两个邻域缩小即得结论。特别地，每单位 $r$ 的实衰减 $\phi(C)$ 可随 $C$ 增大而任意提高。

## 奇素数的精确障碍条件

对奇素数 $p\le r$，令 $e_p=\max_{j\in I} v_p(j)$，以及
$$
 n_{p^a}(t)=\#\{j\in I:j\equiv t\pmod{p^a}\},\qquad
 \gamma_p=\sum_{a=1}^{e_p} n_{p^a}(0)
 -\min_{t\bmod p^{e_p}}\sum_{a=1}^{e_p} n_{p^a}(t).
$$
对任意整数 $s$，有 $v_p(B(s))\ge-\gamma_p$，源自各因子 $(j-s)/j$ 的赋值。若 $v_p(s)\ge e_p$，把 $s=p^{e_p}z$ 代入 $BJ-1$，得到整系数且由 $z^7$ 整除的多项式。若 $v_p(s)<e_p$，令 $v=v_p(s)$，则 $v_p(J(s))\ge-6(e_p-v)$。除以 $s^7$ 后，两种情形分别给出 $-7e_p$ 和 $-7e_p+1-\gamma_p$ 的下界。交错 Euler 泛函保奇素数的整值性，故
$$
 (-v_p(A))_+\le 7e_p+(\gamma_p-1)_+ .
$$
素数幂的充分公分母满足 $\sum_{p\le r}e_p\log p\le r+o(r)$。因此只要对某个固定 $C$ 及一个无界的 $r$ 子列，能证明
$$
 \sum_{3\le p\le r}(\gamma_p-1)_+\log p
 \le \bigl(\phi(C)-7-\log 2-\varepsilon\bigr)r
$$
其中 $\varepsilon>0$，这个正形式就足以推出 $\zeta(7)$ 无理。还可以直接控制交错平均后的实际赋值，替代这个逐剩余类的充分条件。删去大素因子的比例很小，但一些剩余类可以集中失去多个根，不能据此推断 $\gamma_p$ 小。

当 $p^2>d$、$e_p=1$、$\gamma_p\ge2$ 时，超过七层的最高候选余式还可以精确写成一个有限和。令 $B_p(z)=\prod_{p\mid j,\ j\in I}(1-z/(j/p))$，取 $\kappa=[z^6](1/B_p(z))\bmod p$。对满足 $n_p(a)=n_p(0)-\gamma_p$ 的非零剩余类 $a$，把每个 $(j-a-pz)/j$ 的 $p$ 因子提取，记
$$
 H_a(z)=\left(\prod_{p\mid j}\frac{-a}{j/p}\right)
 \left(\prod_{j\equiv a\, (p)}\frac{(j-a)/p-z}{j}\right)
 \left(\prod_{j\not\equiv0,a\, (p)}\frac{j-a}{j}\right)\in\mathbb F_p[z],
$$
三处乘积均只取 $j\in I$。则
$$
 p^{6+\gamma_p}A\equiv -\kappa
 \sum_{n_p(a)=n_p(0)-\gamma_p}\frac{(-1)^{a-1}}a\,\mathcal E(H_a(z-1))\pmod p.
$$
确实，在 $s=a+pz$ 上有 $p^{\gamma_p}B(s)\equiv H_a(z)$、$p^6J(s)\equiv\kappa a^6$。其余非零剩余类的贡献在此层为零。零类至多贡献七层，也在此层为零。最后按 $s=a+pz$ 分组进行交错平均，令 $z$ 从零开始，故公式里的 Euler 泛函要平移一次。这个余式刻画了计数上界能否在交错平均后再约一层。

[精确复核程序](../checks/zeta7-euler-root-deletion-check.py)检验六个参数组的正系数展式、28 个奇素数局部界和 10 个额外层的精确余式。有限样本中，27 个实际分母深度超过了 $7e_p$。这些计算用于检验计数缺口确实会进入分母，尚未给出该缺口的全局渐近界。
