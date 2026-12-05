# 稀疏 Euler 有理头的小素数零类修复

在[分离保护素数的六次 Euler 构造](zeta7-euler-pure-six-separated-prime.md)中，固定删除阈值 $\sigma=3/8$，沿保护素数 $p_*\to\infty$ 取 $d=2p_*-1$。保持原删根和恢复规则。可以选取同一个整数移位多项式 $C(y)$，使有理头 $A$ 满足
$$
p_*^7 A\equiv-1\pmod {p_*},\qquad
\sum_{q\le d^{1/100}}(-v_q(A))_+\log q=o(d).
\tag{1}
$$
与原分离保护构造相比，实衰减指数的损失小于 $.011$。同一小素数段此前的充分分母费用是 $(.0525+o(1))d$。这里证明的是新构造的实际有理头分母上界。其余素数段仍须另行处理。

## 在整系数移位里提取 $q$ 的倍数次幂

记 $B(s)$ 为保留根多项式，$h_q=\max_{s\in\mathbb Z}(-v_q(B(s)))_+$，$e_q=\lfloor\log_q d\rfloor$。对目标范围内的奇素数 $q$，所有删根都是 $q$ 单位。因完整 $E_d(s)=\prod_{j=1}^d(1-s/j)$ 整值，且除去的因子在 $s\in q\mathbb Z$ 上均为单位，故 $B(qz)$ 整值。

设 $r$ 为要求的移位消零阶数。如果 $h=h_q>0$，令
$$
u=\left\lceil\frac{r+(q-1)(h-1)}q\right\rceil .
$$
在 $\mathbb Z/q^h\mathbb Z$ 上，$(1-y^q)^u$ 被 $(1-y)^r$ 整除。事实上，令 $z=1-y$ 得 $1-y^q=\pm z^q+qzV(z)$，其中 $V\in\mathbb Z[z]$。展开时，含至少 $h$ 个低次因子的项模 $q^h$ 消失。恰用 $j<h$ 个低次因子时，剩余次数至少为 $qu-(q-1)j\ge r$。为固定共同低位，令 $V_q(Y)$ 为 $(1-Y)^{-u}$ 截到次数 $\lfloor(L_0-1)/q\rfloor$，构造
$$
C_q(y)=(1-y^q)^u V_q(y^q),\qquad P_q=C_q/(1-y)^r\quad(\bmod q^h).
\tag{2}
$$
于是 $C_q\in\mathbb Z[y^q]$、$C_q=1+O(y^{L_0})$，并且局部商 $P_q$ 的次数至多 $L_0+(q-1)(h-1)+q-1$。商的前 $L_0$ 个系数就是 $\binom{r+j-1}{j}$ 模 $q^h$。若 $h_q=0$，无需同余。由[原删根计数上界](zeta7-euler-pure-six-unit-abel.md)，在 $q\le d^{1/100}$ 范围一致有 $qh_q=o(d)$。而[小素数渐近式](zeta7-euler-pure-six-small-prime-asymptotic.md)给出
$$
\log\mathcal M=\log\prod_{\substack{3\le q\le d^{1/100}\\q\text{ prime}}}q^{h_q}=(.0075+o(1))d.
$$

## 同时保留保护素数

取 $R=\lfloor3d/8\rfloor-1$，$L_0=\lfloor d/800\rfloor$。令 $B_0=o(d)$ 足以覆盖 (2) 超过 $L_0$ 的次数，以及全部保护约束的个数，设 $r=R-L_0-B_0$。取 $C(y)=(1-y)^rP(y)$，其中 $\deg P\le L_0+B_0$，并令前 $L_0$ 个 $P$ 系数恰等于 $\binom{r+j-1}{j}$。这样前 $L_0-1$ 个正次 $C$ 系数精确为零。

保护素数要求在 $k+p_*$ 属于删根且 $1\le k\le R$ 时有 $[y^k]C\equiv0\pmod{p_*}$。对于 $k\ge L_0$，未知系数在位置 $L_0,\dots,L_0+B_0$。用 $t=k-L_0$，第 $j$ 列的条目是 $(-1)^{t-j}\binom r{t-j}$。除以单位 $(-1)^t\binom{r+B_0}t$，所得列是非零常数乘以多项式 $t^{\underline j}(r+B_0-t)^{\underline{B_0-j}}$。这些多项式在 $t=0,\ldots,B_0$ 上为三角求值矩阵，对角元均是单位，因为 $r+B_0<p_*$。所以它们张成次数至多 $B_0$ 的空间。任意至多 $B_0+1$ 个互异的保护节点都可插值。保护约束的个数为 $o(d)$，已计入 $B_0$。在这些高位系数上结合保护同余与 (2) 作 CRT，其代表可取绝对值不超过 $p_*\mathcal M$。原保护素数证明确立 (1) 的第一式。

## 实际零类分母

写 $Q(s)=C(\omega S)B(s)$ 及 $J=[1/Q]_{\le6}$。由 (2)，模 $q^{h_q}$ 有 $C\in\mathbb Z[y^q]$。所以在 $s\in q\mathbb Z$ 上，$q$ 整除的移位指标只取到 $B$ 的整值，而其余移位系数均被 $q^{h_q}$ 整除。故 $Q(qz)$ 是局部整值多项式。

在 Newton 基中，次数不超过 $d$ 的整值多项式的第 $i$ 个单项式系数的深度至多为 $i e_q$。按 $Q(qz)$ 计算，$[s^i]J$ 的深度因此至多为 $i(e_q+1)$。若 $1\le v_q(s)\le e_q+1$，这给出 $U(s)=(Q(s)J(s)-1)/s^7$ 的深度至多 $7(e_q+1)$。若 $q^{e_q+1}\mid s$，直接换元 $s=q^{e_q+1}z$。缩放后 $Q$ 与 $J$ 各系数均整，乘积减一可整系数地除以 $z^7$。故 $q^{7(e_q+1)}U(qz)$ 局部整值，这也覆盖 $s=0$。

在这类上取相位 $\omega^q$ 的 Abel 和，整值 Newton 基的分母只涉及 $1-\omega^q$，它是局部单位。因此零类贡献的深度至多 $7(e_q+1)$。单位类用[原 Abel 分层引理](zeta7-euler-pure-six-unit-abel.md)为整。总对数费用为 $O(d^{1/100}\log d)=o(d)$。二进制仍用[定素数界](zeta7-euler-pure-six-small-prime-asymptotic.md)，也是 $o(d)$。这证明 (1)。

## 低位保持较小的实代价

置 $\lambda=1/800$、$\rho=3/8-\lambda$、$\mu=.0075$，记 $H$ 为二元熵。以下两个函数分别界定第 $j\approx ud$ 位低系数的高度，以及它对 $Q$ 前六阶系数的抑制指数。
$$
g(u)=(\rho+u)H\left(\frac{u}{\rho+u}\right),\qquad
\tau(u)=(1-\rho)H\left(\frac{u}{1-\rho}\right).
$$
对 $k>0$，由于 $k\le R$ 是保留根，$B(k+s)$ 的前六阶系数的实模至多为 $e^{o(d)}/\binom d k$。这来自完整 $E_d(k+s)$ 的首阶因子及剩余有限阶乘积，又因删根间距至少为一，删除因子的逆只增加 $e^{o(d)}$。将 $P$ 的第 $j$ 位卷积入 $(1-y)^r$ 后，最大比值 $\binom r{k-j}/\binom d k$ 的指数为 $-\tau(j/d)+o(1)$。用 Stirling 公式最大化 $\rho H((v-u)/\rho)-H(v)$，极值在 $v=u/(1-\rho)$ 取得。该估计在允许的 $j,k$ 上一致。

前 $L_0$ 位的高度指数至多 $g(j/d)$。由 $(g-\tau)'(u)=\log((\rho+u)/(1-\rho-u))$，在 $0\le u\le\lambda$ 有 $g(u)\le\tau(u)$。其余位的高度指数至多 $\mu$，而 $\tau(\lambda)>\mu$，因为 $(1-\rho)/\lambda>500>e^6$。所以 $J$ 的全部系数都是 $e^{o(d)}$。并且 $\max(g(\lambda),\mu)<.00875$，用 $\log300<6$ 即可。

记 $D(x)=1-x+x^2$、$\mathcal R=x/\sqrt D$、$\mathcal S=(1-x)/\sqrt D$。沿用[单删根的正 Newton 展开和熵上界](zeta7-euler-pure-six-sparse.md)，此时 $P$ 的次数比 $d$ 渐近为 $\lambda$。将 $D(x)^{-\lambda d/2}$ 估为 $(4/3)^{\lambda d/2}$ 后，关于 Newton 次数比例 $v$ 的同一极值论证给出指数包络 $\mathcal R(x)^{1-\sigma}\mathcal S(x)^\rho$。具体地，$v$ 的最优值是 $\min(1,\sigma/(1-\mathcal R))$。内点包络随 $x$ 递增，因 $\mathcal R$、$\mathcal S/(1-\mathcal R)=\sqrt D+x$ 以及 $1/(1-\mathcal R)$ 均递增，所以不超过与 $v=1$ 衔接端点的值。

新包络的最大点在 $x<.7$，因为在 $x\ge.7$ 时对数导数至多为 $(1-\sigma)/.7-\rho/.3<0$。在 $x\le.7$ 时 $\log(1/\mathcal S)\le\log(10/3)<1.4$。因此相对于原 $\rho=\sigma$ 的分离构造，实衰减指数的损失至多为
$$
\max(g(\lambda),\mu)+\frac\lambda2\log(4/3)+1.4\lambda<.011.
$$
这里与原构造使用同一 Mellin 权下的有限阶分部积分，保留近 $x=0$ 所需的一个 $x$ 因子。修复对应的小素数充分费用下降 $.0525d+o(d)$，故两项合计改善超过 $.0415d$。

## 更宽的小素数区间

同一证明可取一般固定 $0<\theta\le1/2$，将 $q\le d^\theta$ 设为目标，取 $\mu=(3/4)\theta$，并按 $\tau(\lambda)>\mu$ 选择冻结前缀的比例。保护同余和实际小素数分母结论仍成立。实衰减的可用指数为
$$
-\log\max_{x\in[0,1]}\mathcal R(x)^{5/8}\mathcal S(x)^{3/8-\lambda}
-\max(g(\lambda),\mu)-\tfrac\lambda2\log(4/3).
$$

| 目标素数 | $\lambda$ | 实余项上界 |
| --- | --- | --- |
| $q\le d^{1/4}$ | $11/200$ | $e^{-.28d}$ |
| $q\le d^{2/5}$ | $53/500$ | $e^{-.118d}$ |

两组参数均有 $g(\lambda)<\mu<\tau(\lambda)$。第一组的实包络小于 $2^{-.690}$，第二组小于 $2^{-.627}$。把 $[0,1]$ 分成 1024 个等长区间，分别用 $\mathcal R$ 的右端值及 $\mathcal S$ 的左端值进行有理幂比较，就可核对这两个严格界。这些宽区间的结果适用于本独立构造。是否能与所有正比例素数修复共用同一组参数，仍需另查其高度和支集。

[精确核验脚本](../checks/zeta7-euler-small-prime-zero-repair-check.py)检查了 4 个受保护的完整有理头、11 个零类 Abel 和、1442 个局部整值计算，以及表中两项实衰减证书。有限样本检查零类上界。单位类及渐近预算由上述符号推导给出。
