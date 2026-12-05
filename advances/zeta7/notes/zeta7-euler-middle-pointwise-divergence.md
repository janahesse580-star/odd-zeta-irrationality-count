# 中段逐点分母的加权发散

沿用原分离保护 Euler 核。取 $d=2p_*-1$，删去具有大于 $3d/8$ 的素因子的根，保留 $p_*$，对每对同时被删的 $a,a+p_*$ 恢复较小的根。令 $K$ 为保留集，
$$
 B_d(s)=\prod_{a\in K}(1-s/a),\qquad
 h_q(d)=\max\{0,-\inf_{s\in\mathbb Z}v_q(B_d(s))\}.
$$
对于每个固定 $0<\alpha<1$，
$$
 \frac1d\sum_{d^\alpha<q\le d/18}h_q(d)\log q\longrightarrow+\infty
 \quad(d=2p_*-1,\ p_*\ {\rm prime}).
\tag{1}
$$
该式衡量的是核的整数点最大分母。当前有理头是通过加权移位、截取逆与 Abel 求和得到的，这些运算可以约分。故 (1) 给出逐点上界方法的障碍，实际有理头需要另算。

## 每个固定块数

固定整数 $n\ge18$，令
$$
 I_n=\{i:\ i\text{ 为素数},\ (n+1)/2<i\le n-1\},\quad r_n=|I_n|,\quad
 T=\left\lfloor\frac{d}{2(n+1)}\right\rfloor.
$$
考虑 $d/(n+1)<q<d/n$。对数质量为 $(1-o(1))$ 比例的该窗素数 $q$，存在 $1\le t\le T$，使每个 $t+iq$（$i\in I_n$）均为素数。

令 $\nu_\ell$ 为 $I_n\bmod\ell$ 的剩余类数。若 $\ell\le(n+1)/2$，所有 $i$ 都比 $\ell$ 大，故 $\nu_\ell\le\ell-1$。若 $\ell>(n+1)/2$，则 $r_n<\ell$，仍有 $\nu_\ell<\ell$。所以归一化的局部乘积
$$
 {\cal S}_n=\prod_{\ell}\frac{1-\nu_\ell/\ell}{(1-1/\ell)^{r_n}}
$$
严格为正。大于所有下标差的素数已有 $\nu_\ell=r_n$，故尾部因子为 $1+O_n(\ell^{-2})$。

写 $\Lambda_{\rm pr}(v)=\log v$ 对素数 $v$，其余为零。对每个整数 $q$ 置
$$
 W(q)=T^{-1}\sum_{t=1}^{T}\prod_{i\in I_n}\Lambda_{\rm pr}(t+iq).
$$
使用素数线性型定理依次计算 $W$ 的一阶及二阶矩，外层以 $\Lambda_{\rm pr}(q)$ 加权。线性型分别为 $q,t+iq$ 和 $q,t+iq,t'+iq$，各自成对不成比例，窗口为固定比例的长方体。给定 $\ell$ 上的单位 $q$，一个 $t$ 有 $\ell-\nu_\ell$ 个允许余数，两个 $t$ 的选择独立。因此两个系统的奇异级数恰为 ${\cal S}_n$ 及 ${\cal S}_n^2$。若用含素数幂的 $\Lambda$ 版本，一项为真素数幂的格点至多 $O_n(d^{k+1/2}\log d)$，其中 $k=1,2$ 是内层变量数。对固定 $n$，乘上所有对数权后误差仍为 $o(d^{k+1})$。于是由素数定理及两个矩，
$$
 \sum_{d/(n+1)<q<d/n\atop q\ {\rm prime}}
 \log q\,(W(q)-{\cal S}_n)^2=o_n(d).
$$
条件 $W(q)=0$ 只能出现在对数质量 $o_n(d)$ 的例外素数上。这里先固定 $n$ 再令 $d$ 趋于无穷，不需要对增长的线性型个数作一致估计。[素数线性型定理](https://annals.math.princeton.edu/2010/171-3/p08) · [Green–Tao–Ziegler 的全复杂度结果](https://annals.math.princeton.edu/2012/176-2/p11) · [勘误](https://people.maths.ox.ac.uk/greenbj/papers/GI%28s%29-erratum.pdf)

## 从素数型到实际逐点赋值

因为 $i>(n+1)/2$、$t\le T<q/2$ 且 $i\le n-1$，每个 $t+iq$ 都在 $(p_*,d]$，对固定 $n$ 及充分大的 $d$ 成立。它本身就是大素数，所以先被删除。恢复规则只恢复小于 $p_*$ 的位置，故上述 $r_n$ 枚根最终仍被删。模 $q$ 的零类中，$q,2q,\ldots,nq$ 全保留。其素因子只有 $q$ 及不超过 $n$ 的数，而二者都低于删除阈值。

取 $s=t+(n+2)q>d$。充分大时 $q>n+2$、$q^2>d$。在每个与 $t$ 同余的保留根 $t+jq$ 处，$s-(t+jq)=(n+2-j)q$ 恰带一层 $q$。其余所有根的分子都是单位。完整区间的这个余数类含 $n$ 或 $n+1$ 个位置，而保留根分母有恰 $n$ 层。故
$$
 v_q(B_d(s))\le1-r_n,\qquad h_q(d)\ge(r_n-1)_+.
\tag{2}
$$
这一步取的是核的一个实际整数值。

同一 $d$ 内累加任意多个固定块区间。对每个整数 $N>18$ 及足够大的 $d$，这些区间都落在 $(d^\alpha,d/18]$。由素数定理和例外集估值，
$$
 \liminf_{d\to\infty}\frac1d
 \sum_{d^\alpha<q\le d/18} h_q(d)\log q
 \ \ge \sum_{n=18}^{N-1}\frac{(r_n-1)_+}{n(n+1)}.
$$
素数定理给出 $r_n\sim n/(2\log n)$。右端随 $N$ 为 $(\tfrac12+o(1))\log\log N$，所以得到 (1)。这一步允许对任意给定常数先选固定 $N$，再增大 $d$，没有给出对 $d$ 的显式发散速度。

因此，即使能精确求出 $h_q$，把每个素数的点值最大亏损独立付入总预算仍不足以跨过中段。已有微分保护直接匹配删根，能避开这个最大值，代价出现在其不同构造的外段。原整数移位则需要利用紧部的局部行或 Abel 求和中的实际相消。 [微分保护的中段界与外段费用](zeta7-euler-differential-guard.md) · [原小素数点值渐近](zeta7-euler-pure-six-small-prime-asymptotic.md) · [有限点值核验脚本](../checks/zeta7-euler-middle-pointwise-divergence-check.py)

## 发散可以放在单位类已整的范围内

设 $U(d)\to\infty$，目标素数满足 $d^\alpha<q\le d/U(d)$。对首层分别对删去的奇素根和二倍素根应用区间 Brun–Titchmarsh，长度均与 $d$ 成比例。奇素数 $q$ 下二倍素根可除以二，变回同模数的素数类。不互素的余数类无贡献，因为原素根大于 $3d/8>q$。更高层只需逐类容量。记 $e_q=\lfloor\log_q d\rfloor$，一致有
$$
 h_q(d)\ll_\alpha\frac{d}{q\log(d/q)}+\frac{d}{q^2}+e_q=o(d/q).
$$
最后一步使用 $e_q\le1/\alpha$ 和 $d/q\ge U(d)$。原整系数种子的 $r/d$ 有正极限，故 $\lfloor r/q\rfloor>7h_q+6e_q$。由带权 Abel 差分估值，单位余数对 $A_d$ 的贡献已经是 $q$ 整的。这个结论适用于联合构造的所有种子。 [Abel 单位类界](zeta7-euler-pure-six-unit-abel.md) · [区间 Brun–Titchmarsh 定理](https://personal.science.psu.edu/rcv4/personal/Publications/large_sieve.pdf#page=3)

可以选到阶梯状 $U(d)\to\infty$，使同一范围仍有 (1) 的发散。对每个固定整数 $m$，从任意大于 $18+m$ 的 $a_m$ 开始，取有限 $b_m>a_m$ 使上面的有限块和超过 $2m$。对充分大的 $d$，块 $a_m\le n<b_m$ 的总量至少是 $md$，且 $q>d^\alpha$。选递增阈值 $D_m$ 保证这两项，令 $U(d)=a_m$ 在 $[D_m,D_{m+1})$ 上。于是逐点最大估计在这一区域仍超线性，同时实际分母只需核算 $q\mid s$ 的紧部 Abel 项。这使两种核算的差别落实到同一个素数范围。
