# 用负根扩大混合 Euler 形式的第六层约分带

在四相位混合 Euler 形式中加入 $T=3d/2000$ 个负根，可在五个素数带同时保证 $v_p(A)\ge-5$。各带的对数素数质量合计为 $(87/40000+o(1))d$，是先前移位构造对应区间宽度的 $75/4$ 倍。多项式整值部分对每个素数仍需至多 $7\lfloor\log_p d\rfloor$ 层。实余项满足 $|L|\le e^{-0.014d}$。这些估计尚未达到 $\zeta(7)$ 无理性判据所需的总分母上界。

## 构造与统一分母界

沿用[四相位删根构造](zeta7-euler-multiphase-deletion.md)的 $E_d(s)=\prod_{j=1}^d(1-s/j)$、 $D=\{j\equiv0\pmod{12}:d/100<j\le7d/50\}$、$\Delta_D(s)=\prod_{a\in D}(1-s/a)$ 和 $B=E_d/\Delta_D$。取 $d$ 为 $2000$ 的正倍数，令
$$
T=3d/2000,\quad G_T(s)=E_T(-s)=\binom{s+T}{T},\quad Q(s)=B(s)G_T(s),\quad
J=[1/Q]_{\le6},\quad U=(QJ-1)/s^7.
$$
令 $\mathcal M=\sum_{\ell=2,3,4,6}\lambda_\ell\mathcal T_\ell$、$\lambda=(-64,108,-48,4)$、$A=-\mathcal M(U)$，以及 $L=(473165/20736)\zeta(7)-A$。二阶相位取二倍交错权重。四相位混合迹消去所有次数不超过四的多项式。

对任意素数 $p$，设 $e=\lfloor\log_p d\rfloor$。若整数 $s$ 的 $p$ 阶为 $u<e$，则 $v_p(B(s))\ge-(e-u)$。确实，$B(s)$ 的 $p$ 阶是各层中余类 $s$ 与零类的保留根计数之差的总和。对 $j>e$ 的层，模 $p^j$ 的零类没有保留根，故不造成亏损。对 $j\le e$，完整区间 $1,\dots,d$ 的余类 $s$ 计数至少与零类一样多。删根计数在 $j\le u$ 时两类相等。当 $p^j\mid12$ 时，所有删根均在零类，余类 $s$ 的计数不会更大。当 $j>v_p(12)$ 时，余类 $s$ 若能出现，将步长与模数同时除以 $p^{v_p(12)}$ 后，删根是步长与模数互素的等差数列，两类计数最多相差一。因此删根最多造成 $e-u$ 层亏损。若 $s$ 是保留根，这个界直接成立。因 $G_T(s)$ 对整数 $s$ 为整数，$Q$ 具有同样的亏损上界。另有 $v_p([s^j]J)\ge-je$，故 $v_p(Q(s)J(s)-1)\ge-7(e-u)$。若 $u\ge e$，则 $Q(p^e z)$ 与 $J(p^e z)$ 均为 $p$ 整系数，积减一可在该环中除以 $z^7$。综上，$p^{7e}U$ 为 $p$ 整值。

记 $g=\deg U$。Newton 基上的二、三、四、六阶迹分别使用分母至多 $2^g$、$3^{\lfloor(g+1)/2\rfloor}$、$2^{\lfloor(g+1)/2\rfloor}$ 和一。三、四阶的界来自 $t_j=-t_{j-1}-\nu t_{j-2}$，其中范数 $\nu=1/3,1/2$，所以 $t_j$ 的分母至多相应素数的 $\lfloor j/2\rfloor$ 次幂。由此统一的充分整数化因子可取
$$
\operatorname{lcm}(1,\ldots,d)^7\,2^g3^{\lfloor(g+1)/2\rfloor}.
$$

## 第六层同余

设 $d=qp+b<p^2$、$1\le q\le5$、$p>\max D$、$p>T$ 且 $\max D<b<p$。定义 $m=p-b-1$、$R_b=E_b/\Delta_D$、$\kappa_q=[z^6]E_q(z)^{-1}$。若 $v_\ell=\omega_\ell/(1-\omega_\ell)$，定义
$$
W_q(t)=(-1)^q\sum_\ell\lambda_\ell\operatorname{Tr}(\omega_\ell^{-t}v_\ell^{q+1}),
\qquad C_q=W_q(0)=\mathcal M(E_q).
$$
则
$$
p^6 A\equiv
-\kappa_q\sum_{t=1}^{m}
 \frac{(-1)^t\binom mt E_T(t)}{(p-t)\Delta_D(p-t)}
 \bigl(W_q(tp)-C_q\bigr)\pmod p. \tag{1}
$$

在零余类，模 $p^2$ 有 $Q(pz)\equiv E_q(z)(1+p\sigma z)$，其中 $\sigma=-H_b+\sum_{a\in D}1/a+H_T$，$H_n=\sum_{j=1}^n1/j$。完整 $p$ 块的单位倒数和为零，负根贡献 $H_T$。反演并截取得
$$
p^7 U(pz)\equiv U_q(z)+p\,\sigma\kappa_q E_q(z)\pmod{p^2},
$$
其中 $U_q=(E_q[1/E_q]_{\le6}-1)/z^7$ 的次数至多 $q-1$。因此该类对第六层的贡献为 $-\kappa_q C_q\sigma$。

在单位余类，由于 $b>\max D$，$B$ 取 $p$ 整值，且 $p^6U(s)\equiv\kappa_q B(s)G_T(s)/s$。如[原第六层公式](zeta7-euler-multiphase-sixth.md)的分块计算，$a\in D$ 的类中 $B(a+pz)\equiv R_b(a)E_q(z)$，故这一部分贡献 $-\kappa_q C_q\sum_{a\in D}R_b(a)G_T(a)/a$。对 $b<a<p$，有 $B(a+pz)\equiv R_b(a)E_q(z+1)$。令 $a=p-t$，其起始相位和 $z$ 迹合并成 $W_q(tp)$，因为 $p^2\equiv1\pmod{12}$。这部分贡献 $-\kappa_q\sum_{t=1}^m R_b(p-t)E_T(t)W_q(tp)/(p-t)$。

对 $q=5$，还需消去前缀与零余类中的 $C_q$ 项。取有理函数
$$
\frac{m! G_T(u)}{u(u+1)\cdots(u+m)\Delta_D(u)}.
$$
因为 $T\le|D|$，它无多项式部分。在零点的留数为一，常数项模 $p$ 为 $\sigma$。在 $a\in D$ 的留数模 $p$ 为 $R_b(a)G_T(a)$。在 $-t$ 的留数模 $p$ 为 $R_b(p-t)E_T(t)$，其中 $R_b(p-t)\equiv(-1)^t\binom mt/\Delta_D(p-t)$。比较零点常数项得到 (1)。

若 $m\le T$，各项中的 $E_T(t)$ 全部为零。因此
$$
\frac d{q+1}<p<\frac{d+T}{q+1},\qquad q=1,2,3,4,5
$$
内的素数均满足 $v_p(A)\ge-5$。这些带全被 $b>\max D$ 覆盖，且互不重叠。对数素数质量为 $(\tfrac{29}{20}T+o(d))=(87/40000+o(1))d$。

## 第七层与实余项

在 $d/6<p\le d$，不要求 $b>\max D$。零余类的约化仍为 $E_q(z)$，而单位余类的第七层只可能来自 $a\in D$ 且 $a>b$。该类依旧是次数至多 $q-1$ 的多项式，起始相位为一，负根只带来依赖于余类 $a$ 的常数 $G_T(a)$。所以原来的混合迹仍消去第七层。对 $q=6,7$ 的窄带，可在 $d/1000<b<9d/1000$ 用原 Lagrange 求和。此时 $E_b(s)G_T(s)$ 的次数 $b+T<|D|$，其零点值为一。因此 $q=6$ 仍清除第七层，$q=7$ 仍有非零保护余式 $2g_6$。当 $q=6$ 且 $b>\max D$ 时，同一非零保护余式也不变。

与同一未移位 $B$ 的充分分母预算比较，新增的两个小素数因子对数至多 $(\log2+\tfrac12\log3)T+O(1)<5T/4+O(1)$。上面五个带约去的层给 $(29/20)T+o(d)$，而 $q=6$ 窄带缩短所损失的对数质量为 $(1/6000+o(1))d$。充分预算的净下降至少为 $(1/7500+o(1))d$。这个比较使用的是公开的充分预算。

实估计使用生成函数恒等式
$$
S_{\omega,Q}(x)=[z^T](1-z)^{-1}S_{\omega,B}\!\left(\frac{x}{1-z}\right).
$$
在[原复路径](zeta7-euler-multiphase-contour.md)上，$|y-\omega x|\ge(4/5)|y|$。把 $x$ 换成 $x/(1-z)$ 后，积分中的幂核变为 $(-\omega x/(y(1-z)-\omega x))^{d+1}$。当 $|z|=r$ 时，其绝对值至多增加 $(1-5r/4)^{-d-1}$。变形区域原本没有极点，且这条路径上的相对界允许对 $|z|<4/5$ 的积分作解析延拓，故可在小圆上取 Cauchy 系数。原复路径证书还能吸收 $x^{-1}$，因此保留一个 $x$ 因子以积分 Mellin 对数矩。

取 $r=3/2500$。Cauchy 系数带来的每单位 $d$ 损失至多
$$
\frac{3}{2000}\log(2500/3)-\log(1-3/2000).
$$
扣除它后，原证书的衰减率 $51\log2/1200-1/300$ 仍严格大于 $14/1000$。可用 $\log2>69/100$、$\log(2500/3)<34/5$ 及 $-\log(1-a)\le a/(1-a)$ 验证。$J$ 的六阶以内系数至多增长为 $\log d$ 的固定幂，Mellin 分部积分只移动至多六阶导数，在 $x=1$ 的边界项由六次对数权重消去。故充分大的 $d$ 满足 $|L|\le e^{-0.014d}$。两类已知的实际非零第七层给出的分母下界率为 $17/1500$，小于这一衰减率。

## 复核

在工作区根目录运行 **python outputs/zeta7-euler-negative-roots-check.py**。脚本以精确有理数核对 60 个覆盖情形的有理头。30 个负根校正例全部消去第六层，30 个未校正例中有 22 个第六层非零。脚本同时复核三个第七层特例、三个单六次相位的全局整数化样例，以及实衰减率和分母预算的有理不等式。
