# 固定周期换权的多段 Euler 删根约分

构造一个含经典 $\zeta(7)$ 的带符号 Euler 线性形式，使整个 $d/6<p\le d$ 及额外的 $q=6$ 窄带同时消去第七层。合计对数素数质量为 $(5009/6000+o(1))d$。构造保留独立的非零判别素数区间，实余项亦有指数绝对衰减。其余分母尚未达到无理性判据所需的上界。

## 多项式与四种权重

取 $d\in25000\mathbb N$，令 $r=d/12500$、$h=12r$。记
$$
D=\{j\equiv0\pmod{12}:d/100<j\le7d/50\},\quad
\Delta_D(s)=\prod_{j\in D}(1-s/j),\quad B(s)=E_d(s)/\Delta_D(s).
$$
定义
$$
Q(s)=\sum_{i=0}^{r}(-1)^i\binom ri B(s+12i),\qquad
J=[1/Q]_{\le6},\qquad U=(QJ-1)/s^7.
$$
$Q(0)=1$，因为 $1,\ldots,h$ 的根都保留。若用 $\omega^s$ 加权生成函数，$Q$ 的物理核正好是 $B(s+h)$ 的生成核乘 $(1-x^{12})^r$。初始项由上述保留根消失，且 $r$ 为偶数。

对 $\ell=2,3,4,6$，取相应阶数单位根的实迹 Euler 泛函 $\mathcal T_\ell$。阶数 2 的权重特取 $2(-1)^s$，其余取 $\omega_\ell^s+\bar\omega_\ell^s$。四种 Dirichlet 权重在指数七处给出 $\theta_\ell\zeta(7)$，其中
$$
(\theta_2,\theta_3,\theta_4,\theta_6)=
\left(-\frac{63}{32},-\frac{728}{729},-\frac{63}{4096},
\frac{728\cdot63}{729\cdot64}\right).
$$
例如六次单位根的实权重为 $(-1)^s(3\mathbf1_{3\mid s}-1)$。取
$$
\lambda=(-64,108,-48,4),\qquad
\Theta=\sum_\ell\lambda_\ell\theta_\ell=\frac{473165}{20736}>0,
\quad A=-\sum_\ell\lambda_\ell\mathcal T_\ell(U).
$$
对生成核应用 $J(1+x\,d/dx)$ 再作对数积分，得到 $L=\Theta\zeta(7)-A$。

## 局部紧缩和低阶迹消去

设 $p>7$，$d=qp+b<p^2$，$h\le b<p$，且 $D\subset[1,p-1]$。在 $s=pz$ 处，$B(pz)\equiv E_q(z)\pmod p$。对 $1\le k\le h$ 的移位，$B(k+pz)$ 的完整块中分子零点和分母的 $p$ 因子各有 $q$ 个，末块还多出一个分子 $p$ 因子。被删根均不与 $k$ 同余。因此
$$
Q(pz)\equiv E_q(z)\pmod p,\qquad
J(pz)\equiv[1/E_q(z)]_{\le6}\pmod p .
$$
记 $\kappa_q=[s^6]1/E_q(s)$，$g_q=\kappa_q/q$。

在非零余类中，$pB(s+k)$ 仅当 $s\equiv a-k\pmod p$ 且 $a\in D$ 时可能非零。由于所有删根都大于 $h$，取 $a-k$ 作为正代表元无需跨回一个模 $p$ 块。沿用[删根插值公式](zeta7-euler-deletion-interpolation.md)，有
$$
pB(a+pz)\equiv \frac aq\,w_a E_b(a)E_{q-1}(z)\pmod p,\qquad
w_a=\prod_{\substack{j\in D\\j\ne a}}(1-a/j)^{-1}.
$$
$p^7U$ 在各余类均取 $p$ 整值。在单位余类，用 $p^6J(s)\equiv\kappa_q s^6\pmod p$ 再除以 $s^7$，于是移位 $k$ 的求和带有 $a/(a-k)$。若 $|D|>b$，Lagrange 插值给出
$$
\sum_{a\in D}\frac{a}{a-k}w_a E_b(a)
=\frac{E_b(k)}{\Delta_D(k)}
=\begin{cases}1,&k=0,\\0,&1\le k\le h.\end{cases}
$$
因此非零移位不改变聚合的首层贡献。

每个 $a-k$ 是 12 的倍数，所以四种迹在这些余类上的起始相位都是一。按长度 $p$ 的块计算单位根 Abel 泛函时，余类 $a-k+pz$ 用 $(\omega_\ell^p)^z$，而 $\omega_\ell^p$ 仍是原根或其共轭。相应的 Newton 基分母 $1-\omega_\ell^p$ 是 $p$ 单位，因此可以把上述整值同余直接代入迹。对零类只保留紧缩头 $A_\ell(E_q)$。综合得
$$
p^7[-\mathcal T_\ell(U)]\equiv
A_\ell(E_q)-g_q\bigl(2+\mathcal T_\ell(E_{q-1})\bigr)
=\sum_{j<q}g_j\mathcal T_\ell(E_{j-1})-2g_q\pmod p .
$$
其中 $2$ 来自单位余类的 $z=0$ 项；第二个等号使用单根插入递推。

令 $\nu_\ell=(1/4,1/3,1/2,1)$。$v_\ell=\omega_\ell/(1-\omega_\ell)$ 的迹和范数分别为 $-1,\nu_\ell$，阶数 2 用重根两次计数。于是
$$
\mathcal T_\ell(E_{j-1})=(-1)^{j-1}t_j(\nu_\ell),\quad
t_0=2,\quad t_1=-1,\quad t_j=-t_{j-1}-\nu t_{j-2}.
$$
$t_j$ 的次数至多 $\lfloor j/2\rfloor$。四个权重满足 $\sum_\ell\lambda_\ell\nu_\ell^i=0$ 对 $i=0,1,2$，且对 $i=3$ 的和为一。所以当 $|D|>b$ 时，混合头的第七层对 $q\le6$ 消失。$q=7$ 时只有 $j=6$ 的三次项保留，余式为 $2g_6\ne0$。

若 $b>\max D$，所有 $E_b(a)$ 本来就是零，则单位余类贡献为零，只剩 $\sum_\ell\lambda_\ell A_\ell(E_q)$。此时 $q\le5$ 也消去第七层，$q=6$ 则留下同一个 $2g_6$。

## 实际约分的区间及非零性

对每个 $q=1,\ldots,6$，取 $\frac{d}{1000}<b<\frac d{100}$ 的素数 $p$。此时 $|D|=(13/1200+o(1))d>b$，且 $h=0.00096d<b$、$\max D<p$。六段宽度合计 $(441/20000)d$。另对 $q=1,\ldots,5$ 取
$$
\frac d{q+1}<p<\frac{43d}{50q}.
$$
这些宽带有 $b>7d/50$，总宽度为 $(1541/3000)d$。两类区间两两不重叠，素数定理给出合计 $(32143/60000+o(1))d$ 的对数素数质量。每个这样的素数从充分的七层局部因子减到至多六层。仅保留双倍交错权重时，两类区间的第七层均严格非零，因而混合消去确实发生在有理头上。

对 $q=7$ 取同类窄带 $\frac{d}{1000}<b<\frac d{100}$。该区间的素数趋于无穷，第七层余式为固定非零有理数 $2g_6=270127056529/139968000000$，避开有限素数即为单位。因此若 $\zeta(7)$ 为有理数，对充分大的 $d$ 其固定分母与区间中的某个素数互素，$L$ 必非零。判别不要求带符号实核为正。

## 补充　首五个块数的全区间约分

当 $1\le q\le5$ 时，可以同时去掉 $h\le b$ 和对删根数、$b$ 相对大小的限制。事实上，对 $p>\max D>h$ 以及每个移位 $k=12i$，$B(pz+k)$ 中完整的 $p$ 块各有一个分子 $p$ 因子，并与分母的 $p$ 因子配平。这样的因子约化为 $z$ 的一次式。若末块多出一个分子 $p$ 因子，整个移位项约化为零。故 $Q(pz)$ 在 $p$ 处为整系数，约化后的次数至多 $q$，常数项为一。这条论证对改动后的移位系数也成立，只需权重为整数且 $c_0=1$。

设 $P_p(z)$ 为该紧缩多项式的约化。其紧缩头用到
$$
\frac{P_p[1/P_p]_{\le6}-1}{z^7},
$$
次数至多 $q-1$。任何次数至多四的多项式都能用 $E_0,\ldots,E_4$ 表示，而对每个 $E_j$，四路迹的值是 $\nu_\ell$ 的次数至多 $\lfloor(j+1)/2\rfloor\le2$ 的多项式。故混合后的紧缩头对 $q\le5$ 自动为零，即使 $P_p$ 与 $E_q$ 不同。

在单位余类中，首层仍只来自 $pB(a+pz)$ 中的 $E_{q-1}(z)$。活跃类位于 $s=a-k\pmod p$，此代表元为正且小于 $p$，相位均为一。四路混合后的整条 $z\ge0$ 迹为零，因为只比上述多项式泛函多出一个常数评价项，而 $\sum_\ell\lambda_\ell=0$。因此紧缩类和单位类分别消去，不需要用插值求和将它们相抵。

对充分大的 $d$，所有 $d/6<p\le d$ 都满足 $p^2>d$ 和 $p>\max D$。它们和原来 $q=6$ 的窄带合计给出
$$
\sum_{\text{已消第七层}}\log p
\ \ge\ \left(\frac56+\frac9{6000}+o(1)\right)d
=\left(\frac{5009}{6000}+o(1)\right)d .
$$
[补充核验脚本](../checks/zeta7-euler-multiphase-wide-check.py)核对了包括 $b<h$ 在内的局部约化和直接有理头。同样的第七层结论适用于[消去第六层的移位系数](zeta7-euler-multiphase-sixth.md)。

## 实余项

删去 $E_H$ 的第 $j$ 根后，其正 Newton 展开的 $E_u$ 系数为 $\binom u{j-1}/\binom H j$。按降序删根，逐步的条件期望满足
$$
\mathbb E\binom u r^{-1}=\frac{j}{j-r}\binom H r^{-1}.
$$
该式直接由二项式列和计算。因此终态的逆二项式均值至多为
$$
\binom d r^{-1}\prod_{j\in D}\frac j{j-r}\le e^{r/4}\binom d r^{-1}
$$
对充分大的 $d$ 成立。这里 $\sum_{j\in D}j^{-1}\to(\log14)/12$，并用 $-\log(1-r/j)\le (r/j)/(1-r/j)$。

对任一选定的单位根，移位 $E_u(s+h)$ 的核模为 $x^{u-h}|1-\omega x|^{-u-1}$。有 $\operatorname{Re}\omega\le1/2$，故 $|1-\omega x|\ge\max(\sqrt x,\sqrt3/2)$。结合 $(1-x^{12})^r\le12^r(1-x)^r$，核的模不超过 $2\cdot72^r x^{(u-h)/2}(1-x)^r$。所有可能的 $u$ 至少为 $2h+4$，所以 $x^{(u-h)/2}\le x\,x^{u/4}$。保留因子 $x$ 后，即使按 Mellin 测度 $dx/x$ 写积分，剩下的对数权重仍可直接积分。再用
$$
\max_{0\le x\le1}x^{(u-h)/2}(1-x)^r
\le (4e)^r\binom u r^{-1}.
$$

逆截取不会增加指数系数。对移位根 $k=12i\le h$，
$|E_h'(k)|=1/[k\binom h k]$，其余根因子在 $k$ 处的绝对值至多一。围绕 $k$ 展开时，六阶以内的系数只额外出现距离倒数的调和和。由于 $\binom{12r}{12i}\ge\binom ri$，移位系数被上述斜率吸收，故 $Q$ 和逆截取前七项只增长为 $\log d$ 的固定幂。保留 $k=0$ 的项也有同样估计。

最后分部积分，把各阶 $\mathcal D=1+x\,d/dx$ 移到对数权重上。权重除以相应阶乘后的积分为一。因此，利用 $\binom dr\ge(d/r)^r=12500^r$，得到
$$
|L|\le \operatorname{polylog}(d)\,
\frac{864^r e^{r/4}}{\binom d r}\le e^{-2r}
$$
对充分大的 $d$ 成立。最后的不等式可用 $864e^{9/4}<12500$ 核对。

记 $D_d$ 为 $A$ 约分后的分母。两个保留非零第七层的区间还给出
$$
\log D_d\ge\left(7\left[\frac9{7000}+\frac1{2100}\right]+o(1)\right)d
=\left(\frac{37}{3000}+o(1)\right)d .
$$
两项分别来自 $q=7$ 的窄带和 $q=6$、$d/7<p<43d/300$ 的宽带。这个下界超过本节误差上界 $e^{-d/6250}$ 的指数率。后续的[复路径估计](zeta7-euler-multiphase-contour.md)对同一有理头证明了 $|L|\le e^{-0.025d}$，跨过上述下界。实际总分母仍需单独估计。

## 复核

在工作区根目录运行 **python outputs/zeta7-euler-multiphase-deletion-check.py**。脚本以精确有理数核对 28 个未移位的单相位有理头，再用原乘积的局部精确值核对 26 组移位同余，包括六段窄带、五段宽带及两种保护余式。脚本只依赖 Python 标准库。
