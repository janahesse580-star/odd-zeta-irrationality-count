# 用子式公因子提高奇数 ζ 值计数常数

记 $N_s=\#\{i=3,5,\ldots,s:\zeta(i)\notin\mathbb Q\}$。在 [多分子与公共零点](odd-zeta-count-two-thirds.md) 的构造中，利用根约束整数矩阵的子式公因子可得
$$
 \boxed{\displaystyle\liminf_{\substack{s\to\infty\\s\text{ 为奇数}}}
 \frac{N_s\log s}{s^{2/3}}\ \ge\ \frac{563193}{2000000}=0.2815965.} \tag{1}
$$
这里使用两段互不重叠的素数。用作分母的素数提供一项公因子，远大于全部分母的素数提供另一项。后者来自按平方坐标的模素数剩余类划分方程。两个公因子都出现在求分子的线性方程组中。 [原多分子非零性与整数化](odd-zeta-count-square-root.md) · [相关的 FLSSZ 计数](https://arxiv.org/abs/2611.16156)

## 参数与方程

取固定常数 $\tau>0$、$1/2<\alpha<1$、$\beta>0$、$E>0$。取有理 $\tau$，之后令 $n$ 沿满足 $\tau n\in\mathbb Z$ 的偶数趋于无穷。记
$$
 A=1+2\tau,\qquad B=\lfloor\beta s^{2/3}\rfloor,\qquad
 r_0=\left\lfloor\frac{\alpha B}{\log B}\right\rfloor,\qquad
 \eta=\frac{E s\log B}{B^2}.
$$
反设 $N_s\le r_0$。把所有无理指标补充到恰好 $r_0$ 个，加入的指标可以有理。对素数 $b\le B$ 使用本原分组，消元矩阵的元素仍为 $b^i-1$。任意 $r_0$ 列独立，证明是把所选指数的线性组合连同根 $x=1$ 代入正根数上界。因此令 $u=\pi(B)-r_0$，消元核的维数恰为 $u$。若有 $m$ 个分子恒为零，其余分子张成空间的维数 $k$ 仍满足 $k\le u-m$。理由是至少还有 $r_0+1$ 个启用的分母，其子矩阵满行秩。

对每个分母 $b$ 施加中央分数零点和全部 $0<t\le\tau n$ 的本原格点零点。关于中心反射后，该组有
$$
 F_b=(\tau+1/2)n(b-1)=\tfrac A2 n(b-1)
$$
个方程。令 $Z=\sum_{b\le B,\ b\ \mathrm{prime}}(b-1)$、$F=\sum_b F_b$，取
$$
  D=2\left\lceil\frac{(1+\eta)F}{u}\right\rceil,\qquad M=u(D/2+1).
$$
将偶分子写成原证明的偶 Taylor 基的线性组合，系数向量逐项属于消元核。用固定整数基表示该核后，未知数总数为 $M$，并且 $M-F\ge\eta F$。以 $\log B$ 的参数先固定 $s$ 后取 $n\to\infty$，再令 $s\to\infty$。在这个顺序下，素数定理给出
$$
 Z\sim\frac{B^2}{2\log B},\qquad u\sim\frac{(1-\alpha)B}{\log B},
 \qquad a:=\frac{1}{2(1-\alpha)},\qquad \frac Dn\sim A a B. \tag{2}
$$
因为 $a>1$，所以 $D\ge A nB$。沿用公共零点证明，余子式可除去次数 $(An-k)Z_a$ 的因子，其中 $Z_a$ 是启用分母的本原格点密度。用 $k\le u-m$ 和 $Z-Z_a\le mB$，可在
$$
 j<d,\qquad d\le uD-An Z+O_s(1)\le A\eta n Z+O_s(1)
$$
找到非零测试。于是
$$
 \frac{d}{sn}\le x+o(1),\qquad x=\frac{AE}{2}. \tag{3}
$$
常数与所选非零分子具体为何无关。

## 系数格的行列式

为每个根方程乘 $b^{D+\lfloor D/(b-1)\rfloor}$，使该行系数为整数。从这些方程中取一个由 $R$ 个线性独立行组成的矩阵 $\mathsf A$。令 $R_b\le F_b$ 为来自分母 $b$ 的行数，令 $g$ 为 $\mathsf A$ 的所有最大子式的最大公因数。整数解格的余体积是
$$
 \frac{\sqrt{\det(\mathsf A\mathsf A^{\mathsf T})}}{g}. \tag{4}
$$
为核对 (4)，Smith 标准形给出原行格在其饱和行格中的指数为 $g$。把饱和行格的一组基补成 $\mathbb Z^M$ 的基。补充的基向量正交投影至行空间的正交补后，生成投影格，其余体积是饱和行格余体积的倒数。投影格的对偶恰是整数解格，因此得到 (4)。

在解格空间应用 Minkowski 凸体定理，存在非零整数解，其最大系数 $L_n$ 满足
$$
 \log L_n\le
 \frac{\log\sqrt{\det(\mathsf A\mathsf A^{\mathsf T})}-\log g}{M-R}
 +O(\log M). \tag{5}
$$
若 $R=0$，可直接选单位向量。每个分母为 $b$ 的行，在所乘的整数因子之前，由于取值位置的大小为 $O_\tau(n)$，其原系数对数模至多是 $O_\tau(D+n)+O_s(1)$。另外 $\log b/(b-1)\le\log 2$。由 Hadamard 不等式，
$$
 \log\sqrt{\det(\mathsf A\mathsf A^{\mathsf T})}
 \le D R\log B+O_\tau((D+n)R)+O_s(R)+\tfrac12R\log M. \tag{6}
$$

## 两类独立的子式公因子

**分母素数。** 对分母为 $b$ 的一个格点写 $x=m/b$。在 $b$ 进取值中，各偶多项式的原始 $X^{2j}$ 系数分母的 $b$ 进赋值至多 $\lfloor D/(b-1)\rfloor$。乘上述清分母因子后，该行可写为
$$
 \sum_{j=0}^{D/2} b^{D-2j}m^{2j}\,w_{b,j},\qquad
 w_{b,j}\in\mathbb Z_b^M .
$$
同一 $b$ 的所有行使用相同的 $w_{b,j}$。展开一个最大子式时，任意两个同组行若取了同一个 $j$，该项为零。对非零项，$R_b$ 个互异 $j$ 的最小赋值总和至少是 $0+2+\cdots+2(R_b-1)$。所以
$$
 v_b(g)\ge R_b(R_b-1). \tag{7}
$$

**辅助素数。** 取 $n<p\le Bn$ 的素数 $p$，且 $n>B$。全部所用偶 Taylor 多项式关于 $Y=x^2$ 的系数在 $\mathbb Z_p$ 中，行清分母因子在此也是单位。把所取各行按 $Y\bmod p$ 分组。每组有 $R_y$ 行，取其平方剩余类的一个整数代表 $y$。在 $Y=y$ 处作 Taylor 展开，第 $j$ 层行向量乘有 $p^j$，去掉 $p^j$ 后位于一个至多 $u$ 维的共同线性空间。具体地，行向量是固定的第 $j$ 阶 Taylor 系数向量与某个分母对应的消元核坐标向量的张量积。这个坐标向量有 $u$ 个分量。一个非零子式项在同组同层至多能使用 $u$ 行。故
$$
 v_p(g)\ \ge\ \sum_y\sum_{\ell=0}^{R_y-1}\left\lfloor\frac{\ell}{u}\right\rfloor
 \ \ge\ \frac{R^2}{u(p+1)}-\frac R2 . \tag{8}
$$
后一步用 $\sum_{\ell=0}^{m-1}\lfloor\ell/u\rfloor\ge m^2/(2u)-m/2$，再用平方剩余类至多 $(p+1)/2$ 个。保持 $B$ 固定，由素数定理与分部求和，
$$
 \lim_{n\to\infty}\sum_{n<p\le Bn}\frac{\log p}{p+1}=\log B,\qquad
 \sum_{n<p\le Bn}\log p=O(Bn).
$$
因此 (8) 提供的 $\log g$ 下界为 $(R^2/u)(\log B+o_s(1))-O(RBn)$。这与 (7) 涉及的素数不重合，可直接相加。

## 高度与实指数

若 $R\le(1-\sqrt\eta)F$，仅用 (6) 即得
$\log L_n/n=O(B\log B/\sqrt\eta)+o_s(1)$，除以 $s$ 后趋零。

若 $R>(1-\sqrt\eta)F$，则 $\sum_b(F_b-R_b)\le\sqrt\eta F$。因 $\max_b F_b=O(nB)$，(7) 所给的公因子至少为
$$
 \sum_b F_b^2\log b-o(FnB\log B)
   =\left(\frac A3+o(1)\right)FnB\log B
$$
的对数量级，最后用了 $\sum_{b\le B,\ b\ \mathrm{prime}} b^2\log b\sim B^3/3$ 和 (2)。另一方面，(8) 提供的下界为
$$
 \frac{F^2}{u}\log B-o(FnB\log B)
   =\left(\frac{Aa}{2}+o(1)\right)FnB\log B .
$$
(6) 的主上界为 $(Aa+o(1))FnB\log B$。以 (5) 除以 $M-R\ge\eta F$，两种情形合起来给出
$$
 \frac{\log L_n}{sn}
 \le \frac{A(a/2-1/3)\beta^3}{E}+o(1). \tag{9}
$$
这里的 $o(1)$ 按先取 $n$、后取 $s$ 的顺序理解。

沿用原实估计，令 $I(t)=(1+t)\log(1+t)-t\log t$。由 (2) 有 $D/n=o(s)$，所以选中的非零测试经过整数化后的对数模除以 $sn$，其上界为
$$
 1+\frac{A(a/2-1/3)\beta^3}{E}-(1-x)I(\tau)+o(1).
$$
取
$$
 \tau=\frac74,\qquad \alpha=\frac{51}{100},\qquad
 \beta=\frac{3681}{10000},\qquad E=\frac{99}{1000}.
$$
此时 $x=891/4000$，且 $A(a/2-1/3)/E=13000/1617$。用 $I(7/4)>901287/500000$，得到实指数的严格负余量
$$
 (1-x)\frac{901287}{500000}-1-\frac{13000}{1617}\left(\frac{3681}{10000}\right)^3
 =\frac{13623223}{215600000000}>0.
$$
因此非零整数逐渐小于一，矛盾。取 $r_0$ 的渐近值即得 (1)。该结论提高无理值计数下界，未指定某个单独的奇数 ζ 值。

精确复算使用原偶 Taylor 基，检查了 560 个非零最大子式，并以有理数核对高度参数和指数余量。 [核验脚本](../checks/odd-zeta-count-height-gcd-check.py)
