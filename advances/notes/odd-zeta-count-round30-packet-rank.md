# 第 30 轮：整体 Hermite 判据与余数包大小的波动界

采用上一轮的整数全分格、向下封闭筛选、平方根行和素数次序。先固定 $s,B$ 及正半轴端点比例 $T$，令偶数 $n\to\infty$，再令 $s,B\to\infty$。取根端点为 $T_n$，其中 $T_n/n\to T$，消元核为 $W$，$u=\dim W\asymp B$，大小为 $B$ 的尺度截断的约分分母集为 $S_B$。各约分方向均非零时记 $Z=\sum_{d\in S_B}\varphi(d)$。若有恒零方向，只对剩余的约分轨道求和。本节的波动上界对任意轨道子集成立，涉及主项和 scalar CRT 障碍的结论要求该子集 $Z\asymp B^2$。在 capped 全分格中可直接使用 $Z/B^2\to Z_*$。

## 1. 实际次数下的整体取等判据

设 $n<p\le Bn$ 为奇素数。按 $y=x^2\bmod p$ 分包。非零包的代表为 $a\in\{1,\ldots,(p-1)/2\}$，压缩坐标为 $x_r=a+pz_r$，$z_r=j_r/d_r$；零包取 $x_r=pz_r>0$。令 $h_r=z_r$（非零包）或 $h_r=z_r^2$（零包），并令 $\ell_r\in W^*$ 表示该行约分方向。对固定包，定义
$$
K_j=\{c\in\mathbb Q^{R_a}:\sum_r c_r h_r^k\ell_r=0\ (0\le k<j)\},\qquad
\mathcal L_{a,j}=\{\sum_r c_rh_r^j\ell_r:c\in K_j\}.
$$
则 $\dim\mathcal L_{a,j}=\dim K_j-\dim K_{j+1}$，且 $\mathcal L_{a,j+1}\subseteq\mathcal L_{a,j}$，因为 $(c_rh_r)_r\in K_j$ 对每个 $c\in K_{j+1}$ 成立。每包 $K_0/K_1,K_1/K_2,\ldots$ 任选有理基的提升，把行变到一个按层排列的有理基。固定 $s,B$，这些压缩包均取自固定有限集，所以在所有充分大的 $p$ 上，可把这些基和所用秩见证一起模 $p$ 化，均保留所需秩。

对非零包，第 $j$ 层提取行在 $\mathbb Z_p$ 中可除 $p^j$。因为对 polynomial $P$，各行的值是 $\ell_r(P((a+pz_r)^2))$，将 $P((a+w)^2)$ 按 $w$ 展开后，$K_j$ 的定义使所有低层精确消失。除 $p^j$ 后模 $p$ 给出 $\mathcal L_{a,j}$ 作用在 $[w^j]P((a+w)^2)$ 上。最高 jet 是单位 $(2a)^jP^{[j]}(a^2)$，其余全是更低阶 Hasse jet 的线性组合。借助子空间嵌套，可从低层到高层逐次消除这些项。零包直接除 $p^{2j}$，模 $p$ 给 $\mathcal L_{0,j}$ 作用到 $P^{[j]}(0)$。因此，对实际次数上界 $J$，全部归一化行的模 $p$ 秩恰是向量 Hermite 映射的秩
$$
 \mathcal H_{p,J}:W[ y]_{\le J}\otimes\mathbb F_p\longrightarrow
 \bigoplus_{a,j}(\mathcal L_{a,j})^*,\qquad
 P\longmapsto \bigl(P^{[j]}(a^2)|_{\mathcal L_{a,j}}\bigr)_{a,j}.
$$
右侧维数为总行数 $F_0$。整体最大子式内容的赋值恰等于各包内容之和，当且仅当 $\mathcal H_{p,J}$ 满射。若秩亏 $h$，实际内容至少再高 $h$ 层。证明是按包实施上述可逆行变换，逐行提取确切包层值，余矩阵的最大子式内容为零当且仅当它模 $p$ 有满行秩。若模 $p$ 的秩为 $F_0-h$，其任意满阶方阵至少 $h$ 个 Smith 指数大于零。若实际行矩阵在 $\mathbb Q_p$ 上亏秩，可按全部最大子式为零解释此命题。

## 2. 现有粗包内容的精确首项

暂时只用每包行数 $R_a$ 和方向总数 $u$。旧下界为
$$
 M(R_a,u)=\sum_{j=0}^{R_a-1}\lfloor j/u\rfloor=R_a^2/(2u)+O(R_a).
$$
这节证明用每个包的实际大小代替平均大小，并不改变 $n^2B^3\log B$ 的首项。

令 $\mu_B$ 是圆周 $\mathbb R/\mathbb Z$ 上全体 $d\in S_B$ 的约分分数的点测度，总质量为 $Z$。其第 $k\ne0$ 个 Fourier 系数是 Ramanujan 和之和，满足
$$
|\widehat\mu_B(k)|\le\sum_{\delta\mid k,\delta\le B}\delta\sum_{\substack{d\in S_B\\\delta\mid d}}1\le B\tau(|k|).
$$
用任意长度 $w$ 的实轴区间与周期测度相交，所得计数 $R_w(r)$ 的圆周均值为 $wZ$。区间的非零 Fourier 系数绝对值至多 $\min(w,1/|k|)$。由于 $\tau(k)^2\le d_4(k)$，且对 $X\ge1$，
$$
\sum_{k\le X}d_4(k)\le X(1+\log X)^3,
$$
其中最后一个式子通过对前三个因子作调和求和得到，Parseval 与分段求和给
$$
\int_0^1|R_w(r)-wZ|^2\,dr\ll B^2\min(1,w)\log^3(2+1/w).
$$
对 $w<1$ 在 $1/w$ 分割求和，低段用 $w^2\sum_{k\le1/w}\tau(k)^2$，高段以二倍区间分割。对 $w\ge1$ 直接用收敛的 $\sum\tau(k)^2/k^2$。反射使半圆周上的积分正好是全圆周的一半。

对 $p/n=\lambda$，非零平方包恰有 $w=2T/\lambda$ 和中心 $r=a/p$，若暂取极限端点 $T$。固定 $B,s$ 时，包成员只在有限条直线附近切换，所以把 $T$ 换回 $T_n/n$ 及离散中心均匀化只造成 $o_s(n^2)$ 的总误差。使用带权素数定理，方差所贡献的包粗内容额外项除以 $n^2$ 至多
$$
\ll_T\frac{B^2}{u}\int_1^B \lambda\min(1,2T/\lambda)\log^3(2+\lambda/(2T))\,d\lambda
\ll_T B^2\log^3(2B).
$$
每包 $O(R_a)$ 误差除以 $n^2$ 后是 $O_T(BZ)=O_T(B^3)$。零包只有每素数有界的行数，在固定 $B,s$ 的 $n^2$ 极限中不贡献。因此
$$
\frac1{n^2}\sum_{n<p\le Bn}\log p\sum_a M(R_a,u)
 =\frac{T^2 Z^2}{u}\log B+O_T\bigl(B^3+B^2\log^3(2B)\bigr)+o_s(1).
$$
这里 $F_0/n\to TZ$，首项与旧值一致。由实际压缩秩产生的额外内容仍可能影响首项；纯粹的包大小波动不能做到。

## 3. 旧 scalar CRT 次数条件何时确实超过预算

令 $e_a=1+\max\{j:\dim\mathcal L_{a,j}>0\}$ 对非空包定义，空包取零。必有 $e_a\ge\lceil R_a/u\rceil$。上一轮的充分条件为 $\sum_a e_a\le J+1$。设 $Z\asymp B^2$，采用现有参数 $J=\lfloor(1+\eta)F/u\rfloor$、$\eta=Es/B^2$，以及 $B\asymp(s^2/\log s)^{1/3}$。capped 全分格中，任何单行约分方向支撑若不超过 $u$ 个原尺度必非零，因为消元核的任意 $u$ 个坐标投影满秩。因此只有 $d<B/u+1=O(1)$ 可能贡献被省略的轨道，$F-F_0=O_T(n)+O_s(1)$。于是 $J-F_0/u=O_T(\eta nB+n)+O_s(1)$，且 $\eta B=B^{1/2+o(1)}$。

固定 $1/2<\alpha<\beta\le1$，考虑 $\lambda=p/n\in[B^\alpha,B^\beta]$。称该 $\lambda$ 为好，若 $\mu=2TZ/(u\lambda)$ 距离整数至少 $\varepsilon\in(0,1/4)$。上一节方差界给 $R_w(r)/u$ 偏离 $\mu$ 超过 $\varepsilon/2$ 的中心比例为 $O_T(\varepsilon^{-2}B^{-\alpha}\log^3B)$。对其余中心，$\lceil R_w(r)/u\rceil-R_w(r)/u\ge\varepsilon/2$。先取固定 $s,B$ 下 $n\to\infty$，再对大 $B$ 在好 $\lambda$ 上得
$$
 \sum_a e_a-F_0/u\gg\varepsilon p\gg J+1-F_0/u.
$$
区间成员的有限分段保证第一次极限的离散误差一致。于是旧充分条件在该好段确实失败，与压缩矩阵取多大秩无关。其对数测度占比是 $1-2\varepsilon+o(1)$。证明是改用 $\mu$ 时 $d\lambda/\lambda=-d\mu/\mu$，而 $\mu\bmod1\in[\varepsilon,1-\varepsilon]$ 在每个整数单元占长度 $1-2\varepsilon$；加权 $1/\mu$ 后，对完整单元的近似误差和为 $O(1)$，其余端点也为 $O(1)$。总区间对数长度为 $(\beta-\alpha)\log B$。因此当 $\varepsilon$ 任意小，可从标量 CRT 条件排除几乎全段。带权素数定理允许将这些固定 $B$ 的有限区间结论用于素数加权和。

这只说明不能用逐包 scalar CRT 的充分条件覆盖这段对数区间。第 1 节给出的实际 Hermite 满射仍可成立。为改变现有增长阶，仍需要控制压缩秩亏、归一化后的整体 Hermite 秩亏，或另一种根格高度方法。

## 4. 精确有限核验

`work/odd-zeta-count-round30-hermite-check.py` 先以有理行消元生成各包的嵌套方向层，再比较 Hermite 矩阵模 $p$ 的秩与未归一化根评价矩阵的模 $p^{10}$ Smith 估值。六组通过。特别是 $n=10,p=13$、尺度 $2,\ldots,6$、消元指数 $3,7$ 时，55 行在 $J=19$ 已取到各包内容之和。逐包 scalar CRT 的充分阈值为 $J\ge20$。这个有限例子证实第 1 节确实可以在旧阈值以下判定取等。

## 5. 仅调欧拉函数上限不能使高度首项消失

以下结论对任意所选约分分母集成立，要求其有至少 $\kappa B$ 个元素，其中 $\kappa>0$ 固定，并要求实际采用严格上限 $\varphi(d)\le M=Z/u$，或统一的 $M+o(B)$ 上限。此要求目前由 capped 选取直接验证，不能从允许 $O(B)$ 余量的失活不等式单独推出。

有一个一致的欧拉函数反集中界。对长度 $\delta$ 的任意区间 $I\subset[0,1]$（允许随 $B$ 变化），
$$
\limsup_{B\to\infty}\,\sup_{|I|=\delta} B^{-1}\#\{d\le B:\varphi(d)/B\in I\}\le e\delta.
$$
确实，固定 $P$，记 $c_P(d)=\prod_{p\le P,p\mid d}(1-1/p)$。整个样本中，乘积的相对尾缺损均值至多 $\sum_{p>P}p^{-2}\ll P^{-1}$，故除去 $O(B/(P\varepsilon))$ 个数，$\varphi(d)/B$ 与 $dc_P(d)/B$ 的差不超过 $\varepsilon$。固定有限整除型使 $c_P$ 常数。满足扩大区间的每型计数为至多 $\rho B(\delta+2\varepsilon)/c_P+O_P(1)$，其中 $\rho$ 是该型密度。各型求和，
$$
\sum_{\rm 型}\frac\rho{c_P}=
\prod_{p\le P}\left(1+\frac1{p(p-1)}\right)\le e,
$$
因为全部整数的 $\sum_{k\ge2}1/[k(k-1)]$ 为一。先让 $B\to\infty$，后取 $P\to\infty$、$\varepsilon\to0$，得到一致结论。

取 $\delta=\kappa/(8e)$。删去 $\varphi(d)/B\in[0,\delta]$ 及 $[M/B-\delta,M/B]$ 中的至多 $(\kappa/4+o(1))B$ 个数。若允许上限 $M+o(B)$，把顶区间相应扩大，结论不变。因此至少 $\kappa B/2$ 个所选分母同时满足 $\varphi(d)\ge\delta B$ 和 $M-\varphi(d)\ge\delta B$。在近似上限版本中，所有负项合计只有 $o(B^3)$。由此
$$
\frac{Z^2}{u}-\sum_{d}\varphi(d)^2
 =\sum_d\varphi(d)(M-\varphi(d))
 \ge \left(\frac{\kappa^3}{128e^2}-o(1)\right)B^3.
$$
所以维持线性尺度数及这种上限时，不能仅让上限参数依赖 $B$ 就使现有根高度估计的 $B^3\log B$ 首项化为低阶。去掉严格上限后，形式上可调到 $u\simeq Z^2/\sum_d\varphi(d)^2$ 令此项消失。那时尚缺统一活跃秩或对非满活跃秩的新的非零性证明。一般不能借由 generic 线性组合自动修补，因为截断根模可能没有出现全部基方向。

更一般地，即使不直接假设欧拉函数上限，只要对每个真子空间 $U\subsetneq W^*$ 有统一的纯代数失活估计
$$
 \sum_{d:\ell_d\in U}\varphi(d)\le M\dim U+O(B),
$$
仍有上述正首项。取 $\varphi(d)>M$ 中超额最大的至多 $u-1$ 个方向。其张成空间是真子空间，而且维数至多所取个数，所以这些超额之和至多 $O(B)$。若存在更多超额方向，每个剩余超额不超过前 $u-1$ 个的均值 $O(B/u)=O(1)$，故全部正超额仍为 $O(B)$。于是负项总量为 $O(B^2)$。欧拉函数反集中只需删去低区间 $[0,\delta]$、顶区间 $[M/B-\delta,M/B+\delta]$，及超过顶区间的 $O(1/\delta)$ 个分母。仍有至少 $\kappa B/2$ 个中间权重，故得到同一 $\kappa^3/(128e^2)$ 量级的下界。此处假设对所有真子空间成立；若新的失活估计只要求对实际截断根格中可实现的分子方向成立，这个推理未必适用。

## 6. 形式消去首项后，实际根格秩超过固定跨度探针数

本节不要求上一节的上限或失活不等式。仍取至少 $\kappa B$ 个约分分母、$u\asymp B$ 及通常次数 $J=\lfloor(1+\eta)F/u\rfloor$。设试图直接调参令
$$
 V=Z^2/u-\sum_d\varphi(d)^2=o(B^3).
$$
则重分母的总超额必满足 $Q=\sum_d(\varphi(d)-M)_+\gg_\kappa B^2$。否则取 $\delta=\kappa/(16e)$，欧拉函数反集中给低区间 $[0,\delta]$ 与顶区间 $[M/B-\delta,M/B+\delta]$ 中合共最多 $(3\kappa/16+o(1))B$ 个分母。高于顶区间的个数至多 $Q/(\delta B)$。例如 $Q<\kappa\delta^2B^2/8$ 即剩下至少 $\kappa B/2$ 个中间分母，给出正项 $\ge(\kappa\delta^2/2)B^3$，而负项至多 $BQ<\kappa\delta^2B^3/8$。这和 $V=o(B^3)$ 矛盾。

选择至多 $\lfloor u/2\rfloor$ 个超额最大的分母，记集合 $S$ 与其大小 $h$。由于一共有至多 $B$ 个分母，所选超额和仍为 $\Omega(B^2)$。令 $W'\subset W$ 为这些 $\ell_d$ 的共同核，$\dim W'\ge u-h$。在 $W'[y]_{\le J}$ 中，这些分母的全体根约束恒成立。余下的标量根方程至多 $F-T_n\sum_{d\in S}\varphi(d)+O_s(1)$，因为每个约分分母的正半轴根数为 $T_n\varphi(d)+O_s(1)$。这里 $F=T_nZ+O_s(1)$ 是原根方程总数。因此实际截断根空间有一个有理子空间，其维数至少
$$
\begin{aligned}
(u-h)(J+1)-F+T_n\sum_{d\in S}\varphi(d)+O_s(1)
&\ge T_n\sum_{d\in S}(\varphi(d)-M)+O_s(1)\\
&\gg T_n B^2 .
\end{aligned}
$$
使用了 $J+1\ge F/u$，未假设余下根方程独立。这个有理空间的整数化格秩等于其维数。

现有固定跨度探针必须处在已消去的物理尾窗内，所以至多 $H\le T_n+O(1)$ 个平移位置，每位置 $s$ 个探针。在 $B^2/s\to\infty$ 的当前范围，真实根格秩下界 $\Omega(T_nB^2)$ 已严格超过探针行数 $sH$。故同一全根格平均行列式不能通过单纯调参令形式首项 $V$ 消失。若改用严格子格，需要另证其余体积与探针非零性。此结论独立于大素数 Hermite 判据，也不排除只去掉部分高度首项或改换探针。

等价地，可以先假设现有探针在整个根格上确有单射。对超额最大的至多 $\lfloor u/2\rfloor$ 个分母应用同一个维数下界，就必须有 $Q=O(s)$。在 $B^2\gg s$ 时这直接给 $Q=o(B^2)$，不需假设 $V$ 的大小，再由反集中得到 $V\gg B^3$。
