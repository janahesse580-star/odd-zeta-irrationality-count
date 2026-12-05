# 经典 ζ(7) 研究路线与可复核结论

## 四值无理性定理

JanaHesse580 的 G46 v1.0.0 给出了如下经典黎曼 ζ 值定理的 Lean 4 形式化。

> ζ(7)、ζ(9)、ζ(11)、ζ(13) 中至少有一个是无理数。

公开入口是 `OddZetaFour.G46.exists_irrational_riemannZeta_seven_to_thirteen`，直接使用 Mathlib 的 `riemannZeta` 和 `Irrational`。发布的公理核对报告列出的依赖是 `propext`、`Classical.choice` 和 `Quot.sound`。该版本的审计记录覆盖 960 个声明，Lean 内核还核验了 243 项冻结数值证书。发布包附有独立 Python 证书校验器，以及在固定依赖与已有证明缓存下运行的 Windows 构建和核对日志。仓库提供论文、形式化证明、复现命令和引用信息。[G46 v1.0.0 源码与发布说明](https://github.com/janahesse580-star/odd-zeta-four-lean) · [版本 DOI](https://doi.org/10.5281/zenodo.24554180)

G46 权重核的行列式阶数为 $70n$，辅助素数为 $p=39n+1$。七个素数分区共同给出非零判据，在 $3220n^2$ 尺度下，形式化总预算为 $-6.110+6.050=-0.060$。论文与仓库说明将行列式方法及部分验证工具追溯至同一作者的 B40a 五值形式化，其下标是 $7,9,11,13,15$。[G46 论文、七区证明与数值证书](https://github.com/janahesse580-star/odd-zeta-four-lean#paper-and-proof) · [B40a v1.1.0](https://doi.org/10.5281/zenodo.24530997)

Zudilin 的四值定理断言 $\zeta(5),\zeta(7),\zeta(9),\zeta(11)$ 中至少一个无理。Lai 与 Zhou 证明 $\zeta(5),\zeta(7),\ldots,\zeta(35)$ 中至少两个无理，从而可删去 $\zeta(5)$ 并保留至少一个无理值。Fauzan 后来单独证明 $\zeta(5)$ 无理，Hyman 在 Archive of Formal Proofs 中发布了该论证的 Isabelle 形式化。[Zudilin](https://www.mathnet.ru/eng/rm427) · [Lai–Zhou](https://arxiv.org/abs/2103.00904) · [Fauzan 预印本](https://zenodo.org/records/22826419) · [Isabelle AFP](https://isa-afp.org/entries/Zeta_5_Irrational.html)

Li Lai 另有相同下标的四值定理，其对象是 Kubota–Leopoldt 函数 $\zeta_2(7),\zeta_2(9),\zeta_2(11),\zeta_2(13)$。以下研究笔记均取经典实值 $\zeta(7)$。[Li Lai](https://arxiv.org/abs/2304.00816)

## ζ(7) 单值研究的已证结果

### 交错 Padé 形式和有限分母排除

取 $\eta(7)=63\zeta(7)/64$。交错 Padé 给出正余项 $L_m=C_n(-1)^m\eta(7)-P_m$，其中 $P_m$ 有理。选辅助素数 $p/n\to21/4$ 后，只有最后一个有理头含 $p$ 分母，且其七层检验给出 $p^7P_{p-4n}\equiv-720\pmod p$。固定阶矩递推证明首末坐标算术条件的指数只有多项式量级。分母覆盖定理又证明，在此短窗口的旧偏移中，对每个固定 $\varepsilon>0$ 及充分大的 $n$，每个 $\varepsilon n<q<p$ 已经出现完整七层，原共同分母 $D_0$ 满足 $\log D_0=(147/4+o(1))n$。这个共同分母与实际组合后的分母是两个不同的量。[保护素数形式](notes/zeta7-protected-prime-coset.md) · [分母覆盖证明](notes/zeta7-eta-dense-denominator-saturation.md)

四组保护素数证书产生整数形式 $A\zeta(7)-B$。其中 $n=120,144$ 两组的斜率不同，误差严格小于 $10^{-55}$ 和 $10^{-70}$。若 $\zeta(7)=a/b$ 为既约分数，至少有一个整数 $Aa-Bb$ 非零。因而严格排除 $b\le10^{55}$。纯整数校验器从原数据重建各有理头，并用交错级数的 Euler 变换给出有理误差区间。[整数校验器](checks/zeta7-protected-prime-certificate.py) · [系数数据](checks/zeta7-protected-prime-certificate.json)

另取 $p/n\to529$ 的长窗口，对满足文中逐点误差条件的整数对偶轨迹，固定阶传输与两个素数倍点迫使轨迹为交错秩一，余下整数乘子满足 $|\ell|\le T$ 及 $|\ell C_n\eta(7)-Z|\le2T L_{m_1-1}$。该定理约化了短对偶的范围；余下小乘子仍需独立处理。[长窗口秩一定理](notes/zeta7-long-window-rank-one.md)

### 经典行列式的余秩与逐系数分母

对最直接的 Hankel 矩阵 $H_d(X)=\bigl(X-\sum_{k=1}^{i+j}k^{-7}\bigr)_{0\le i,j<d}$，整基变换给出 $\det H_d(X)=\det B_{d-1}(X-A_d)$，其中 $A_d$ 有理。约去有理公共因子后的实余项由端点 Christoffel 函数确定，$\zeta(7)-A_d\asymp d^{-12}$。在 $d=p+1$、素数 $p\ne2,127$ 时，辅助素数给出 $p^7 A_d\equiv128/127\pmod p$。有界素数簇把这项判据同时推广到无穷多个维数上的多个素数，因此这些维数上原逼近的既约分母可压过实衰减。定理适用于所述矩阵与子序列。[单坐标 Hankel 约化、非零判据及尺度证明](notes/zeta7-singleton-determinant-transfer.md)

双区间核在 $49n/32<p<2n$ 的指定带内，末层 Schur 块可经终止 Whipple 变换写成有限域 Hankel 形式。相邻权比的有理差分约束给出余秩至多一。精确校验在五组参数上核对了 420 个矩阵元，其中 $(n,p)=(176,277)$ 的秩恰为 $11/12$。因此统一满秩断言在这个具体末层上有精确反例。[余秩证明](notes/zeta7-classical-two-lobe-residual-rank.md) · [精确校验器](checks/zeta7-classical-two-lobe-residual-rank-check.py)

对另一种经典四阶导数核，四分之一平移且 $K=3n/2$ 时，行列式中最高目标系数的精确 $2$ 进赋值可写成阶乘公式。它推出逐系数统一清分母的 $2$ 进成本至少为 $(18\log2+o(1))n^2$。这一结论所用的是形式目标多项式的最高次系数；给定有理数代入后的实际分母仍可能约分。校验器独立比对了 309 个基准 Gram 矩阵元及六组目标矩阵赋值。[赋值证明](notes/zeta7-classical-two-adic-obstruction.md) · [精确校验器](checks/zeta7-classical-two-adic-obstruction-check.py)

### Catalan 滤波与矩阵局部算术

纵向 Catalan 有限差分在指定参数范围构造正整数 $D$ 和有理数 $A$，满足 $0<D(-1)^n(\zeta(7)-A)\le e^{-cP}$，且 $DA$ 在每个 $p>P$ 处为整。短区间素数定理允许选任意固定 $12/17<\alpha<1$ 并取 $P=N^\alpha$。小素数总成本现有统一上界为 $(7+o(1))P$，仍需和实际误差比较。[纵向滤波证明](notes/zeta7-wz-vertical-filter.md) · [区间及分母校验](checks/zeta7-wz-vertical-filter-check.py)

在另一套完整 Catalan 行列式中，在商块可逆等明示的局部假设下，混合第六层等于一个 Hilbert 矩阵及首尾两处支撑确定的修正。块行列式给出精确退化条件，下一位由调和和与 Schur 补计算。现有精确校验覆盖 372 项调和数例、822 项角块检查和八个更深赋值样本。[混合层证明](notes/zeta7-catalan-mixed-lifts.md) · [精确校验器](checks/zeta7-catalan-mixed-lifts-check.py)

### Euler–Abel 有理逼近的共同分母

对于归一化的整数 Euler 核，可按倍数阈值降序修复指定素数。设核的次数为 $N$，选定素数满足 $p>7$、$p^2>N$ 及 $p\ge H$。修复同时去掉这些素数在有理头实际分母中的贡献，实扰动有 $N$ 的固定次幂乘以 $2^{-H}$ 的上界。素数幂扩展处理任意指定奇素数的高位块，留下由低块决定的显式深度上界。[大素数修复](notes/zeta7-euler-prime-block-repair.md) · [素数幂修复](notes/zeta7-euler-prime-power-repair.md)

同一族有理头 $A_d$ 同时满足 $|\Theta\zeta(7)-A_d|\le e^{-0.33769d}$ 和 $p_*^7A_d\equiv-1\pmod{p_*}$，其中 $d=2p_*-1$ 及 $\Theta=(1-2^{-6})(1-3^{-6})$。保留的素数集合 $q\le d^{0.0116}$ 或 $d/41<q<3d/8$ 对实际分母的已证对数上界是 $(453003188368181579/85038893532450000+o(1))d$，系数约为 $5.32701179$。这来自长逆前缀、Beta 抑制以及于同一个有理头上的逐段 Abel 赋值。它是所列素数的充分上界，不能据此推断实际总分母的主项。[共同有理头与长前缀证明](notes/zeta7-euler-long-prefix-common-budget.md) · [有理预算校验器](checks/zeta7-euler-long-prefix-common-budget-check.py)

这套分离保护核的整数点最大分母另有一个障碍。记 $h_q(d)$ 为该多项式在整数点的最坏 $q$ 分母深度，对每个固定 $0<\alpha<1$，已证
$$
\frac1d\sum_{d^\alpha<q\le d/18}h_q(d)\log q\longrightarrow+\infty.
$$
该证明使用无条件的素数线性型计数。它限制统一逐点处理，Abel 求和后的有理头仍可借助不同剩余类之间的抵消缩减分母。[逐点发散证明](notes/zeta7-euler-middle-pointwise-divergence.md) · [32 个整点例子的精确校验](checks/zeta7-euler-middle-pointwise-divergence-check.py)

## 外部单值声称的算术复查

Anand 的 ζ(7) 预印本 v1 在最后一步需要 $A_{200}+U<-11$。从原文定义按实际素数指数逐段积分，得到 $I_{\rm out}=453803/288000$，并推出 $A_{200}+U\approx4.864790716$。仅 $1<p/K\le37/20$ 一段与表 5 的积分差即为 $10353/800$。这个核对定位到导致 v1 结论失效的算术错误。公开 Lean 审计也得出修正积分，并证明原估计在所有整数截断 $M\ge1$ 下保持正号。[Anand v1 与作者说明](https://zenodo.org/records/22920911) · [公开独立复算](https://github.com/gmDevi/zeta-7-21-lean/issues/1) · [Lean 审计](https://github.com/Deicyde/zeta7-irrational) · [逐段核对记录](notes/zeta7-anand-v1-audit.md)

## 仍待完成的单值证明

四值形式化给出存在性，尚未确定集合中的哪个值无理。单值路线至今得到精确的有限分母排除、无限族的构造与若干局部定理。交错 Padé 仍需统一短解并处理小对偶乘子；经典行列式需在同一构造中控制异常素数的进一步赋值及全部清分母成本；Euler–Abel 分支需要同一个 $A_d$ 的实际全素数分母增长率严格低于实误差衰减率。以上结果没有闭合任一路线的 ζ(7) 单值无理性证明。

随独立证明附原始参数数据和校验脚本。脚本验证有限样本或冻结不等式，渐近结论的论证保存在各自的证明文档。奇 ζ 无理值的渐近计数有独立的定理与公开版本。[奇 ζ 值计数项目](https://github.com/janahesse580-star/odd-zeta-irrationality-count)
