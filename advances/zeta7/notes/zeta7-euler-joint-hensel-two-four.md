# 同一个有理头上的二块与四块联合提升

沿 $L/d\to.0312$、$r/d\to.3438$ 的八带参数，保留四块上下两段的约分和二块自动段的四层上界。记 $\mathcal U$ 为 $R-L<q\le R$ 的二块上沿目标，$\mathcal F$ 为 $.225<q/d<.249$ 中已作平方修复的四块目标。两组都有 $Q(qz)$ 局部整，实际头深度至多七。 [八带参数](zeta7-euler-four-block-expanded-joint.md) · [自动段的四层上界](zeta7-euler-pure-six-two-block-automatic-one-digit.md)

下述整数高位系数使 $\mathcal U$ 和 $\mathcal F$ 的全部目标深度至多六，并使二块 $.349<q/d<.3547$ 子带深度至多五。保护素数判据及 $e^{-.3764d}$ 的实界保持，系数高度指数仍为 $.1246$。

## 最后阶段的高度

对四块的模平方高字符，清分母的整数 Newton 矩阵模 $q$ 仍只来自四块首位行，其秩为 $O(d/\log^2d)$。因此一个 $k$ 阶子式相对于 $q^{2k}$ 的满预算至多支付 $k+O(d/\log^2d)$ 层。低字符保持原来的低秩界。还可利用上沿截短单根数的上界 $(3q-d+o(d))/\log d$，与四块单删根方向节点数的下界一起计价。若 $s=k\log d/d$，后一种高字符只有在 $\ell(q/d)\le 2s+o(1)$ 才可能出现，其中 $\ell(x)=.375-x-\max(.0312,1-4x)$。积分后，最后阶段的指数严格小于 $.0636$。在此前各类低行保持齐次的条件下，因而可以用高度 $e^{(.0636+o(1))d}$ 修复最后阶段的任意相容右端。 [精确节点数与积分](zeta7-euler-four-block-seventh-layer.md) · [本原格和投影](zeta7-euler-upper-repair-height.md)

## 第一次共同改动

写 $\Phi=Q(qz)$，以及 $F_q=q^7A$。在二块上沿，增量带一个 $q$ 时可任意改变 $\Phi\bmod q$ 的一次系数，二次系数和单位矩 $q\mathcal T^{\mathrm{unit}}(Q/s)\bmod q$ 随之保持。原二块曲线给出光滑的模素数零点。 [二块光滑点](zeta7-euler-pure-six-two-block-hensel.md)

在增强四块，记 $P_b=z(z-1)(z-b)$、$\Delta_w P=P(z)-wP(z+1)$，取两个单删根空间 $V_q$ 中的方向
$$
 H_1=w^{-1}\Delta_w(P_2-P_3),\qquad K'=\Delta_wP_3-(1+w)\Delta_wP_2.
$$
分别有 $\mathcal T_w(H_1/z)=w^{-1}$、$\mathcal T_w(K'/z)=0$，且 $[z]K'=2w^{-1}$。用两方向系数 $S,T$ 写 $F_q\bmod q$，最高齐次项为
$$
 -S\operatorname{Tr}\{w^{-1}(S[z]H_1+2w^{-1}T)^6\}.
$$
在 $[0:1:0]$ 的 $S$ 偏导为 $-64$，从而也能选出光滑仿射根。这里单位类有整的乘 $q$ 矩，且在所选增量下模 $q$ 固定。所需紧部变化记为 $\eta_q\in V_q$。 [四块局部公式](zeta7-euler-four-block-seventh-layer.md)

令 $\Pi=\prod_{q\in\mathcal U\cup\mathcal F}q$，其高度指数至多 $.0552$。共同改动取 $\Pi y$。在二块，给 $y$ 的首位行选取希望的一次改变量乘 $(\Pi/q)^{-1}$。在四块，指定其平方行 $C_q(y)=q^2Q_y(qz)$ 的目标为 $q(\Pi/q)^{-1}\eta_q\pmod{q^2}$。此目标对所有低字符都相容，因为它带一个 $q$，而 $\bar\lambda$ 在 $V_q$ 上为零。其他所有素数的修复行取齐次。用最后阶段的短向量修复 (y)，使两段原有紧部整性和已修复的模数都保持，并取得 $F_q\equiv0\pmod q$。总改动高度指数至多 $.0636+.0552=.1188$。

## 再升一位与总账

选 $\mathcal J\subset\mathcal U$ 为 $.349<q/d<.3547$ 的目标，令 $\Pi_J=\prod_{q\in\mathcal J}q$。再加 $\Pi\Pi_J y'$。对 $q\in\mathcal J$，按二块的光滑方向选择首位行，使 $F_q\equiv0\pmod{q^2}$。其余二块和四块的原行取齐次，故 $Q_{y'}(qz)$ 整，乘额外的 $q$ 后保持刚得到的 $F_q\bmod q$。所有其他素数的原有约分条件保持。总高度指数至多 $.0636+.0552+.0057=.1245$。 [二块二阶改动的整性](zeta7-euler-two-block-joint-hensel.md)

在 $d/10<q<3d/8$ 上的充分对数分母上界因此再省 $(.0609+o(1))d$，变为
$$
 \bigl(301237/90000+o(1)\bigr)d\approx 3.34708d.
$$
还需将全体素数对实际分母的贡献压到 $(.3764-\varepsilon)d$，才能闭合无理性反证。

在 $d=325$ 的同一个有理头上，对 $q=113,79$ 的完整有理数重算给出深度 $(7,7)\to(6,6)\to(5,6)$。三次同时核验了 $p_*=163$ 的保护同余。八、九块低端还可以叠加到这个构造。 [共同有理头核验](../checks/zeta7-euler-joint-hensel-two-four-check.py) · [八、九块低端的共同修复](zeta7-euler-low-eight-nine-joint.md)

## 工作台的模二十四估计给出显式节点数

当 $d\ge13\cdot10^9$、$.3438d\le q\le.375d$ 且 $q$ 为素数时，二块上沿的两个相位各至少有 $.0151d/\log d$ 个实际节点。取 $a=d-q,\ b=2q$，区间长至少 $.0314d$，两端均超过 $8\cdot10^9$，且 $a+b\le11d/8$。新的工作台定理在模 24 每个互素类上给出
$$
 |\psi(x;24,c)-x/8|\le\frac{x}{840\log x}.
$$
每个模六目标相位 $q$ 或 $-q$ 各由四个模 24 的互素类组成。把四类相加后，$(a,b]$ 内的 Mangoldt 权至少为
$$
 \frac{.0314d}{2}-\frac{4(11d/8)}{840\cdot22}.
$$
真素数幂的总权至多 $\sqrt d\log d$，在该阈值以上小于 $24d/110000$。剔除它们并除以 $\log d$，得到所述节点下界。$2q$ 为合数，且每个取得的素数 $P>d-q>p_*$ 都符合分离保护的删根条件，故 $t=P-q$ 确实是原上沿行的节点。这个显式估计覆盖当前扩大的上沿窗。 [工作台的模 22 至模 30 偶模数定理](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/38a12051793a3a87e6139502a8b5d4affae5080f/lean/Conjectures/Cuts/Taskd0a8995041e206fe36cb9c8a.lean#L17098)
