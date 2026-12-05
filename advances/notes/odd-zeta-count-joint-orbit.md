# 联合估计有共同倍数的失活轨道

记 $N_s$ 为 $\zeta(3),\zeta(5),\ldots,\zeta(s)$ 中的无理值个数。把具有共同倍数的约分分母合起来估计后，得到
$$
 \liminf_{\substack{s\to\infty\\ s\text{ 为奇数}}}
 \frac{N_s(\log s)^{1/3}}{s^{2/3}}>1.7119925.
$$
所用尺度是 $2\le m\le B$ 且 $m\prod_{p\in\{2,3,5,7,11\},\,p\mid m}(1-1/p)\le cB$，取 $c=51/100$、$\gamma=35557/100000$。其尺度密度为 $K_*=7595153/9240000$。以下在 $c\ge1/2$ 时给出联合估计。其余根格、探针和轨道矩沿用前一轮。 [全分格构造](odd-zeta-count-weighted-caps.md) · [前一轮的权重核验](odd-zeta-count-overlap-support.md)

## 与较大分母联合计费

令 $P_m$ 是原分子，$Q_d=\sum_{d\mid m}P_m$ 是约分分母 $d$ 的合并分子。若 $Q_d=0$，称这个轨道失活。以 $b_0$ 记恒零的 $P_m$ 数，取 $x=b_0/u$，其中 $u/B\to\gamma$。对每个恒零 $P_m$ 收取 $\lambda B$ 的费用，再在总上界里加回 $\lambda B b_0$。把重量除以 $B$ 后，原私有分母预算对 $d\le B/2$ 照付全部 $\varphi(d)/B$，对 $d>B/2$ 付 $(\varphi(d)/B-\lambda)_+$。联合估计用实际的 $Q_d$ 关系扣减这一预算。

若 $B/3<d\le B/2$，则 $d$ 的两个尺度恰为 $d,2d$，两者均被选入。写 $w=\varphi(d)/B$、$\alpha=\varphi(2d)/\varphi(d)$，其中奇数 $d$ 有 $\alpha=1$，偶数 $d$ 有 $\alpha=2$。当 $P_{2d}\ne0$ 时，可失活的重量至多 $w$。当 $P_{2d}=0$ 时，低轨道失活需要 $P_d=0$，于是两个原分子都要付费。合计上界是
$$
\max\{w,\ \alpha w-\lambda,\ (1+\alpha)w-2\lambda\}.
$$
与原值 $w+(\alpha w-\lambda)_+$ 比较，可扣除 $\min\{(\alpha w-\lambda)_+,\lambda\}$。

## 再纳入第三个倍数

对 $B/4<d\le B/3$，若 $3d$ 没有选入，仍使用上述两尺度估计。若 $3d$ 选入，$Q_d=P_d+P_{2d}+P_{3d}$。当三个相加项恰有一个非零时，$Q_d$ 必定非零。若 $d$ 为奇数，$\varphi(2d)=\varphi(d)$，$\varphi(3d)\ge2\varphi(d)$，且 $3d$ 不会与前一段的偶尺度重合。两个高尺度均为零时，至少付出 $\min(w,\lambda)$ 的低轨道损失或原分子费。至少一个高尺度非零时，至少损失 $(w-\lambda)_+$ 的高尺度原费用。故可扣除 $\min\{(w-\lambda)_+,\lambda\}$。

若 $d$ 为偶数，$e=3d/2\in(3B/8,B/2]$，$Q_e=P_e+P_{3d}$ 与三尺度轨道共用 $3d$。置
$$
A=(2w-\lambda)_+,\quad C=(\varphi(3d)/B-\lambda)_+,\quad
D=\min(w,\lambda),\quad E=\min(\varphi(e)/B,\lambda).
$$
当 $P_{3d}\ne0$ 时少付至少 $C$，当 $P_{3d}=0$ 时至少少付 $E+\min(A,D)$。原有 $e,3d$ 对扣除了 $\min(C,E)$，因此新增扣减至少是 $\min\{(2w-2\lambda)_+,\lambda\}$。这是因为 $w>\lambda$ 时 $D=\lambda$、$A\ge2w-2\lambda$、$C-E\ge2w-2\lambda$，而 $w\le\lambda$ 时所求下界是零。每个 $e$ 只可能来自一个 $d$，所有其他尺度分别处在互不重叠的区间中，所以可累加这些扣减。

## 精确积分和计数常数

所有新增扣减都形如 $(\xi w-\tau)_+-(\xi w-\tau-\lambda)_+$。用不超过 31 的素数整除型划分 $d$，其密度和有限欧拉比记为 $\rho,f$。写 $w=t fY$ 且 $t=d/B$，$Y$ 为剩余素因子带来的欧拉比。令 $\mu_-$ 是 $\mu=\prod_{p>31}(1-p^{-2})$ 的有理下界。由 $\varphi(d)/d$ 的 Möbius 展开，在该型的任一固定区间 $d/B\in[\ell,r]$ 有
$$
\sum_d\varphi(d)
 =\rho f\mu\,B^2(r^2-\ell^2)/2+O(B\log B).
$$
展开后，每个互素的尾因子给一个固定剩余类计数，求和误差用 $\sum_{j\le B}1/j$ 控制。对第一正部只在 $t\ge\tau/(\xi f\mu_-)$ 的后缀上使用线性下界 $\xi w-\tau$，其余处用零；应用上述一阶矩和整数计数，所得下界就是把 $Y$ 换为 $\mu_-$ 的正部积分，按总重量 $B^2$ 归一化后的误差为 $O((\log B)/B)$。对第二项直接用 $Y\le1$。线性正部在有限区间上的积分都为有理数。$3d$ 是否选入取决于该型及 $t$，故只需在其对应有理端点分段。

把积分所得节省从前一轮私有分母预算的 $C_\lambda^{\rm priv}$ 中扣掉，得到 $C_\lambda^{\rm joint}$。定义
$$
 A_{\rm joint}(x)=\max_\lambda\left[x-
      \frac{\lambda\gamma x+C_\lambda^{\rm joint}}{z_-}\right],
\qquad a=\frac{Z_0^+}{4z_-},
$$
其中 $z_-<Z_*$ 与 $Z_0^+>3/\pi^2$ 为有理界。若 $h/u=y$ 是第二类失活行的归一化秩，且 $A_{\rm joint}(x)+y\ge a$，则联合预算给失活重量上界 $Z(x+y)+O(B\log B)$。剩余的矩形区域沿用原有支撑和矩估计。额外的次数费用 $O(nB\log B)$ 在 $B\asymp(s^2/\log s)^{1/3}$ 时是 $o(ns)$，因此原固定跨度预算适用。系数仍由尺度密度 $K_*$、轨道矩 $Z_*,W_*$ 与
$$
 (K_*-\gamma)\left(\frac{3\pi^2}{16(Z_*^2/\gamma-W_*)}\right)^{1/3}
$$
给出。有理核验器接受 342 个矩形，排除 11 个与核验域无交集的矩形，并验证闭式系数严格在 $(1.7119925,1.7119928)$ 内。 [核验器](../checks/odd-zeta-count-joint-orbit-check.py)
