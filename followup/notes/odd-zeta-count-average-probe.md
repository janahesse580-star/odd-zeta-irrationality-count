# 用整数行列式平均有理探针的衰减

设 $N_s$ 为 $\zeta(3),\zeta(5),\ldots,\zeta(s)$ 中无理值的个数。对整数根方程格使用注入的整数探针矩阵后，实衰减可以按探针平均，得到
$$
 \liminf_{\substack{s\to\infty\\s\text{ 为奇数}}}
 \frac{N_s(\log s)^{1/3}}{s^{2/3}}\ge \frac{1362275406}{3349609375}=0.406696797593\ldots .
$$
[全轨道公因子估计](odd-zeta-count-all-orbit-content.md) · [完整阶乘衰减的探针](odd-zeta-count-full-decay.md)

## 根方程核和整数探针行列式

沿用四段半格的尺度集合及逐点消元。记 $A=1+2\tau$、$Z$ 为轨道数、$F=(A/2)nZ+O_s(1)$ 为根方程数、$u$ 为消元核维数。取偶次数 $D=2\lfloor(1+\eta)F/u\rfloor$，使变量数 $M=u(D/2+1)$ 严格大于 $F$。在原整数泰勒基中记根方程解格为 $\Lambda\subseteq\mathbb Z^M$，其秩为 $m=M-R$，其中 $R$ 为根方程秩。

反设 $N_s\le\lfloor\alpha K\rfloor$。对每个根格向量，使用完整阶乘衰减的有理探针，并以 $A_0 d_{n+j}^s$ 整数化。这里 $A_0$ 是固定的有理 ζ 值公分母。每个整数化探针都是 $\Lambda\to\mathbb Z$ 的线性映射。由失活轨道估计，有统一的余子式次数界 $d_*\le 2\eta F+O(nB)+O_s(1)$。令 $H=\lfloor d_* /(2s)\rfloor+u+1$，则原双侧非零性证明保证所有 $sH$ 个探针共同给出单射。在实向量上也成立：同一余子式和留数证明只用域上的线性代数与实际系数的非零性。于是
$$
 \eta F+O_s(1)\le m\le sH\le \eta F+O(nB)+O_s(1).
$$
由于 $\eta\asymp s/B^2$ 且 $B=o(s)$，有 $R=(1-o(1))F$，且 $m/(sn)$ 与 $H/n$ 在先令 $n\to\infty$、再令 $s\to\infty$ 的极限中趋向相同的正数
$$
 \xi=AEz_*/2,\qquad \eta=Es/B^2,\quad z_*=\lim_{B\to\infty}Z/B^2.
$$

取 $\Lambda$ 的一组整数基，再从探针中选 $m$ 个在 $\Lambda\otimes\mathbb R$ 上线性独立的行。它们在此基上的方阵行列式为非零整数，故绝对值至少为 1。把其列换到 $\Lambda\otimes\mathbb R$ 的正交基中，并应用 Hadamard 不等式，得到
$$
 1\le\det(\Lambda)\prod_{(j,a)\,\mathrm{被选}}
       \|T_{j,a}\|_{(\Lambda\otimes\mathbb R)^*}.
$$
每个探针可单独用原实轴估计。把系数最大范数换成欧氏范数不增加上界，求和和组合中的项数所引入的 $O_s(\log n)$ 在除以 $sn$ 后消失。故探针对数范数除以 $sn$ 的上界为 $1-I(\tau)+G_\tau(j/n)+o(1)$，其中 $G_\tau(h)=h+(1+h)\log(1+h)+(\tau-h)\log(\tau-h)-\tau\log\tau$。这一估计在 $0\le j/n\le\xi+o_s(1)<\tau$ 上一致。由于只舍弃 $sH-m=o_{n,s}(sn)$ 行，且 $G_\tau$ 在这里有界，任意可用的独立子集都给出相同的领先平均上界
$$
 \frac{1}{m sn}\sum_{(j,a)\,\mathrm{被选}}\log\|T_{j,a}\|
 \le 1-I(\tau)+\frac{1}{\xi}\int_0^\xi G_\tau(h)\,dh+o(1).
$$
因此单独一个探针可以有正的额外费用，只需总体平均满足严格不等式。

## 余体积与最终预算

方程格的原有算术估计直接给出 $\log\det\Lambda\le DR\log B-\log G+o(n^2B^3\log B)$，其中 $G$ 为极大行子式的公因子。由于 $R=(1-o(1))F$，可使用全部约分分母的平方矩以及辅助素数的第二段贡献。除以 $m sn$，取 $B=\lfloor\beta(s^2/\log s)^{1/3}\rfloor$，得到余体积预算
$$
 \frac{A}{3E}\Big(\frac{z_+}{(1-\alpha)K_*}-\frac{W_-}{z_+}\Big)\beta^3+o(1).
$$
其中 $z_+,W_-$ 分别是轨道权重上界和总平方矩下界。取 $\alpha=29/50$、$\tau=21$、$E=11/5$、$\beta=144/125$，令 $n$ 沿偶数增长。精确核验给 $13.20600<\xi<13.20608$，探针的平均额外指数小于 $-1.9439887$，余体积预算小于 $5.0091955$。它严格小于 $I(\tau)-1-\xi^{-1}\int_0^\xi G_\tau(h)\,dh$，因此整数行列式的对数小于零，产生矛盾。计数常数为 $\alpha K_*\beta=1362275406/3349609375$。 [精确核验](../checks/odd-zeta-count-average-probe-check.py)
