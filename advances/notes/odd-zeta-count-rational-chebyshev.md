# 用指定极点的有理切比雪夫函数估计探针体积

设 $N_s$ 为 $\zeta(3),\zeta(5),\ldots,\zeta(s)$ 中无理值的个数。对同一个整数探针矩阵作新的实换基，可以证明
$$
\liminf_{\substack{s\to\infty\\s\ {\rm 为奇数}}}
\frac{N_s(\log s)^{1/3}}{s^{2/3}}
\ge \frac{331714061361}{428750000000}
=0.773677111046064\ldots .
$$
证明沿用根方程、配对有理探针、全轨道余体积和探针像公因子。新部分是把每一行在旧极点上的真分式换成带相同极点的有理切比雪夫函数。这类函数可由圆盘有限 Blaschke 乘积构造。以下给出适用于重复极点及当前归一化的直接推导。 [切比雪夫–马尔可夫有理函数的原始论文](https://doi.org/10.1112/jlms/50.3.501) · [整数探针与像格公因子](odd-zeta-count-probe-image-index.md)

## 有理切比雪夫换基

记 $T=\tau+\tfrac12$，$x=t/n+\tfrac12$，$y=T^2/x^2$，正实尾上 $0<y\le1$。像第 23 轮一样按顺序把 $p_j=\frac12+j/n$ 重复 $s$ 次，列为 $b_1,\ldots,b_p$，其中 $p=sH$。设
$$
a_l=(b_l/T)^2,\qquad u_l=\sqrt{1-a_l},\qquad
r_l=\frac{1-u_l}{1+u_l},\qquad
F_i(y)=\frac{y^i}{\prod_{l\le i}(1-a_l y)} .
$$
在 $H/n\to\xi<\tau$ 时，全部 $a_l$ 一致落在 $(0,1)$ 内的固定紧区间。平方探针的第 $i$ 行核为 $D_i F_i(y)$，其中 $D_i=S_i\theta_i T^{-2i}$，$S_i,\theta_i$ 为原整数化及第一次三角换基的系数。 [平方变量上原换基](odd-zeta-count-even-probe-volume.md)

令
$$
y=\frac{2+z+z^{-1}}4,\qquad B_i(z)=\prod_{l\le i}\frac{z-r_l}{1-r_lz},
\qquad
C_i(y)=\frac{B_i(z)+B_i(z)^{-1}}2-(-1)^i .
$$
因为 $B_i(1/z)=B_i(z)^{-1}$，右端是 $y$ 的有理函数。单位圆上每个因子模为一，所以 $|C_i(y)|\le 2$ 在整个 $0\le y\le1$ 上成立，且在 $y=0$ 有 $C_i(0)=0$。恒等式
$$
1-a_l y=\frac{(z-r_l)(1-r_lz)}{z(1+r_l)^2}
$$
说明 $C_i$ 的公共分母可取 $\prod_{l\le i}(1-a_l y)$，分子次数至多 $i$。确实，乘这个分母后，得到关于 $z\leftrightarrow1/z$ 对称、指数在 $[-i,i]$ 内的 Laurent 多项式。其分子的常数项为零，因此 $C_i$ 属于 $F_1,\ldots,F_i$ 的张成。在 $z=r_i$ 比较最新极点的最高阶项，得到对角系数
$$
d_i=\lim_{z\to r_i}\frac{C_i(y(z))}{F_i(y(z))}
=\frac12\prod_{l\le i}\frac{4(1-r_i r_l)^2}{(1+r_i)^2(1+r_l)^2}
=\frac12\prod_{l\le i}(u_i+u_l)^2 .
$$
这一比值也适用于最新极点已经重复的情形。$F_1,\ldots,F_{i-1}$ 在该点的极点阶数比 $F_i$ 低。

将 $D_iF_i$ 换成 $D_i C_i/d_i$ 的矩阵 $S$ 因而是单位三角。它的范数满足 $\log\|S\|=O(sn)+O_s(\log n)$。证明是用上式将 $C_i$ 乘清分母后，其 Laurent 系数和为 $\exp(O(i))$。再通过 $z^k+z^{-k}=2T_k(2y-1)$ 化成普通多项式，仍有 $\exp(O(i))$ 的系数界。取 $w=1/y$ 并乘 $w^i$，得到次数小于 $i$ 的分子，其在逆序点 $a_i,a_{i-1},\ldots$ 的 Newton 差商正是 $C_i$ 在 $F_1,\ldots,F_i$ 中的系数。固定圆盘上的多项式导数界给出同一指数界，包括重复节点。另一方面 $u_l$ 一致有正下界，所以 $d_i,d_i^{-1}$ 至多指数增长；$D_i/D_j$ 也在同一范数预算内。于是对根格秩 $m=p-o(sn)$，
$$
\|\bigwedge^m S^{-1}\|\le \|S\|^{p-m}
=\exp(o(msn)).
$$
这仍是对原整数探针外积做实估计；其整数最大子式的公因子 $G_{\rm im}$ 沿用第 24 轮。

## 平均行范数和严格矛盾

公共尾核的实范数率至多 $-I(\tau)$，其中
$I(\tau)=(1+\tau)\log(1+\tau)-\tau\log\tau$。
因为 $|C_i|\le2$，新行的对数范数除以 $sn$ 至多为
$-I(\tau)+(\log |D_i|-\log d_i)/(sn)+o(1)$。
全部行的这项率一致有界，故舍弃 $p-m=o(sn)$ 行不改变平均极限。对归一化探针下标 $h=j/n$，由 $S_i,\theta_i$ 的显式乘积得
$$
\frac{\log|D_i|}{sn}
\ \longrightarrow\ 1+h+\int_0^h\log\frac{(1+w)(1+w+h)}{T^2}\,dw .
$$
设 $P(t)=t^2(\tfrac12\log t-\tfrac34)$。在 $0\le h\le\xi$ 取平均，得到
$$
\mathcal D(\xi,\tau)=2+\frac{\xi}{2}
 +\frac{P(1+2\xi)-P(1)}{2\xi}-\xi\log T .
$$
对 $d_i$ 的分层乘积取平均，因为被积函数关于两变量对称，三角积分变成正方形积分
$$
\mathcal J(\xi,\tau)=\frac1\xi\int_0^\xi\int_0^\xi
\log\left(u(h)+u(w)\right)\,dh\,dw,\qquad
u(h)=\sqrt{1-((h+\tfrac12)/T)^2}.
$$
即 $\mathcal D-\mathcal J-I(\tau)$ 是探针的平均实指数上界。对归一化后的行应用 Hadamard 不等式并计入两次三角换基的低阶费用，得到矛盾的充分条件
$$
\mathcal H<I(\tau)+\mathcal J(\xi,\tau)-\mathcal D(\xi,\tau)
                     +\Gamma_\delta(\xi),
\qquad
\Gamma_\delta(\xi)=\frac{\xi}{4}+\frac{1-\delta}{2}
                       -\frac{1-\delta^2}{16\xi},
$$
其中 $\mathcal H$ 是原根格的余体积预算，$\xi=(1+2\tau)Ez_*/2$，且 $z_*=\lim Z/B^2$。

取 $\alpha=29/50$、$\tau=5000$、$E=353/100$、$\beta=4383/2000$、$\delta=1/100$。核验用有理区间包住 $\xi$，并在单位正方形上用双重复合梯形和给 $\mathcal J$ 下界。该和可作下界是因为 $\log(u(h)+u(w))$ 分别对两个变量凹；每小段的弦低于原函数。平方根以整数开方给出有理下界，全部对数使用有向区间估计。严格指数余量大于 $1$，从而得到上面的计数常数 $\alpha K_*\beta$。 [精确核验器](../checks/odd-zeta-count-rational-chebyshev-check.py)

## 增长阶的限制

当前行范数的改善最多是 $O(1+\tau)$ 的实指数。确实，$\mathcal J\le\xi\log2$，且未归一化的单行率可从下方估为 $1-h+2h\log(h/T)$，在 $0<h\le\xi<\tau$ 上统一为 $-O(1+\tau)$。已有的 $\Gamma_\delta(\xi)$ 也至多与截断比例线性增长。由于 $\xi<\tau$ 要求 $E=O(1)$，继续使用原根方程预算就仍需 $B^3\log B=O(s^2)$。
