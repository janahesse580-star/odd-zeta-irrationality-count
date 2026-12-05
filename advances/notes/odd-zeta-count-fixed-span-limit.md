# 固定跨度探针的闭式计数常数

设 $N_s$ 为 $\zeta(3),\zeta(5),\ldots,\zeta(s)$ 中无理值的个数。对第 26 轮的固定跨度探针，把有理切比雪夫对角项的极限双重积分化为闭式，得到
$$
\liminf_{\substack{s\to\infty\\s\ {\rm 为奇数}}}
\frac{N_s(\log s)^{1/3}}{s^{2/3}}
\ \ge\
\alpha K_*\left(\frac{3\pi^2}{16 V_*}\right)^{1/3}
>0.8339132,
\qquad
V_*=\frac{Z_*^2}{(1-\alpha)K_*}-W_* .
$$
这里 $\alpha=29/50$，$K_*=2609723/4287500$，$Z_*=\lim_{B\to\infty}Z/B^2$，$W_*$ 是全部约分分母的 $\varphi(2a)^2$ 平方和除以 $B^3$ 的极限，均按已有四段半格反链计算。式中闭式常数位于 $(0.8339132,0.8339135)$。 [四段反链](odd-zeta-count-multiplier-antichain.md) · [全部约分分母](odd-zeta-count-all-orbit-content.md) · [固定跨度构造](odd-zeta-count-fixed-span.md)

## 按窗口比例写出实预算

固定 $0<r<1$，取 $\xi=r\tau$，即 $E=2r\tau/((1+2\tau)Z_*)$。取任意足够大的固定整数 $\tau$，然后使用原证明的极限顺序。记 $T=\tau+\tfrac12$，
$$
P(x)=x^2(\tfrac12\log x-\tfrac34),\qquad
u_\tau(h)=\sqrt{1-((h+\tfrac12)/T)^2}.
$$
第 26 轮的严格指数条件为
$$
\frac{1+2\tau}{3E}
\left(\frac{Z_*}{(1-\alpha)K_*}-\frac{W_*}{Z_*}\right)\beta^3
<
I(\tau)+\frac1\xi\int_0^\xi\int_0^\xi\log(u_\tau(h)+u_\tau(w))\,dh\,dw
-2-\frac{P(1+2\xi)-P(1)}{2\xi}+\xi\log T .
$$
式中使用准确的欧拉矩极限；上一轮的有限参数核验用有理区间代替这些极限。除以 $\tau$，保持 $r$ 固定并令 $\tau\to\infty$，有
$$
\frac{2V_*}{3r}\,\beta^3
<
r\bigl(\tfrac32-\log(2r)\bigr)+\frac{K(r)}{r},
\qquad
K(r)=\int_0^r\int_0^r\log(u(x)+u(y))\,dx\,dy,\quad
u(x)=\sqrt{1-x^2}.
$$
这是极限下的一个充分条件。只要这个条件严格成立，就可先固定一个足够大的有限 $\tau$，使原有限参数的不等式也严格成立，继而证明对应的 $\alpha K_*\beta$ 下界。这样不需要把已有的探针换基或根方程估计加强成关于 $\tau$ 的一致估计。

## 边界值与单调性

设
$$
F(r)=r^2\bigl(\tfrac32-\log(2r)\bigr)+K(r).
$$
固定 $v=u(y)>0$，对 $x$ 分部积分，得到
$$
\int_0^r\log(u(x)+v)\,dx
= r\log(u(r)+v)
 +\int_0^r\frac{1-u(x)^2}{u(x)(u(x)+v)}\,dx .
$$
交换 $x,y$ 并取平均后，双积分中的导数项简化为
$\tfrac12(1/(u(x)u(y))-1)$，故
$$
K(r)=r\int_0^r\log(u(r)+u(y))\,dy
     +\tfrac12\bigl((\arcsin r)^2-r^2\bigr).
$$
这也适用于 $r=1$。对数项在平方域上下分别由 $\log 2$ 和 $\log u(y)$ 控制，端点奇性可积；对称化后的导数项由 $1/(u(x)u(y))$ 控制，积分亦有限。因为
$\int_0^1\log u(y)\,dy=\log 2-1$，
$$
K(1)=\log 2+\frac{\pi^2}{8}-\frac32,\qquad
F(1)=\frac{\pi^2}{8}.
$$

还能在这一固定反链和探针的极限预算中确认边界给出最大的值。移动积分边界给出
$$
F'(r)=2r(1-\log(2r))+2\int_0^r\log(u(r)+u(y))\,dy.
$$
由于 $\log u(y)$ 递减，
$r^{-1}\int_0^r\log(u(r)+u(y))\,dy\ge\log 2-1$。因此 $F'(r)\ge-2r\log r>0$ 对 $0<r<1$ 成立。

对于任意 $\beta^3<3\pi^2/(16V_*)$，都可依次选 $r<1$ 足够接近一，再选固定 $\tau$ 足够大，最后令 $s\to\infty$。所得下界对所有这样的 $\beta$ 成立，取其上确界即得闭式常数。数值核验用欧拉积的有向区间和 Machin 公式的交错级数有理区间比较常数的立方。 [精确核验器](../checks/odd-zeta-count-fixed-span-limit-check.py)

增长阶中的 $(\log s)^{-1/3}$ 仍来自根方程余体积。这里取上确界的是固定半格反链与固定跨度探针的这项指数预算。
