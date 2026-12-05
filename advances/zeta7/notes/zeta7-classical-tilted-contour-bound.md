# 倾斜积分路径给出的经典 $\zeta(7)$ 行列式衰减

取 $s=n/4$、$K=3n/2$，沿用[经典四阶导数核](zeta7-classical-derivative-gate.md)及 $(n!)^6/(2i)!(2j)!$ 的矩阵归一化。改用向右倾斜的两条积分射线后，得到实数行列式的界
$$
|\det\mathcal H_{K,s}(\zeta(7))|
\le \exp\!\left[-(12.6547930632\ldots+o(1))n^2\right].
$$
与同一行列式的[外侧素数界](zeta7-classical-outer-reflection.md)合并，若能在 $2n+1\equiv1\bmod 8$ 为素数的辅助子列上把 $p\le2n$ 的总整数化成本控制至 $(7.863+o(1))n^2$，就可完成无理性反证。

## 路径变形与额外外势

先按[竖直积分公式](zeta7-classical-contour-bound.md)把有理核上的四阶导数移到余切因子。再把路径变为
$$
t=n+s+\tfrac12+c|v|+iv,\qquad v\in\mathbb R,\quad c=\tfrac9{20}.
$$
两条射线分别处于上、下半平面，在原路径的实轴交点相接。变形不经过任何极点。在固定 $n$ 后送连接两条路径的横线至无穷，横线积分趋于零，因为包含多项式的有理核至少有三次负幂，余切导数又呈指数衰减。射线上的 $|(\pi\cot\pi t)^{(4)}|$ 由 $C e^{-2\pi|v|}$ 控制。对 $|v|\ge1/10$ 可用余切的几何级数展开，对更小的 $|v|$ 则用路径始终位于半整数邻域。

记 $y=v/n$、$\delta=1/4$、$A=7/4$、$\kappa=3/2$，令 $z(y)=A+c|y|+iy$。定义
$$
\phi_a(y)=\log\frac{(a+c|y|)^2+y^2}{a^2}.
$$
有理核相对于 $y=0$ 的附加负对数，在 $n$ 尺度上是 $2\int_{\delta}^{3+\delta}\phi_a(y)\,da-3\int_{1+\delta}^{2+\delta}\phi_a(y)\,da$。这里用 Riemann 求和近似因子乘积。参数 $a$ 远离零，各网格的一致误差可吸收到每个变量固定次幂的 $1+|y|$，再用余切衰减的任意小部分控制。

平方节点的 Vandermonde 可按两因子估计，
$$
\begin{aligned}
|z(y)-z(u)|&\le\sqrt{1+c^2}\,|y-u|,\\
|z(y)+z(u)|^2&\le (2A)^2 g(y)g(u),\qquad
g(y)=(1+c|y|/A)^2+y^2/(2A^2).
\end{aligned}
$$
第二式用到了 $(a+b)^2/4\le a^2b^2$ 对 $a,b\ge1$ 成立，以及 $(y+u)^2\le2(y^2+u^2)$。因此除了前因子 $\sqrt{1+c^2}$ 外，附加的外势为
$$
W(y)=\frac{2\int_\delta^{3+\delta}\phi_a(y)\,da
             -3\int_{1+\delta}^{2+\delta}\phi_a(y)\,da}{\kappa}
             -\log g(y).
$$

## 一维区间证书与能量

$W$ 在正半轴上递增。对 $y\ge0$，导数 $\phi_a'(y)=2[ca+(c^2+1)y]/[(a+cy)^2+y^2]$ 随 $a$ 递减，因为对 $a$ 求导的符号由 $c(y^2-(a+cy)^2)-2y(a+cy)$ 决定，后者为负。$(\log g)'\le\phi_A'$，因为 $\log((A+cy)^2+\lambda y^2)$ 对 $y$ 的导数随 $\lambda$ 增加。把左边和中间的单位积分区间配对后，$W$ 的积分部分在除以 $\kappa$ 前，其导数至少是 $\phi_{1+\delta}'+2\phi_{3+\delta}'$。这个和至少为 $\kappa\phi_A'$，因为 $1+\delta<A$ 且 $\phi_{3+\delta}'/\phi_A'\ge(A/(3+\delta))^2>1/4$。

取 $L=3/5$、$\beta=3/2$、$\gamma=3/5$。在 $0\le y\le L$ 上，用 Arb 区间运算核实 $W(y)\ge\beta y+\gamma y^2$。靠近零点使用导数区间和 $W(0)=0$，其余格子用单调性及左端点的下界。故在整个实轴，
$$
W(y)\ge \beta\min(|y|,L)+\gamma\min(y^2,L^2).
$$
令 $\alpha=2\pi/\kappa$，以下计算外势 $V(y)=\alpha|y|+\beta\min(|y|,L)+\gamma\min(y^2,L^2)$ 的平衡能量。取 $b<L$ 满足 $(\alpha+\beta)b/\pi+\gamma b^2/2=1$，置 $m=(\alpha+\beta)b/\pi$。平衡测度是两种概率测度的混合，权重 $m$ 对应半径在 $[0,b]$ 间均匀混合的反正弦测度，权重 $1-m$ 对应半径 $b$ 的半圆测度。它们的对数势 $U$ 在 $0<y<b$ 满足 $2U'(y)=\alpha+\beta+2\gamma y$。在 $b<y<L$，$U'$ 递减而 $V'$ 递增，因此 $V'-2U'\ge0$。在 $y\ge L$，证书核验了
$$
U'(y)\le U'(L)=\frac{\alpha+\beta}{\pi}\arcsin(b/L)
 +\gamma\bigl(L-\sqrt{L^2-b^2}\bigr)<\alpha/2.
$$
这些等式和不等式给出了整个实轴上的平衡测度条件。利用其一阶绝对矩、二阶矩及 $U(0)=\log(b/2)-m-(1-m)/2$，能量为
$$
E=\frac12\!\left[
(\alpha+\beta)\left(\frac{mb}{\pi}+\frac{4(1-m)b}{3\pi}\right)
+\gamma\left(\frac{mb^2}{6}+\frac{(1-m)b^2}{4}\right)\right]
-\log(b/2)+m+\frac{1-m}{2}.
$$
沿用竖直积分中的对数能量截断，即可用 $E$ 控制有限多重积分的 $n^2$ 尺度上界。为处理体积项，可先扣留任意小的线性外势。因余下外势仍有统一线性下界，相关平衡测度的一阶绝对矩有一致上界；令扣留量趋于零时，能量回到上述值。

乘回核的首项衰减 $R(\delta)$、平方节点及阶乘的归一化后，指数为
$$
\kappa R(\delta)+\kappa^2\left[
E-\log(2A)-\tfrac12\log(1+c^2)+2\log(2\kappa)-3\right].
$$
在工作区根目录运行 `python work/hankel/W_real_tilt_check.py` 可核验此式严格大于 $12.654$。未舍入的证书值减去 $2683/560$ 严格大于 $7.863$。

目前[素数 $2$ 的精确有限样本](zeta7-classical-two-adic-diagnostic.md)单独给出 $13.23n^2$ 至 $14.75n^2$ 之间的归一化对数成本，已超过新的全部内素数预算。这些样本尚不能推出辅助子列上的渐近下界，也没有给出所需的整数化上界。

## 两段三重极点核的实数界

同一倾斜路径也适用于
$$
Z_n(t)=(2t+n)
\left[\prod_{j=-n}^{0}(t+j)\prod_{j=n}^{2n}(t+j)\right]^{-3},
\qquad s=n/16,\qquad K=3n/2,
$$
矩阵仍乘 $(n!)^6/(2i)!(2j)!$。此时 $\delta=1/16,\ A=25/16$，外势中的核项改为
$$
W(y)=\frac{3}{2\kappa}
\left(\int_{\delta}^{1+\delta}\phi_a(y)\,da+\int_{2+\delta}^{3+\delta}\phi_a(y)\,da\right)-\log g(y).
$$
左侧积分区间的导数已经至少为 $\phi_A'$，而 $3/(2\kappa)=1$，所以 $W$ 仍在正半轴递增。保持 $c=9/20$，用 $L=23/40,\ \beta=58/25,\ \gamma=1/10$ 核验同样的截断二次下界与平衡测度条件。长度为一的两段积分使首项常数变为 $R=3[(1+\delta)\log(1+\delta)-\delta\log\delta+(3+\delta)\log(3+\delta)-(2+\delta)\log(2+\delta)]$。同一脚本由此给出实数衰减指数 **$11.7799612935\ldots$**，超过竖直路径的 $11.615$。此处给出的是实数界，整数化和辅助素数条件需要按 $Z_n$ 的极点重新计算。
## 直接核验完整外势

也可保留完整外势，用[竖直积分证书](zeta7-classical-contour-bound.md)的混合反正弦测度和单变量核验。取倾斜系数 $c$，在外势中把 $A+iv$ 替换为 $A+c|v|+iv$，并将 Vandermonde 带来的对数项替换为
$$
-\kappa\log\!\left((1+c|v|/A)^2+v^2/(2A^2)\right).
$$
因为倾斜路径的差值上界，还从衰减指数减去 $\frac12\kappa^2\log(1+c^2)$。尾积分仍保留 $e^{-n\sum|v_i|/1000}$。

对半整数核取 $(c,b,a_0)=(9/20,64/125,39/20)$，对两个三重极点区间的核取 $(c,b,a_0)=(3/10,12/25,41/20)$，并各取 $a_1=2(1-a_0b)/b^2$。在 $0\le v\le3$ 用 $|(V-2\kappa U)'|<48$ 和 Arb 区间核验。导数界用
$$
0\le \frac{d}{dv}\log|a+cv+iv|
\le \frac c a+\frac{v}{a^2+v^2}
\quad(a>0,\ v\ge0)
$$
逐段积分即可。$v\ge3$ 时，分母项的导数非负，半整数分子的扣除导数不超过 $6(1+c/2)/v$，Vandermonde 项的扣除导数不超过 $2\kappa/v$。连同 $U'(v)\le1/\sqrt{v^2-b^2}$ 给出这一尾段的递增性。

脚本 work/zeta7-classical-contour-check.py 核验的衰减指数下界分别为 $12.7096952839\ldots$ 和 $11.8383875220\ldots$。结合各自的外侧成本，两个核对应的保守内侧充分预算分别为 $(7.917+o(1))n^2$ 和 $(3.781+o(1))n^2$。
