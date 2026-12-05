# 混合权重 Euler 余项的复路径估计

沿用[混合权重的十一段约分构造](zeta7-euler-multiphase-deletion.md)的参数和有理头 $A$，写 $L=\Theta\zeta(7)-A$。保持 $d,r,h,D,Q,J,\Theta$ 原样，可以证明
$$
|L|\le \exp(-0.025d)
$$
对充分大的 $d\in25000\mathbb N$ 成立。指数率 $0.025$ 大于原构造由两类已知第七层非零素数给出的 $37/3000$。此估计还需要与实际总分母的上界配合。

## 删根积分化为一个 Beta 积分

对 $\omega\ne1$ 定义有理生成函数 $S_{\omega,F}(x)=\sum_{s\ge1}(\omega x)^s F(s)$，先在 $|x|<1$ 定义。令 $E_d(s)=\prod_{j=1}^d(1-s/j)$。其生成函数为
$$
S_{\omega,E_d}(x)=-\left(\frac{-\omega x}{1-\omega x}\right)^{d+1}.
$$
除掉因子 $1-s/j$ 在生成函数上等价于求解 $1-(x/j)\partial_x$。沿正实轴生成函数在无穷远有界，故除去此因子的作用是 $S(x)\mapsto\mathbb E S(xe^{X_j})$，$X_j$ 为速率 $j$ 的指数变量。这一点也可将该算子直接作用到积分 $\int_0^\infty j e^{-jv}S(xe^v)\,dv$ 上核对。

删根集合 $D$ 是步长 $12$ 的连续等差数列，写为 $\{12a,12(a+1),\ldots,12(a+m-1)\}$。若 $T$ 是相应独立指数变量之和，$e^{-12T}$ 具有参数 $(a,m)$ 的 Beta 分布，因为它的各阶矩为
$$
\prod_{k=0}^{m-1}\frac{a+k}{a+k+n}
=\frac{\mathrm B(a+n,m)}{\mathrm B(a,m)}.
$$
变量 $y=e^{-T}$ 给出精确的单重积分
$$
S_{\omega,B}(x)=-\frac{12}{\mathrm B(a,m)}
\int_0^1 y^{12a-1}(1-y^{12})^{m-1}
\left(\frac{-\omega x}{y-\omega x}\right)^{d+1}\,dy .
$$
这里 $12a>d/100$、$m=(13/1200)d+O(1)$。由 Stirling 公式，
$$
\frac1d\log\frac1{\mathrm B(a,m)}
\longrightarrow \frac{14\log14-13\log13}{1200}<\frac1{300}.
$$
最后利用 $\log14<3$ 和 $13\log(1+1/13)<1$。

## 路径与有理区间证书

对 $\arg\omega\in\{\pi/3,\pi/2,2\pi/3\}$，把路径改为 $y=t-6it(1-t)$，$0\le t\le1$。极点 $y=\omega x$ 在上半平面，变形区域内没有极点。共轭分支取共轭路径，$\omega=-1$ 取实路径 $y=t$。记 $v=t(1-t)$。这些路径都满足
$$
|y|^2\le t^2(1+36(1-t)^2),\quad |1-y^{12}|\le
\min\bigl(1+|y|^{12},\,73(1-t)\max(1,|y|^{12})\bigr),\quad |y'(t)|<7 .
$$
第二条来自几何求和与 $12|1-y|\le 12\sqrt{37}(1-t)<73(1-t)$。

对所有 $0<x\le1$，还有
$$
\frac{|y-\omega x|^2}{x^2}\ge \min\left((1+t)^2,\,1+\frac{469}{50}v+36v^2\right).
$$
确实，$|y|^2\ge\operatorname{Re}(y\bar\omega)$，所以 $1+|y|^2u^2-2u\operatorname{Re}(y\bar\omega)$ 在 $u=1/x\ge1$ 处以 $u=1$ 最小。对于 $\arg\omega=\pi/3$，当 $t\le1/2$ 时 $\operatorname{Re}(y\bar\omega)=t/2-3\sqrt3 v\le0$，当 $t\ge1/2$ 时则至多 $t^2$。在 $x=1$ 处，角度 $\pi/3$ 给出 $|y-\omega|^2=1+(6\sqrt3-1)v+36v^2$，且角度 $\pi/2,2\pi/3$ 给出更大的距离。这里 $6\sqrt3-1>469/50$。对于 $\omega=-1$ 的实路径，距离平方正好是 $(1+t)^2$。

在每个小区间 $[t_i,t_{i+1}]$，令
$$
M_i=t_{i+1}^2(1+36(1-t_i)^2),\quad
N_i=\min(1+M_i^6,73(1-t_i)\max(1,M_i^6)),\quad
C_i=\min\left((1+t_i)^2,\,1+\frac{469}{50}v_i+36v_i^2\right),\quad
v_i=\min(t_i(1-t_i),t_{i+1}(1-t_{i+1})).
$$
均匀取 $t_i=i/9600$。以下为只含有理数的有限证书
$$
2^{51}\,M_i^{e_i}N_i^{13}< C_i^{600}
\qquad(0\le i<9600),\qquad
e_i=\begin{cases}5,&M_i<1,\\6,&M_i\ge1.\end{cases}
$$
[核验脚本](../checks/zeta7-euler-multiphase-contour-check.py)逐项用整数和有理数比较幂。未移位的积分里三个指数分别来自 $(12a-1)/(2d)\to1/200$、$(m-1)/d\to 13/1200$ 与 $(d+1)/(2d)\to1/2$。由于区间数固定，取到 $O(1)$ 的指数偏差仅引入一个固定因子。积分于是满足
$$
\sup_{0<x\le1}\lvert S_{\omega,B}(x)\rvert
\le\exp\!\left[-\left(\frac{51\log2}{1200}-\frac1{300}+o(1)\right)d\right].
$$

## 移位、逆截取和实余项

因 $1,\ldots,h$ 都是 $B$ 的根，且 $\omega^{12}=1$，精确恒等式为
$$
S_{\omega,Q}(x)=x^{-h}(1-x^{12})^rS_{\omega,B}(x).
$$
路径上另有 $|y-\omega x|\ge(\sqrt3/2)|y|>(4/5)|y|$。对非实分支，这是因为 $y$ 与射线 $\omega\mathbb R_+$ 的夹角至少为 $\pi/3$，且夹角超过 $\pi/2$ 时最近点在原点。对 $\omega=-1$ 的实路径，直接有 $|y+x|\ge|y|$。因此取 $k=h+1$，可以把 $x^{-k}$ 一并放进积分估计。在第 $i$ 个区间上，
$$
x^{-k}\left|\frac{-\omega x}{y-\omega x}\right|^{d+1}
\le (5/4)^k |y|^{-k}C_i^{-(d+1-k)/2}
\le (5/2)^k |y|^{-k}C_i^{-(d+1)/2}.
$$
第二步使用 $C_i\le 4$。乘上原被积函数的其他因子后，$|y|^2$ 的指数变成 $(12a-1-k)/2$。每单位 $d$ 的该指数严格在 $5/1200$ 和 $6/1200$ 之间。因此使用同一份区间证书和 $e_i$ 的两种取法，即得
$$
|S_{\omega,Q}(x)|\le
x\exp\!\left[-\left(\frac{51\log2}{1200}-\frac1{300}
-\frac{12}{12500}\log(5/2)+o(1)\right)d\right].
$$
括号内的极限严格大于 $25/1000$。脚本用有理数指数级数验证比较所用的 $\log2>69/100$ 与 $\log(5/2)<1$。

最后，上一份构造已界定 $J$ 的前七个系数只增长为 $\log d$ 的固定幂。Mellin 积分中通过分部积分将 $J(x\partial_x)$ 移到对数权重上。端点 $x=1$ 的边界项由 $(1-x^{12})^r$ 消失，零端点由生成函数在原点的消失阶控制。保留的 $x$ 因子使余下的对数矩可直接积分。严格的指数裕量吸收固定系数与多对数因子，得所述实误差上界。

## 同一估计允许改动移位系数

保留 $B,r,h$，取 $Q_c(s)=\sum_{i=0}^r c_i B(s+12i)$，$c_0=1$。若 $C\ge1$ 且 $|c_i|\le\binom ri C$，则
$$
|S_{\omega,Q_c}(x)|\le 2^rC\,x^{-h}|S_{\omega,B}(x)|.
$$
此界直接对生成函数逐项移位得到。各移位中心 $k=12i>0$ 处，$|B'(k)|\le[k\binom hk]^{-1}$，较高的前几阶系数只增加距离倒数和的固定幂。由于 $\binom h{12i}\ge\binom ri$，$Q_c$ 的前六个非常数系数为 $O(C(\log d)^6)$，而 $[1/Q_c]_{\le6}$ 的各系数为 $O(C^6(\log d)^{36})$。

因此，在该范围改动系数，前述实估计最多增加 $2^r C^7$ 和一个多对数因子。分部积分的边界项在 $x=1$ 也由初始六次对数权重消失，因为所移的导数阶数至多六。特别是 $C=\binom{h+T}{T}$、$T=\lfloor r/2\rfloor$ 时，二项式上界给出
$$
\log(2^r C^7)\le r\log2+7T(1+\log((h+T)/T))<0.0015d
$$
对充分大的 $d$ 成立。这样得到的余项仍满足 $|L_c|\le e^{-0.023d}$。该结论只用移位系数的大小，因此可以在其范围内另外选择满足分母条件的系数。
