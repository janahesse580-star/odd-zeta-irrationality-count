# 让各阶有理探针都保留阶乘衰减

设 $N_s$ 为 $\zeta(3),\zeta(5),\ldots,\zeta(s)$ 中无理值的个数。使用完整半格反链的轨道矩，并让连续新极点上的各阶有理测试都保留最高幂阶乘商，可得
$$
 \boxed{\displaystyle\liminf_{\substack{s\to\infty\\s\text{ 为奇数}}}
 \frac{N_s(\log s)^{1/3}}{s^{2/3}}\ge\frac{677236}{1953125}=0.346744832.}
$$
核心改动是测试乘子的选法。 [完整半格反链](odd-zeta-count-full-antichain.md) · [双侧有理测试](odd-zeta-count-rational-tests.md)

## 改造有理测试

令 $U_m(t)=m!/(t)_{m+1}$。对 $1\le j\le H$、$1\le a\le s$，定义
$$
 Q_{j,a}(t)=(t+n+j)^{s-a}\left(\frac{U_{n+j}(t)}{U_n(t)}\right)^{s}.
$$
用 $Q_{j,a}(t)+Q_{j,a}(-n-t)$ 测试正尾。单侧函数在最新极点 $-n-j$ 的阶数正好为 $a$，先前极点阶数至多 $s$，且在无穷远为真分式。因此按最新极点和极点阶数逐一消去，可以张成所有 $(t+n+j)^{-a}$ 的单侧测试空间。原偶测度的柯西变换为奇函数，故非零性条件仍为 $2s(H-k)>d$，其中 $k$ 为分子张成维数，$d$ 为移位余子式给出的次数上界。

乘上 $U_n(t)^s$ 后，正侧核就是 $U_{n+j}(t)^s$ 乘上整数多项式。反侧核相应为 $[-U_{n+j}(-n-t)]^s$ 乘上整数多项式。两侧各自的极点跨度为 $n+j$，额外多项式在整数点的全部 Taylor 系数整。因此原有两侧分别处理的 Laurent 系数和有限 Hurwitz 头整数化，适用于各自的 $d_{n+j}^s$，其中 $d_m=\operatorname{lcm}(1,\ldots,m)$。当 $H<L$ 时，所有有限头仍落在已置零的相位上。配对后偶数阶消失，奇数阶仍由原逐点消元处理。于是每个测试乘 $A_0d_{n+j}^s$ 后是整数，$A_0$ 为剩余有理 ζ 值的固定公分母。 [有限头和消元的详细证明](odd-zeta-count-rational-tests.md)

## 每一项分别计入清分母和衰减

设 $L/n\to\tau$、$H/n\to\xi<\tau$。对于 $t>L$，正侧整个测试乘子的绝对值是
$$
 \frac{\prod_{v=1}^j(n+v)^s}{(t+n+j)^a\prod_{v<j}(t+n+v)^s}.
$$
反侧只需将分母换成 $(t-j)^a\prod_{v<j}(t-v)^s$。两者皆随 $t$ 递减，所以可在 $L$ 处取上界。两侧均可用
$$
 O_s(n^{s-1})\prod_{v=1}^j\left(\frac{n+v}{L-v}\right)^s
$$
控制。额外的多项式因子在固定 $s$ 后令 $n\to\infty$ 的归一化指数中消失，而且整个探针的截断上界已从无限尾和中取出，故余下的原核远尾可继续按先前方法求和。

对固定 $s$，令 $n\to\infty$。以 $h=j/n$ 记归一化探针下标，$\log d_{n+j}/n$ 的极限是 $1+h$，对 $h\in[0,\xi]$ 一致成立。探针乘积的归一化对数是下列积分，对同一范围也一致成立：
$$
 \int_0^h\log\frac{1+v}{\tau-v}\,dv.
$$
两项合并后，相比基准清分母指数 1 的额外费用是
$$
 G_\tau(h)=h+(1+h)\log(1+h)+(\tau-h)\log(\tau-h)-\tau\log\tau.
$$
因为 $G_\tau(0)=0$ 且 $G_\tau''(h)=(1+h)^{-1}+(\tau-h)^{-1}>0$，全部探针的统一额外费用上界为 $\max(0,G_\tau(\xi))$。取 $\tau=917/100$、$\xi=751/200$ 时，$G_\tau(\xi)<0$。于是这一整段探针的额外费用没有正的领先项。

## 同阶计数判据

记完整反链给出的欧拉矩为 $K_*$、$z_+$ 和 $W_-$。保留原先的 $c=13/125$ 和 $\alpha=14/25$，它们满足失活轨道的自适应秩条件。令 $A=1+2\tau$，并取 $B=\lfloor\beta(s^2/\log s)^{1/3}\rfloor$、$\eta=Es/B^2$，其中 $\beta=133/125$、$E=1481/1000$。精确核验的充分条件为
$$
 AEz_+<2\xi,\qquad
 I(\tau)-1-\max(0,G_\tau(\xi))-
 \frac A2\left(\frac{z_+}{(1-\alpha)K_*}-\frac{W_-}{z_+}\right)
 \frac{2\beta^3}{3E}>0 .
$$
选取 $n$ 为 200 的倍数，令 $H=\lfloor\xi n\rfloor$。有理区间核验给出次数率小于 $7.504$、高度率小于 $2.264$，实指数的负余量大于 $.004$。由此有一个整数化测试非零且其绝对值趋零，得到同阶下界常数 $\alpha K_*\beta$。 [精确参数核验](../checks/odd-zeta-count-full-decay-check.py)
