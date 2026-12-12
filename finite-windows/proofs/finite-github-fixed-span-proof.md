# 固定跨度探针的有限判据

沿用全非整数网格、偶分子与带导数 Casoratian 构造。设窗口首尾奇数为 $A,B$，$r=A-2$、$\ell=r-1$、$X=B/r$、$S=B-\ell$。辅助分母为 $2,\ldots,K+1$，消元 $K-u$ 个指数。记 $Z=\sum_{d=2}^{K+1}\varphi(d)$，$w=1+2\tau$，每个约分相位的根带取 $|x|\le(\tau+1/2)n$，根重数取 $r$。取 $n/2,\tau n$ 均为整数。记 $f=wZ/2$、$m=(1+\eta)f$、$D_0=2m/u$。根方程数为 $rnf$，二项式分子次数除以 $rn$ 趋于 $D_0$，未知数个数除以 $rn$ 趋于 $m$。

## 有限相位损失

若分子张成维数为 $k$，令 $v=u-k$。令 $S_j=\sum_{2\le d\le (K+1)/(j+1)}\varphi(d)$，$P_v$ 为 $d>(K+1)/2$ 时最大的至多 $v$ 个 $\varphi(d)$ 之和。沿用上轮的失活相位上界

$$
L_v\le\min(Z,S_1+P_v,S_{\lfloor u/(v+1)\rfloor}+(K+1)v).
$$

下式可与之取较小者。若原分子恰有 $b\le v$ 个恒零，剩余列仍有消元秩 $K-u$。原分子和合并分子都为零的相位总数至多为全体欧拉函数值中最大 $b$ 个之和 $T_b^{\rm all}$。其余失活相位对应的原分子非零，其约分分母至多为 $(K+1)/2$。这些关联行模去活跃列上的消元行空间，秩至多 $h=v-b$。令 $j=\lfloor(u-b)/(h+1)\rfloor$。重数至多 $j$ 的一行与商空间基的组合之差至多支撑于 $(h+1)j\le u-b$ 项，所以必须在原空间内就消去。原行集的秩至多 $h$。取每行自己的活跃尺度列，得到单位三角子矩阵，说明行数也至多 $h$。以 $T_h^{\rm shared}$ 表示 $d\le(K+1)/2$ 时最大 $h$ 个欧拉函数值之和，得到

$$
L_v\le\max_{0\le b\le v}
\left[T_b^{\rm all}+\min\{S_1,S_{\lfloor(u-b)/(v-b+1)\rfloor}+T_{v-b}^{\rm shared}\}\right].
$$

代入 Casoratian 公因子次数界，所得差分系数次数上界 $d$ 满足 $\limsup d/(rn)\le d_0:=w\eta Z+\max_{0\le v<u}(wL_v-vD_0)$。 [公开稿的全分格秩论证](https://github.com/janahesse580-star/odd-zeta-irrationality-count/blob/64dee804c3f27615dc2bdd1edea9550d0beac0b7/advances/notes/odd-zeta-count-all-full-grids.md)

## 探针非零和实指数

令 $U_a(t)=a!/(t)_{a+1}$，$R(t)=U_n(t)^S$，$H=\lfloor\xi n\rfloor$。取 $0<\xi<\tau$。测试乘子为下式与其中心反射之和，其中 $1\le j\le H,\ 1\le a\le S$：

$$
Q_{j,a}(t)=
\frac{U_{n+1}(t+j-1)^S(t+j-1)^{a-1}(t+n+j)^{S-a}}{U_n(t)^S}.
$$

先乘核和原分子，再取 $\ell$ 阶除阶乘导数。配对的每侧极点跨度只有 $n+1$，所以乘 $C_0d_{n+1}^B$ 整数化。具体地，分式原 $i$ 阶 Laurent 系数乘 $d_{n+1}^{S-i}$ 即整，导数将极阶移至 $i+\ell$。有理头部中的异常极点距利用合并分子的 $r$ 重零，以其他极点的整主部替换，涉及点均位于 $[-n-H,H]$ 中。如果极点在取样起点右侧，有理头部为加回负下标的有限和，仍使用同一根带。配对奇性消去偶指标。留数和消去最小可能指标，点态消元照旧。

$Q_{j,a}$ 是真分式，在最新极点 $-n-j$ 恰有极阶 $a$，只有更早的同类极点，极阶至多 $S$。逐次消去主部得到每个指定极点上的全部测试。若探针全为零，则奇 Cauchy 变换在中心坐标点 $\pm(n/2+j)$ 至少有 $S$ 重零。因此 Casoratian 非零右端多项式继承至少 $2S(H-k)$ 个带重数的零点。其次数至多为 $d$，因为 Cauchy 变换沿竖直无穷远是 $O(1/|z|)$，差分系数次数至多为 $d$。这里 $D_0+2<X$ 保证原 Cauchy 变换的尾部可和。若 $2(X-1)\xi>d_0$，由于 $S/r\ge X-1$，至少有一个探针非零。 [公开稿的固定跨度探针](https://github.com/janahesse580-star/odd-zeta-irrationality-count/blob/64dee804c3f27615dc2bdd1edea9550d0beac0b7/advances/notes/odd-zeta-count-fixed-span.md)

设 $I(t)=(1+t)\log(1+t)-t\log t$。取 $\tau-\xi\ge1$。根带消掉 $t\le \tau n$，而 $t>\tau n$ 时在固定半径小圆上，每侧滑动核和附加多项式的乘积有界于 $C[(t-H-\delta)K_{n+1}(t-H-\delta)^S]^{-1}$，其中 $K_a(y)=(y+1)_a/a!$。这是因为反射后阶乘核也可写为正参数 $t-j$ 的核，附加因子度数 $S-1$ 与 $U_{n+1}$ 中的首因子合并仅剩一个逆幂。分子数值有界于 $C'L_n K_n(t+\delta)^{D/n+1}$。留下一份 $K_{n+1}^{-1}$ 与 $(t-H-\delta)^{-1}$ 得到可和的平方逆幂，其余比值对 $t$ 递减，因为 $S-1>D/n+1$ 且移到左边的 $K_{n+1}$ 的对数导数大于 $K_n(t+\delta)$ 的。用 Cauchy 公式估导数，并在 $t=\tau n$ 取上界。利用 $(S-1)/r=X-1$，只需使

$$
\limsup_n\frac{\log L_n}{rn}<H_0:=(X-1)I(\tau-\xi)-X-(D_0+1)I(\tau).
$$

## 高度的有理区间核验

视上一轮逐行上界，令 $a_d=D_0[I(\tau)+\log d+\sum_{p\mid d}\log p/(p-1)]+I(\tau)$。独立行集的各组行数除以 $rn$ 为 $\rho_d$，记 $\rho=\sum_d\rho_d$。清分母子式在分母素数处贡献至少 $\sum_d\rho_d^2\log d$ 的归一化对数赋值。对 $p>n$，平方剩余类的第 $a$ 阶根方程至多损失 $a$ 个 $p$ 因子，且每层至多占用 $u$ 个方向。一个有 $R_y$ 行的包的赋值至少 $\sum_{j\ge r}(R_y-ju)_+$。平方包数至多 $(p+1)/2$，故合计赋值至少 $\sum_{j\ge r}(R-ju(p+1)/2)_+$。对 $p>n$ 用素数定理求和并除以 $r^2n^2$，得到

$$
\frac1{r^2}\sum_{j\ge r}\frac{(r\rho-uj/2)_+^2}{uj}
\ge \Phi(\rho):=\int_1^\infty \frac{(\rho-ut/2)_+^2}{ut}\,dt .
$$

左端是递减被积函数的左端点和。两类素数不交。$\Phi(z)=z^2(\log(2z/u)-3/2)/u+z-u/8$ 对 $z\ge u/2$。在 $f$ 处取切线，令 $\lambda=\Phi'(f)$。Bombieri–Vaaler 界给出高度小于任意满足如下严格式的 $H'\le H_0$：

$$
-H'm+\lambda f-\Phi(f)
+\sum_{d=2}^{K+1}\max_{0\le y\le w\varphi(d)/2}
[(a_d+H'-\lambda)y-(\log d)y^2]<0.
$$

每个最大值以截断抛物线顶点取得。核验器对所有对数使用有理上下界，严格检验探针跨度、实衰减和高度不等式。这证明 $N(A,B)\ge K-u+1$。
