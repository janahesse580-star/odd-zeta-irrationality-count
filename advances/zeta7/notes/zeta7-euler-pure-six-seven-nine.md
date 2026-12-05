# 七至九块 Euler 分母与零余数类的线性矩

沿用[独立保护素数](zeta7-euler-pure-six-separated-prime.md)的 $d=2p_*-1$ 及 $3d/8$ 删根阈值。令 $D$ 为恢复保护根对后留下的删根集，$K=[1,d]\setminus D$，
$$
B(s)=\prod_{j\in K}(1-s/j),\qquad C(y)=(1-y)^rP(y)=\sum_{k=0}^{R}c_k y^k,\qquad R<3d/8,\quad P(0)=1.
$$
以 $\omega^2-\omega+1=0$ 记六次相位。用 $Q(s)=\sum_k c_k\omega^k B(s+k)$、$J=[1/Q]_{\le6}$ 和
$$
A=-\operatorname{Tr}\mathcal T_\omega((QJ-1)/s^7)
$$
记原有理头。$\mathcal T_\omega$ 从 $s=1$ 求带相位 Abel 和，且 $Q(0)=1$。

在七至九块，亦即 $d/10<q<d/7$ 的三个分段内，有理头的分母深度至多 **28**。九块下端 $d/10<q\le5d/48$ 自动至多 **21**。其余分段各有一个固定比例子区间，在同样的高位系数上每素数只花一个模 $q$ 的位，可使深度至多 21。以下也给出零余数类的精确线性矩公式，其行数与局部根型数无关。

## 通用压缩公式

设 $q>3,\ q^2>d$，令 $\nu=\lfloor d/q\rfloor$ 并假定 $q,2q,\ldots,\nu q$ 保留。对 $1\le t<q$ 记
$$
I_t=\{i\ge0:t+iq\le d,\ t+iq\in K\},\qquad P_t(z)=\prod_{i\in I_t}(z-i),\qquad
h_t=\nu-|I_t|.
$$
令 $h=\max(0,\max_t h_t)$、$w=\omega^q$、$\Delta_w F(z)=F(z)-wF(z+1)$。任取 $1\le e\le\lfloor r/q\rfloor$，定义
$$
u=R-eq,\qquad \kappa=\max\bigl(0,\max_t(h_t-\mathbf1_{t>u})\bigr),\qquad
\sum_{v=0}^{u}a_v y^v=(1-y)^{r-eq}P(y).
$$
有 $\kappa\ge h-1$，且 $q^\kappa Q(qz)$ 整。若 $\kappa>0$，令 $f=q^\kappa Q(qz)\bmod q$，则
$$
\begin{split}
f(z)={}&
\sum_{\substack{h_t=\kappa,\ t\le u\\v=t+\ell q\le u}}
 \sigma_t a_v \omega^v\,\Delta_w^e P_t(z+\ell)\\
&-e\sum_{\substack{t>u,\ h_t=\kappa+1}}
\sigma_t\left(\sum_{v=0}^u a_v/(t-v)\right)\omega^t\Delta_w^{e-1} P_t(z),
\end{split}\tag{1}
$$
其中 $\sigma_t$ 是 $q^{h_t}B(t+qz)\bmod q=\sigma_tP_t(z)$ 的首项单位。

证明从 $(1-y)^q=1-y^q+qE(y)$ 出发，其中 $[y^j]E\equiv-1/j\pmod q$ 对 $1\le j<q$ 成立。展开 $e$ 次幂，有 $q^b(1-y^q)^{e-b}$ 的一项，每个基移位 $v$ 至多为 $u+bq$。若 $t\le u$，最小 $b=0$。若 $t>u$，最小 $b=1$，而此时 $u<q$，$v=t$ 是唯一可能的基移位。更大的 $b$ 不进入 (1)。当同一个低余数有两个基移位时，第一和式保留其不同的 $\ell$。零余数本身整。

单位类用[Abel 层整除引理](zeta7-euler-pure-six-unit-abel.md)，乘 $q^{h-e}$ 后 $Q(s)s^{-j}$ 的局部 Abel 值为整。这里只用该引理中 $s=b+qz$、$1\le b<q$ 的情形。其理由是每个 $q^b\Delta_w^{e-b}$ 在差分移到单位类的权 $s^{-j}$ 上时总带至少 $e$ 层，边界项是保留根。物理变量 $s^i$ 的逆系数深度至多 $i(\kappa+1)$，所以单位类不进入 $q^{7(\kappa+1)}A\bmod q$，因为 $h-e\le\kappa$。零余数给出
$$
q^{7(\kappa+1)}A\equiv
-\operatorname{Tr}\bigl(([z]f)^6\mathcal T_w(f/z)\bigr)\pmod q .
\tag{2}
$$
因此深度至多 $7(\kappa+1)$。若 (1) 被消去，则深度至多 $7\kappa$，这里单位类以 $\kappa-1$ 作新的逆截取界。

当 $P_t(0)=\cdots=P_t(e)=0$，式 (2) 还可使用
$$
\mathcal T_w(\Delta_w^e P_t(z)/z)
 =(-1)^e e!\,\mathcal T_w\!\left(P_t(z)/\prod_{j=0}^e(z-j)\right)
 -\sum_{j=1}^e(-1)^j\binom ej w^j P'_t(j).
\tag{3}
$$
对第 $j$ 个移位，从新下标 $n=j+1$ 延伸到 $n=1$。$1\le n<j$ 的补项在根处为零，但 $n=j$ 处约去 $n-j$ 后的值为 $P'_t(j)$。随后用 $\sum_{j=0}^e(-1)^j\binom ej/(z-j)=(-1)^e e!/\prod_{j=0}^e(z-j)$。右边是多项式的 Abel 值与有限边界项。

## 七、八、九块的有限分类

七、八块用 $e=2$，九块用 $e=3$，并假定相应 $r\ge eq$。可按 $x=q/d$、$y=t/d$ 把根位置化为 $y+ix$。当以下四项之一成立，存在的位置 $i$ 必保留：
$$
y+ix\le3/8,\qquad t+iq\equiv0\pmod3,\qquad
t+iq\equiv0\pmod4,\qquad (t+iq)\text{ 为偶数且 }y+ix\le3/4 .
$$
位置存在当且仅当 $y+ix\le1$。令 $\rho\equiv t/q\pmod{12}$。奇偶、模三和模四只取决于 $\rho+i$。在 $1/(\nu+1)<x<1/\nu,\ 0<y<x$ 内，用 $y+ix=3/8,3/4,1$ 比较顺序。精确分类只需七块 7、八块 7、九块 31 个截面样本。具体地，取这些直线与 $y=0,x$ 的内部交点横坐标及相邻横坐标的中点。在每一横坐标取内部交线及相邻交线的中点。顺序和每个等号在其对应单元内不变。核验器对每个样本遍历十二个 $\rho$。

每段都得到 $h_t\le3$。若 $t\le R-eq$ 且 $h_t=3$，则 $t>d-\nu q$，没有第二个基移位 $t+q\le R-eq$，且根型恰在下表内。所列根型用上面的强制保留条件得到。实际删根恢复只会增加保留根，在达到 $h_t=3$ 时实际根型必等于该强制集。

| $\nu$ | $I_t$ | $\rho\bmod6$ | 要求为素数的三个表达式 |
| --- | --- | --- | --- |
| 7 | $0,1,2,4$ | 2 | $t+3q,t+5q,(t+6q)/2$ |
| 8 | $0,1,2,3,5$ | 1 | $t+4q,t+6q,(t+7q)/2$ |
| 8 | $0,1,2,4,5$ | 4 | $t+3q,(t+6q)/2,t+7q$ |
| 8 | $0,1,2,4,7$ | 2 | $t+3q,t+5q,(t+6q)/2$ |
| 9 | $0,1,2,3,4,6$ | 0 | $t+5q,t+7q,(t+8q)/2$ |
| 9 | $0,1,2,3,5,6$ | 3 | $t+4q,(t+7q)/2,t+8q$ |
| 9 | $0,1,2,3,5,8$ | 1 | $t+4q,t+6q,(t+7q)/2$ |

因此 $q^3Q(qz)\bmod q$ 分别只有一、三、三个形状 $w^\rho\Delta_w^eP_t$。九块若 $q\le5d/48$，则 $R-3q<d-9q$，没有可贡献类，自动有深度 21。七块若记其唯一坐标为 $Y=\sum_t\sigma_ta_t$，式 (3) 给出 $[z]f=(14-4w)Y$、$\mathcal T_w(f/z)=(-4+2w)Y$，所以
$$
q^{28}A\equiv-15686784\, Y^7\pmod q .
\tag{4}
$$

## 高位首位修复

沿用高位段 $L,\ldots,L+H-1$，$H\ge|D|$，变化为 $p_*^2$ 的倍数。取 $L/d\to.0415,\ R/d\to3/8,\ r/d\to.3335$。在下列 $x$ 子区间内，$u-L<q$ 且 $r\ge eq$。高位 Cauchy 分子插值随 $t\in[L,u]$ 的不同节点独立指定 $a_t$，与[五、六块](zeta7-euler-pure-six-five-six.md)相同。每个上表形状只需一个活动节点。表中给出 $y$ 可取窗口的两端，选中点附近的固定正比例宽度。不同 $x$ 可用有限个固定小矩形覆盖。

| 区间 | $y$ 下界 | $y$ 上界 |
| --- | --- | --- |
| $[.126,.142]$ | $\max(.0415,1-7x,1/2-3x,3/4-6x)$ | $3/8-2x$ |
| $[.112,.124]$ | $\max(.0415,1-8x,3/4-6x,3/8-3x)$ | $x$ |
| $[.106,.110]$ | $\max(.0415,1-9x,3/4-7x)$ | $3/8-3x$ |

每种形状同时满足表中三个素数条件。这里的存在性指子区间中除 $o(d/\log d)$ 个素数以外的每个目标 $q$。证明用定理 1.6 的有限复杂度素数线性形式估计，对 $\Lambda(q)$ 加权的三形式纤维作一阶和二阶矩。二阶矩引入独立 $t'$。模奇素数时，以 $t/q$ 归一化后三个素数条件各禁一个类，模三总共只禁两个类。对模二先写 $t=2a+\epsilon,q=2b+1$，恰好一个半值表达式要求避开一个 $a$ 类。局部乘积正且二阶矩在固定单位 $q$ 时分解，一、二阶矩相减得到 $o(d^3)$ 的加权方差。去掉真素数幂后即得所需结论。[Tao–Teräväinen，定理 1.6](https://content.ems.press/assets/public/full-texts/serials/jems/27/4/13625437/online/10.4171-jems-1404.pdf)

七块各删除位置均大于 $p_*$。八、九块的个别根型首个删除位置 $B=t+iq$ 可能低于 $p_*$，该位置若恢复必要求 $(B+p_*)/2$ 也是素数。任取固定的一组素数 $\ell>3$，受恢复威胁的三素数元组均须满足 $B+p_*\not\equiv0\pmod\ell$。在已容许的 $(q,t)\bmod\ell$ 中，$t/q=-i$ 本来不能取。随着单位 $q$ 变化，$B=-p_*\bmod\ell$ 恰遍历 $t/q\ne-i$ 的类，所以威胁条件将第一矩局部因子乘 $1-1/(\ell-1)$。先固定这些辅助素数并使用有限型定理，再让它们的数目增加，乘积趋零。因此受威胁元组的总加权质量为 $o(d^2)$。由 Markov 不等式再除去 $o(d/\log d)$ 个目标 $q$，保留下来的窗口仍有节点。固定辅助素数时只有有限个 $p_*$ 剩余类，误差对此一致。其他删除位置都高于 $p_*$。

三段总宽 $.032d$。相对于同一移位参数，在这些区间首位修复降低充分分母预算 $(.224+o(1))d$，新增系数高度对数至多 $(.032+o(1))d$。九块下端另有 $7(5/48-1/10)d+o(d)=7d/240+o(d)$ 的自动改进。把这批模数加进其他修复段后，仍须核对同一高位长度与实轴余量。

## 零余数类只依赖六个系数和七个线性矩

这个恒等式不要求 $q^2>d$，也适用于更深的零类。取 $u_0=q^a$、$w_0=\omega^{u_0}$，记 $F(z)=Q(u_0 z)=\sum b_j z^j$，$V(z)=[1/F(z)]_{\le6}=\sum_{i=0}^6 v_i z^i$。对 $0\le i\le6$ 定义线性矩
$$
M_i(F)=\mathcal T_{w_0}\!\left(\frac{F(z)-\sum_{j=0}^{6-i}b_j z^j}{z^{7-i}}\right).
$$
由于 $[FV]_{\le6}=1$，$s$ 为 $u_0$ 倍数的 Abel 贡献精确等于
$$
-u_0^{-7}\operatorname{Tr}\sum_{i=0}^6 v_i M_i(F).
\tag{5}
$$
每个矩都是多项式的 Abel 值，且 $v_i$ 只依赖前六个非恒定系数 $b_j$。如果 $\tau=\max(0,\max_{1\le j\le6}(-v_q(b_j)/j))$，有限逆展开给出 $v_q(v_i)\ge-\lfloor i\tau\rfloor$。取 $a=1$ 时，零类深度上界可写为 $7+\max_i(\lfloor i\tau\rfloor-v_q(M_i(F)))$。单位类仍用分层引理。如此可对目标矩施加少数线性同余，无须消去整个压缩多项式。举例而言，$\kappa\ge2$ 时仅消去 $q^\kappa b_1\bmod q$ 即使 $\tau\le\kappa-1$，保证深度至多 $7\kappa+1$。若同时使 $q^\kappa M_6(F)\bmod q$ 消失，深度即至多 $7\kappa$。这些是针对目标的局部整除条件，合并之后的渐近整数系数高度仍需证明。

[精确校验器](../checks/zeta7-euler-pure-six-seven-nine-check.py)包含 45 个有理几何截面、各形状的直接压缩多项式以及 (5) 的有限域恒等式。完整有理头验证七块 $q=41$、八块 $q=17,19,23$、九块 $q=53$ 的深度均从 28 降到 21。九块自动降阶例 $q=23,d=225$ 的实际深度为 14。八块 $q=97$ 同时核验全部三个形状，九块 $q=53,67,137$ 分别核验三个形状。另在八块 $q=97,d=793$ 只消去首个谱系数，同时保留三层压缩多项式，得到完整有理头的实际深度 22。
