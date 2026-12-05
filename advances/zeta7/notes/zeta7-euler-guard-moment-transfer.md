# Euler 微分保护的精确矩转移与统一整数化

设 $D\subset[1,d]$ 为删根集，$K=[1,d]\setminus D$，并令
$$
\Delta_D(s)=\prod_{a\in D}(1-s/a),\qquad B(s)=E_d(s)/\Delta_D(s),
\qquad E_d(s)=\prod_{j=1}^d(1-s/j).
$$
要求 $[1,N]\subset K$，取 $C_0(y)=(1-y)^mP(y)\in\mathbb Z[\omega][y]$，其中 $P(0)=1$、$\deg C_0\le N\le d$、$m\ge|D|$，$\omega^2-\omega+1=0$。以微分保护定义
$$
c_k=[y^k]C_0(y)\,\Delta_D(k),\qquad Q(s)=\sum_k c_k\omega^k B(s+k),
\quad J=[1/Q]_{\le6},\quad A=-\operatorname{Tr}\mathcal T_\omega((QJ-1)/s^7).
$$
记 $L_d=\operatorname{lcm}(1,\ldots,d)$。则有精确整数化
$$
\boxed{\quad L_d^7 A\in\mathbb Z.\quad}
\tag{1}
$$
它适用于任意删根集及多项式种子，也适用于[两相位分配的微分保护](zeta7-euler-differential-guard.md)。它只使用各个线性 Abel 矩的有理恒等式。整数化的保守总指数仍高于实衰减，因而 (1) 尚不足以证明 $\zeta(7)$ 无理。

## 原坐标的逆截取

对任意有理素数 $q$，令 $e=\lfloor\log_q d\rfloor$，局部估值归一为 $v(q)=1$。每个移位有恒等式
$$
\Delta_D(k)B(k+s)=E_d(k+s)\prod_{a\in D}(1-s/(a-k))^{-1}.
\tag{2}
$$
因 $k$ 为保留根或零，所有 $a-k\ne0$，且其绝对值不超过 $d$。右侧每个倒数的第 $j$ 个系数深度至多 $je$。整值多项式 $E_d(k+s)$ 在 Newton 基中的同一深度界由 $\binom{s}{j}=(s/j)\prod_{a=1}^{j-1}(s/a-1)$ 给出。因此
$$
v(c_k B^{[j]}(k))\ge-je,qquad v([s^i]J)\ge-ie,
\tag{3}
$$
其中上标方括号表示 Hasse 导数。归一化 $Q(0)=1$ 用于第二式。

## 线性 Abel 矩的精确转移

定义 $M_\ell(Q)=\mathcal T_\omega((Q-\sum_{j<\ell}[s^j]Q\,s^j)/s^\ell)$。对移位 $k$，多项式
$$
H_{\ell,k}(n)=\frac{B(n)-\sum_{j<\ell}B^{[j]}(k)(n-k)^j}{(n-k)^\ell}
$$
经 Abel 变量平移，给出精确恒等式
$$
M_\ell(Q)=\mathcal T_\omega(H_\ell)-
\sum_{k=1}^{N} c_k\sum_{n=1}^{k}\omega^n H_{\ell,k}(n),
\qquad H_\ell(n)=\sum_{k=0}^N c_k H_{\ell,k}(n).
\tag{4}
$$
这是多项式 Abel 和的精确移位，边界项也是有限和。其余部分可写成
$$
H_\ell(n)=B(n)\sum_k\frac{c_k}{(n-k)^\ell}
-\sum_{k,j<\ell}\frac{c_k B^{[j]}(k)}{(n-k)^{\ell-j}}.
\tag{5}
$$
所有表面极点在等式中恰好消去。

记 $P(y)=\sum_a p_a y^a$。对每一项 $p_a$，在 $a,\ldots,a+m$ 上的有限差分消去 $(\Delta_D(k)-\Delta_D(n))/(n-k)$，因为它关于 $k$ 的次数严格小于 $m$。故
$$
\sum_k\frac{c_k}{n-k}=\Delta_D(n)\sum_a p_a R_{a,m}(n),
\qquad R_{a,m}(n)=\frac{(-1)^m m!}{\prod_{k=a}^{a+m}(n-k)}.
\tag{6}
$$
对 (6) 取 $\ell-1$ 阶 Hasse 导数并乘 $(-1)^{\ell-1}B(n)$，得到 (5) 的第一项。每一项是 $p_aE_d(n)R_{a,m}(n)$ 乘至多 $\ell-1$ 个形如 $(n-b)^{-1}$ 的因子，$0\le b\le d$。这来自 $\Delta_D^{[j]}/\Delta_D$ 的基本对称多项式与 $R_{a,m}^{[j]}/R_{a,m}$ 的完全齐次对称多项式。

## 每个矩的局部深度恰按分母次数估计

代入 $n=t+q^e z$。用 Gauss 估值，即多项式系数最小估值，推广到有理函数时减去分母估值。所有 $(n-b)^{-1}$ 的 Gauss 深度至多为 $e$。还可精确地给出 $E_d(n) R_{a,m}(n)$ 的 Gauss 深度至多为 $e$。

当 $a\ge1$，消掉 $a,\ldots,a+m$ 的根后，留下 $m!/d!$ 乘其余根的乘积。对每个 $Q=q^j\le q^e$，完整区间中与 $t$ 同余的根至少有 $\lfloor d/Q\rfloor$ 个，被消掉的长 $m+1$ 段至多有 $\lfloor m/Q\rfloor+1$ 个。扣除阶乘分母后，每一层的亏损至多一。当 $a=0$，消掉 $1,\ldots,m$ 后，还留有 $1/n$。若 $t\not\equiv0\pmod Q$，此项不增加该层亏损。若 $t\equiv0\pmod Q$，剩余整数根恰有 $\lfloor d/Q\rfloor-\lfloor m/Q\rfloor$ 个，与阶乘分母完全抵消，该层只需承担 $1/n$。因此每层亦至多亏一。

将此界加入 (5)，第一项各分式的 Gauss 深度至多 $\ell e$，第二项由 (3) 同样至多 $\ell e$。因为整个 $H_\ell$ 是多项式，相同 Gauss 界适用于其系数在每个模 $q^e$ 的类上缩放后的值。故 $q^{\ell e}H_\ell$ 局部整值。Abel 泛函对局部整值多项式保持整性，因为 Newton 基的 Abel 值只含单位分母 $1-\omega$。在 (4) 的有限边界中，$n<k$ 时 $B(n)=0$，各导数项由 (3) 给出至多 $\ell e$；在 $n=k$ 时，值就是 $c_kB^{[\ell]}(k)$，也是同一界。因此
$$
v(M_\ell(Q))\ge-\ell e .
\tag{7}
$$
将 $\ell=7-i$ 与 $[s^i]J$ 配对，(3) 和 (7) 给出每一项总深度至多 $7e$。取迹即证 (1)。该估计避免了逐点最大亏损 $h_q$，并适用于 $q$ 远小于 $d$ 的范围。

## 末矩甚至不依赖删根位置

在 $P=1,m=N$ 时，令 $G_{N,d}(n)=\prod_{j=N+1}^d(1-n/j)$。由 (5)–(6) 在 $\ell=1$ 时直接得到
$$
M_1(Q)=\mathcal T_\omega((G_{N,d}(n)-1)/n)-Q'(0)+B'(0).
$$
又由 (2)，$Q'(0)-B'(0)=\sum_{k=1}^N\omega^k\binom Nk/(k\binom dk)$，不依赖删根。因此微分保护精确保持 $M_1$，其值与完整根多项式 $E_d$ 施加相同的未保护移位时一致。

这一精确等式有更广的版本。若换成任意具有相同 $(1-y)^m$ 因子和次数限制的种子 $C_0$，则 (6) 中的右侧消去 $\Delta_D$ 后仍与完整根构造相同，且有限边界只出现 $\Delta_D(k)B'(k)=E_d'(k)$。故 $M_1$ 对所有这些种子都保持。较高矩只使用至多六次的局部倒数对称多项式，(7) 已给出其统一深度界。

## 外段同时多一个保留位置时的改进

在分离保护构造中，允许删根阈值取固定比例 $\sigma d$，并取 $N/d\to\rho\le\sigma$。对 $q>\sigma d$ 且无恢复倍数的素数，置 $g=\lfloor d/q\rfloor$。这时 $B$ 的系数整，$q^gQ$ 的系数整，所以每个线性矩的深度至多 $\min(g,\ell)$，其中 $\ell$ 的界来自 (7)。所有 $k\le N$ 的完整余数类中，至少有 $m_q=1+\lfloor(d-N)/q\rfloor$ 个位置。当 $m_q=g+1$，保护因子结合 $B$ 的保留因子给出
$$
-v_q([s^j]Q)\le\min(g,j-1)\qquad(j\ge1).
$$
因为 $\Delta_D(k)$ 与 $B(k+s)$ 从同一完备余数类分别取得删根与保留根的 $q$ 因子。取 $s^j$ 至多消掉其中 $j$ 个保留因子。这里 $k=0$ 的项已系数整，单独计入即可。

因此第 $i>0$ 个逆截取系数的深度至多 $i-\lceil i/(g+1)\rceil$。对逆截取中的每个分拆 $i=\sum j$，其深度的损失至少为 $\sum\max(1,j-g)\ge\lceil i/(g+1)\rceil$。将这与线性矩配对，得到实际头在 $m_q=g+1$ 时的界
$$
\max_{0\le i\le6}\left(i-\left\lceil\frac{i}{g+1}\right\rceil+\min(g,7-i)\right).
$$
当 $g=1,2,3,4,5,6$，该界依次为 $4,5,6,6,6,6$。满足相应几何条件的区间是
$$
\max(\sigma,1/(g+1))<q/d<(1-\rho)/g.
$$
这些更低的界只用位置计数及相同 Abel 矩恒等式，无需独立修复位。少量外素数有恢复倍数时使用 (1)，其对数质量为 $o(d)$。

## 同一充分预算的参数优化

取 $\sigma=\rho\le1/7$ 并在第二相位分配 $s/d\to\tau\in[0,\rho]$ 的次数。以上外段改进与 $q>d-s$ 的末窗降层不相交。相对于默认七层预算，前者共节约 $(85/42-(99/20)\rho)d$，后者另节约 $\tau d$。所以同一有理头的充分对数分母常数为
$$
\mathcal B(\rho,\tau)=\frac{209}{42}+\frac{99}{20}\rho-\tau.
$$
实衰减由 $\kappa(\rho,\tau)=-\log\max_x\mathcal R(x)^{1-\rho}\mathcal S(x)^{\rho-\tau}$ 给出。若阈值取 $\sigma>\rho$，实包络的这个估计不变，而外段各改善窗只能缩小。 [微分保护的实轴与扭转估计](zeta7-euler-differential-guard.md)

可精确求出这一充分预算本身的最小差额。对 $\rho\le1/7$，无论 $\tau$ 取何值，实轴最大点在 $x>.7$，因为在 $.7$ 处对数导数仍为正。函数 $\log\mathcal R$ 严格凹，见其导数 $(2-x)/(2x(1-x+x^2))$ 严格递减。$\log\mathcal S$ 同理。这保证最大点唯一。在 $x>.7$，$-\log\mathcal S(x)>1$，所以增加 $\tau$ 的实衰减损失超过分母节约。最优分配为 $\tau=0$。此时 $\kappa'(\rho,0)=\log(x/(1-x))$，故最优点满足
$$
x_*=(1+e^{-99/20})^{-1},\qquad
\rho_*=(1-x_*)-\frac{x_*(1-x_*)(2x_*-1)}{2(1-x_*+x_*^2)} .
$$
最小充分差额为 $209/42+\log\mathcal R(x_*)$，约为 $4.97264$。当 $1/7\le\rho\le1/2$ 时，仅第一条外窗的缩短就使节约函数以至少斜率 3 下降。再用 $x=1/2$ 得 $\kappa\le(1-\tau)\log3/2$，以及 $\tau\le\rho$，可得差额至少为
$$
7-S(1/7)-\tfrac12\log3+3(\rho-1/7)-(1-\tfrac12\log3)\rho,
$$
其中 $S(1/7)=85/42-(99/20)/7$。这个下界在 $\rho=1/7$ 已大于 5。若 $\rho>1/2$，这些外窗均空，差额至少为 6。这里优化的是明确列出的充分界，不能据此排除实际分母的额外约分。

一个有理选参是 $\rho=\sigma=1/280$、$\tau=0$。它给出充分分母常数 $83897/16800<4.994$，实衰减指数大于 $.021$。 [精确核验脚本](../checks/zeta7-euler-guard-moment-transfer-check.py)还核验了 28 个完整次数的线性矩、4 个第一矩的精确转移，以及一个从 70 层降至 14 层的具体素数实例。

## 外段多一个位置时的普适实际首位

设 $q>N$、$q^2>d$，所有 $q$ 倍数均已删，并且上述 $m_q=g+1$。在这些素数处，(7) 还可求出完整最高层，且与删根细节和种子 $P$ 均无关。记 $w=\omega^q$、$E_g(z)=\prod_{j=1}^g(1-z/j)$。则
$$
q^\ell M_\ell(Q)\equiv \mathcal T_{w}\left((-1)^{\ell-1}\left(\frac{E_g(z)-1}{z}\right)^{[\ell-1]}\right)\pmod q .
\tag{8}
$$

证明沿用 (4)–(6)。对于非零余数 $t$，在 $n=t+qz$ 上，$E_d(n)R_{a,m}(n)$ 的 Gauss 估值非负。因为每个被消掉的正位置最多在其余数类消掉一项，且这些类在完整区间都有额外一个位置。若有分母 $n$，它在 $t\ne0$ 为单位。因此 (5) 的第一项至多有 $\ell-1$ 层。第二项中，$k>0$ 的第 $j\ge1$ 个保护导数深度至多 $j-1$，也只给 $\ell-1$ 层。$k>0,j=0$ 为零，$k=0$ 处配上 $t\ne0$ 亦不贡献。有限移位边界的保护导数同样少一层。

在 $n=qz$ 时，$B(qz)\equiv1$。式 (6) 乘 $q$ 后，只有区间左端 $a=0$ 的项保有分母 $n$。故
$$
q\,\Delta_D(qz)\sum_a p_a R_{a,m}(qz)\equiv E_g(z)/z\pmod q.
$$
取关于 $z$ 的 $\ell-1$ 阶 Hasse 导数，等价于把原变量导数多乘 $q^{\ell-1}$。在 (5) 第二项中只有 $k=j=0$ 贡献 $1/z^\ell$，恰好扣掉 $1/z$ 的对应导数。因此得到 (8) 的多项式。Abel 按余数分组，只剩零类，带相位 $w$。

当 $i\ge1$，已有 $-v_q([s^i]J)\le i-1$，故 $q^7 A\bmod q$ 只来自 (8) 的 $\ell=7$ 项。特别地，$g=7$ 时 (8) 中的多项式恰为常数 $-1/7!$。因为 $\operatorname{Tr}\mathcal T_w(1)=-1$，有
$$
q^7 A\equiv-1/7!\pmod q\qquad(g=7,\ m_q=8).
$$
在 $\sigma=\rho=1/280$ 的优化选参，区间 $1/8<q/d<(1-\rho)/7$ 因此实际具有七层分母，只有稀疏恢复的例外。单这一个区间即给出实际分母下界 $(1/8-\rho+o(1))d$，超过本构造现有的实轴指数估计。这一结论不需要外段不完全二项式和的非零密度猜测。

对 $g=7,\ldots,30$，脚本以有理数核验了 (8) 的 $\ell=7$ 迹常数全部非零。每个固定 $g$ 因而只需排除有限个整除分子或分母的素数。对于 $\sigma=\rho$，将这些区间累加，给出实际分母下界
$$
\liminf_{d\to\infty}\frac{\log\operatorname{den}(A)}d
\ge 7\sum_{g=7}^{30}\left(\frac{1-\rho}{g}-\frac1{g+1}\right)_+ .
$$
在 $\rho=1/280$ 时，右式为 $2124375164848103/2888071057872000>.7355$。更一般地，在 $0<\rho=\sigma\le3/50$ 时，右式至少为 $679/3432>.1978$。而用 $x=.9$ 代入同一实轴包络，对该参数范围及任意扭转次数比例 $\tau$ 可得 $\kappa(\rho,\tau)\le(47\log(91/81)+3\log91)/100<.191$。因此这个小支撑区域连实际分母的下界也已超过本方法给出的实衰减指数。要跨过这道障碍，需要新的实轴估计或改变算术构造。脚本另在三个有限构造上逐项核验了 (8) 的 21 个完整数域余式。
