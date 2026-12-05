# 无扩张相位分母的六次与十次 Euler 形式

用六次和十次单位根，并让每个单位根选取自己的移位系数，可以在整数化上只保留 $\operatorname{lcm}(1,\dots,d)^7$，无需任何额外的相位素数幂。构造在 $d/2<p<69d/100$ 消去第七层，保留素数非零判别，且实余项满足 $|L|\le e^{-0.096d}$。与[五次和六次相位](zeta7-euler-phases-five-six.md)的充分预算相比，净减少超过 $0.085d+o(d)$。余下实际分母仍需进一步约分。

## 线性形式

令 $d\in100\mathbb N$，$r=31d/100$，$E_d(s)=\prod_{j=1}^d(1-s/j)$。对每个原始六次或十次单位根 $\omega$，定义
$$
Q_\omega(s)=\sum_{k=0}^r(-1)^k\binom rk\omega^k E_d(s+k),\qquad
J_\omega=[1/Q_\omega]_{\le6},\qquad U_\omega=(Q_\omega J_\omega-1)/s^7.
$$
因为 $E_d(0)=1$ 而 $E_d(k)=0$ 对 $1\le k\le r$，$Q_\omega(0)=1$。对多项式 $F$，记 $\mathcal T_\omega(F)$ 为 $\sum_{s\ge1}\omega^s F(s)$ 的 Abel 值。取
$$
A=-2\sum_{\omega\ {\rm primitive},\,\omega^6=1}\mathcal T_\omega(U_\omega)
+\sum_{\omega\ {\rm primitive},\,\omega^{10}=1}\mathcal T_\omega(U_\omega).
$$
各阶的项组成完整的 Galois 迹，所以 $A\in\mathbb Q$。六次、十次的 Ramanujan 权重分别给 $\theta_6=(1-2^{-6})(1-3^{-6})$、$\theta_{10}=(1-2^{-6})(1-5^{-6})$。因此线性形式为
$$
L=\Theta\zeta(7)-A,\qquad \Theta=2\theta_6-\theta_{10}=\frac{9940091}{10125000}>0.
$$

## 整数化与两个区间

在任一素数 $p$ 处令 $e=\lfloor\log_p d\rfloor$。所有 $Q_\omega$ 都是代数整值多项式，因 $E_d(s)$ 对整数 $s$ 整值，且移位系数为代数整数。$Q_\omega$ 的 Newton 系数因此是代数整数。对 $m\le d$，
$$
\binom{s}{m}=\frac{(-1)^{m-1}s}{m}\prod_{j=1}^{m-1}(1-s/j)\qquad (m>0),
$$
所以任意 $[s^j]Q_\omega$ 的 $p$ 阶至少为 $-je$。逆级数截取系数有同样的界。若一个整数 $s$ 的 $p$ 阶 $u<e$，则 $Q_\omega(s)$ 整值、$J_\omega(s)$ 的极点至多为 $6(e-u)$ 层，因而 $U_\omega(s)$ 的极点至多为 $6e+u\le7e$ 层。若 $u\ge e$，在缩放变量中 $Q_\omega(p^e z)$ 与 $J_\omega(p^e z)$ 均为 $p$ 整系数，积减一可直接除以 $z^7$。故 $p^{7e}U_\omega$ 为 $p$ 整值。

在 Newton 基 $\binom{s-1}{j}$ 上，Abel 泛函取值为 $(\omega/(1-\omega))^{j+1}$。六次和十次分圆多项式在一处的值都为一，故 $1-\omega$ 是代数单位。取有理迹后即可使用 $\operatorname{lcm}(1,\dots,d)^7$ 作统一整数化因子。

现取 $d=qp+b<p^2$，$p>r$ 且 $b\ge r$。在 $s=pz$ 处，未移位项给 $E_d(pz)\equiv E_q(z)\pmod p$。每个 $1\le k\le r\le b$ 的移位项在分子有 $q+1$ 个模 $p$ 根因子，分母只有 $q$ 个 $p$ 因子，故模 $p$ 为零。因此
$$
Q_\omega(pz)\equiv E_q(z)\pmod p
$$
对全部相位一致。在单位余类，整值性使 $p^7U_\omega$ 模 $p$ 为零，所以第七层只由紧缩多项式 $(E_q[1/E_q]_{\le6}-1)/z^7$ 决定。

当 $q=1$，紧缩多项式为常数 $-1$。六阶有两个相位，十阶有四个，混合权重 $2,-1$ 清除其迹。因此 $d/2<p<69d/100$ 全部清除第七层。若 $q=2$，利用原有单根插入递推，紧缩有理头为 $g_2$ 乘以 $E_1$ 的混合迹，$g_2=[z^6] E_2(z)^{-1}/2$。六阶的一对范数为一，十阶两对范数和为三，故 $E_1$ 的混合迹为 $-2$，第七层的固定余式为
$$
-2g_2=-127/64.
$$
因此对 $d/3<p<69d/200$ 的充分大素数，实际分母恰有七层。该带给出的分母下界率为 $49/600$。若 $\zeta(7)$ 为有理数，其分母与这条区间内的充分大素数互素，所以 $L\ne0$。

第七层消去的素数带质量为 $(19/100+o(1))d$。与五次和六次相位的充分预算相比，新构造损失部分第七层、第六层约分，但删除了次数率为 $1-43/4000+1/800$ 所对应的五进相位因子。用 $\log5>8/5$ 比较，净预算对数下降超过 $(0.085+o(1))d$。

## 实轴证书

设 $S_{\omega,Q}(x)=\sum_{s\ge1}(\omega x)^sQ(s)$，先在 $|x|<1$ 定义。由于 $1,\dots,r$ 都是 $E_d$ 的根，移位后没有前缀边界项，且系数中的 $\omega^k$ 恰消去移位的相位。故
$$
S_{\omega,Q_\omega}(x)=(-1)^r x^{-r}(1-x)^r S_{\omega,E_d}(x),\qquad
S_{\omega,E_d}(x)=-\left(\frac{-\omega x}{1-\omega x}\right)^{d+1}.
$$
六阶和十阶全部原始相位中，最大的 $2\operatorname{Re}\omega$ 为 $(1+\sqrt5)/2<81/50$。于是
$$
|S_{\omega,Q_\omega}(x)|\le
\frac{x}{|1-\omega x|}
\left(\frac{x^{69}(1-x)^{31}}{(1-(81/50)x+x^2)^{50}}\right)^{d/100}.
$$
将 $[0,1]$ 等分为 1024 段。对每段 $[a,b]$，以 $b$、$1-a$ 分别界定 $x$、$1-x$，并在 $c=\min(b,\max(a,81/100))$ 处取分母二次式的最小值。逐段精确验证
$$
2^{14}b^{69}(1-a)^{31}<\bigl(1-(81/50)c+c^2\bigr)^{50}.
$$
因而衰减率至少为 $14\log2/100>0.096$，并保留了供 $dx/x$ 积分的 $x$ 因子。

在 $k>0$ 的移位中心，$|E_d'(k)|=1/(k\binom dk)$。其余前几阶系数只多出根间距倒数和的固定幂，而 $\binom rk\le\binom dk$。故 $Q_\omega$ 和 $J_\omega$ 的六阶以内系数只增长为对数的固定幂。将 $J_\omega(x\,d/dx)$ 在 Mellin 积分中分部积分，边界项消去，固定指数裕量吸收多对数因子。因此 $|L|\le e^{-0.096d}$ 对充分大的 $d$ 成立。

## 复核

在工作区根目录运行 **python outputs/zeta7-euler-phases-six-ten-check.py**。脚本在两个分圆数域中直接用有理数构造谱多项式和反演截取，复核三个完整有理头的整数化、九个局部余式及 1024 段实轴证书。
