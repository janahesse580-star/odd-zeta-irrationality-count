# ζ(7) 的双因子 Euler 积分与素数分母

构造给出只含 $\zeta(7)$ 的正线性形式。取 $N=2^\ell$、$m=N$、$M=3N$，其归一化实衰减率为 $\log(36\sqrt3)/3$，二进制分母率至多 $\log 2/3$。所有 $3N/2<p\le3N$ 的素数均从有理项分母消失，$N<p<3N/2$ 的素数深度至多为三。小奇素数和归一化常数在 $3N+1$ 以上的素因子仍需估计，因此目前不能据此推出 $\zeta(7)$ 无理。

## 1. 从 Euler 算子消去低权重值

写 $u=x/(1+x)$，$\mathcal D=1+x\,d/dx$，以及
$$
E_j(s)=\prod_{\ell=1}^j(1-s/\ell).
$$
若 $P(u)=\sum_j a_j u^j$ 且 $R(x)=(1-u)P(u)$，直接展开 $x^j/(1+x)^{j+1}$ 得
$$
[x^{s-1}]R(x)=(-1)^{s-1}Q(s),\qquad Q(s)=\sum_j a_j E_j(s)
\quad(s=1,2,\ldots).
$$
等价地，在 $0<\Re s<1$ 中
$$
Q(s)=\frac{\sin\pi s}{\pi}\int_0^1 P(t)t^{-s}(1-t)^{s-1}\,dt.
$$
后一式对单项式是 Euler Beta 积分与 Gamma 反射公式，随后按线性叠加。 [DLMF §5.12](https://dlmf.nist.gov/5.12) · [DLMF §5.5](https://dlmf.nist.gov/5.5)

设 $T=Q(0)\ne0$。取六阶逆 Taylor 多项式 $J=[T/Q]_{\le6}$，写 $QJ=T+s^7U$。定义多项式的有理 Euler 泛函
$$
\mathcal E(U)=\lim_{x\uparrow1}\sum_{s\ge1}(-1)^{s-1}U(s)x^{s-1},
\qquad
\mathcal E\!\left(\binom{s-1}{j}\right)=\frac{(-1)^j}{2^{j+1}}.
$$
逐项积分给出
$$
\begin{split}
\mathcal L
&=\frac1{720}\int_0^1(-\log x)^6J(\mathcal D)R(x)\,dx
=T\eta(7)+\mathcal E(U),\\
\mathcal L/T&=\eta(7)-A,\qquad
\eta(7)=\frac{63}{64}\zeta(7),\quad A=-\mathcal E(U)/T .
\end{split}
$$
可以先对 $R(\lambda x)$ 作绝对收敛的逐项积分，再令 $\lambda\uparrow1$。$R$ 及有限阶 Euler 导数在 $0\le x\le1$ 上连续有界。分部积分还给出
$$
\frac1{720}\int_0^1(-\log x)^6\mathcal D^i R(x)\,dx
=\frac1{(6-i)!}\int_0^1(-\log x)^{6-i}R(x)\,dx
\quad(0\le i\le6).
$$
每步的边界项 $xR_i(x)(-\log x)^r$ 都为零，其中 $r\ge1$，$R_i=\mathcal D^iR$。因此 $R$ 几乎处处非负且非零、$J$ 各系数非负时，$\mathcal L>0$。

对任何奇素数 $p$，还可用
$$
\mathcal E(f)=\frac12\lim_{a\to\infty}\sum_{s=1}^{p^a}(-1)^{s-1}f(s)
\qquad\text{在 }\mathbb Q_p\text{ 中}.
$$
对 $f(s)=s^k$，右边有限和的指数生成函数为 $e^z(1+e^{p^a z})/(1+e^z)$，其各固定阶系数趋于 $2e^z/(1+e^z)$。因此有理多项式若在所有正整数上取 $p$ 整值，Euler 泛函也为 $p$ 整值。

## 2. 双因子和一次 Euler 积分

取偶整数 $N,m$，设 $L=2N$，$M=m+L$，$C=(M+1)!/(m!L!)$。定义
$$
G(t)=t^m(1-2t)^N(1-4t)^N=\sum_{j=0}^M g_jt^j,\qquad
I=\int_0^1 G(t)\,dt.
$$
所用的函数和系数多项式为
$$
R_0(x)=C\,\frac{1-u}{u}\int_0^u G(t)\,dt,\quad
Q_0(s)=C\sum_{j=0}^M\frac{g_j E_j(s)}{j+1},\quad q_0=Q_0(0)=CI>0.
$$
有理数 $q_0$ 可以有分母。另一个精确表达来自
$$
Q_1(s)=s\prod_{i=1}^m(1-s/i)\prod_{j=1}^{L}(1+s/j),\qquad
R_1(x)=\frac{Cx^m}{(1+x)^{M+2}}.
$$
令 $e_i=[z^i](1+z)^N(1+3z)^N$。由 $Q_1(-L)=\cdots=Q_1(m)=0$，乘以 $(1-x)^N(1-3x)^N$ 后，系数完全由 $\sum_{i=0}^L e_iQ_1(s-i)$ 表示。这个多项式被 $s$ 整除。应用 $\mathcal D^{-1}$ 等同于 $f\mapsto x^{-1}\int_0^x f(y)\,dy$，代入 $t=y/(1+y)$ 即得上述 $R_0$。在 $s=0$ 取值给出
$$
q_0=\sum_{i=0}^L (-1)^i e_i\frac{\binom{m+i}{i}}{\binom Li}.
$$
单因子对应构造的算术另见 [Euler 平移素数带](zeta7-euler-shift-prime-bands.md)。

## 3. 正性和实衰减

以下令 $m=N+o(N)$，定 $\kappa=m+10N/3$。写 $w=1-t$，则
$$
3^{-N}G(1-w)=(1-w)^m(1-2w)^N(1-4w/3)^N
\qquad (0\le w\le1/8).
$$
其对数为 $-\kappa w+O(\kappa w^2)$，二次及以上误差为非正。区间 $w\ge1/8$ 上 $|1-4t|\le 5/2<3$，其余因子绝对值至多 $1$。由此 $I\sim 3^N/\kappa$。归一化 Cayley 多项式在 $u=1-w$ 处满足
$$
\frac{\int_0^{1-w}G(t)\,dt}{(1-w)I}
=e^{-\kappa w}+O\!\left(e^{-c\kappa w}(w+\kappa w^2)\right)
\qquad (0\le w\le1/8)
$$
其中 $c>0$ 是绝对常数。具体地，将
\(3^{-N}G(1-w)-e^{-\kappa w}
=O(\kappa w^2 e^{-\kappa w})\)
从 $w$ 积至 $1$ 并除以 $3^{-N}I$，可在 $w\ge\kappa^{-1}$ 吸收出现的 $O(\kappa^{-1})$ 项。在 $w\le\kappa^{-1}$，两边在 $w=0$ 相等，其导数之差为 $O(1)$。在 $w\ge1/8$ 处，归一化多项式由 $I^{-1}\max_{0\le t\le7/8}G(t)$ 控制。

将该估计代入 Beta 积分，固定 $0<\epsilon<1/2$，得到在 $|s|\le\epsilon$ 一致的公式
$$
\frac{Q_0(s)}{q_0}
=\frac{\kappa^{-s}}{\Gamma(1-s)}+O(\kappa^{-1-\Re s}).
$$
误差在 $w=0$ 有一次零点，所以减去指数主项后可延拓至 $\Re s>-1$。对比 Gamma 积分时，主项中的 $t^{-s}=(1-w)^{-s}$ 用 $1+O(w)$ 代替，仍有同样的误差。用 Cauchy 估计取逆函数的 Taylor 系数，得到 $J_i\sim(\log\kappa)^i/i!>0$ 对 $1\le i\le6$ 成立。因 $J_0=1$ 且 $R_0$ 正，$\mathcal L>0$ 对充分大的 $N$ 成立。

在 $m=N$ 时，
$$
\max_{0\le t\le1/2}\left|t(1-2t)(1-4t)\right|=\frac1{12\sqrt3}.
$$
代入 $v=1-4t$ 即化为 $\max_{-1\le v\le1}|v(1-v^2)|/8$。$m/N\to1$ 时，最大值的指数率连续。上界可对 $u^{-1}\int_0^uG$ 取该最大值，下界用 $J_0=1$ 并在任一内部极大点附近积分，再取 $u$ 的积分区间在其右侧。结合 Stirling 公式和 $I\sim3^N/\kappa$，得到
$$
\begin{aligned}
\log C&=N\log(27/4)+o(N),&
\log q_0&=N\log(81/4)+o(N),\\
\log\mathcal L&=-N\log\!\left(\frac{16}{3\sqrt3}\right)+o(N),&
\log(\mathcal L/q_0)&=-N\log(36\sqrt3)+o(N).
\end{aligned}
$$

## 4. 二进制分母

取 $N=2^\ell$ 及偶数 $m=N+o(N)$。$I$ 的第一项 $1/(m+1)$ 为二进制单位。$t^{m+1}$ 项为 $-6N/(m+2)$，其赋值为正。$t^{m+2}$ 项的分母为奇数，分子为偶数。对 $j\ge3$，$g_{m+j}$ 的每个非零展开项均有来自 $2,4$ 的至少 $j$ 个 2，且至少一个正指标 $i\le j$ 的 $\binom Ni$ 贡献 $\ell-v_2(i)$。故 $v_2(g_{m+j})\ge j+\ell-\lfloor\log_2 j\rfloor$。对应分母 $m+j+1<4N$ 的赋值至多 $\ell+1$。因此 $v_2(I)=0$，且 $v_2(q_0)=v_2(C)=O(\log M)$。

设 $e=\lfloor\log_2(M+1)\rfloor$，$e'=\lfloor\log_2(M+6)\rfloor$。$Q_0$ 的 $s^i$ 系数的二进制分母深度至多 $(i+1)e$，故 $J_i$ 的深度至多 $i(2e+v_2(q_0))$ 对 $i\le6$ 成立。变换 $\mathfrak D=(1-u)(1+u\,d/du)$ 对应 $\mathcal D$，作用于单项式为
$u^j\mapsto(j+1)(u^j-u^{j+1})$。
于是 $J(\mathfrak D)\big(Cu^{-1}\int_0^uG\big)$ 的第 $j$ 个系数赋值至少
$$
j-m-6-13e-6v_2(q_0).
$$
对每个 $E_j$，令 $\sigma_6$ 为第六初等对称多项式，按被选指标中的最大值展开，有精确恒等式
$$
\frac{E_j-[E_j]_{\le6}}{s^7}
=-\sum_{i=7}^j
\frac{\sigma_6(1,1/2,\ldots,1/(i-1))}{i}
\prod_{h=i+1}^j(1-s/h).
$$
末积为 $(-1)^{j-i}\binom{s-i-1}{j-i}/\binom ji$。移位二项式在 $\binom{s-1}{k}$ 基下有整数系数，因此 Euler 泛函贡献的二进制深度至多 $j-i+1$。$\binom ji$ 的二进制赋值至多 $e'$，由二进制进位公式得到。其余因子至多贡献 $7e'$。由此
$$
v_2(A)\ge -m-13e-8e'-7v_2(q_0).
$$
特别地，归一化有理项的二进制分母深度至多 $N+o(N)$。

## 5. 平衡参数下的两个奇素数区间

以下专取 $m=N$。设 $w=t-1/4$，则
$$
G(w+1/4)=8^N w^N(w^2-1/16)^N.
$$
若 $N<p\le3N$，由 $3N<3p-1$ 和 Lucas 同余，平移不会改变 $2p-1$ 次项模 $p$ 的系数。具体地，$2p\le j<3p-1$ 时 $\binom{j}{2p-1}\equiv0\pmod p$。中心多项式为偶函数，故 $g_{2p-1}\equiv0\pmod p$，超过实际次数时按零处理。平移对 $p-1$ 次项的唯一可能额外贡献来自 $2p-1$，而它已经为零。于是 $g_{p-1}$ 模 $p$ 等于
$$
8^N\binom{N}{k}(-1/16)^{N-k},\qquad k=(p-1-N)/2 .
$$
$N$ 为偶数，$0\le k\le N$，且 $N<p$，因此这是单位。

**$2N<p\le3N$。** $Q_1$、其平移和除以 $s$ 所得的 $Q_0$ 均有 $p$ 整系数。定义 $d=p-N-1$ 并用
$(-1)^i\binom{N+i}{i}=\binom{-N-1}{i}\equiv\binom di\pmod p$，得到
$$
q_0\equiv \sum_{i=0}^{2N}\frac{e_i\binom di}{\binom{2N}{i}}
=\frac{[z^d](1+2z)^N(1+4z)^N}{\binom{2N}{d}}
=\frac{(-1)^d g_{p-1}}{\binom{2N}{d}}\pmod p .
$$
中间等式可对 $2N$ 个元素抽取均匀的 $d$ 元子集，然后展开子集上 $\prod(1+\lambda_i)$ 的期望。其中 $N$ 个 $\lambda_i=1$，其余为 $3$。分子分母都是单位，所以 $Q_0/q_0$ 为 $p$ 整系数多项式。

**$3N/2<p\le2N$。** 这时 $v_p(C)=0$，且 $2p>M+1$。每个 $E_j$ 的系数深度至多为一。分母 $j+1$ 只有 $j=p-1$ 时可被 $p$ 整除，此时 $E_{p-1}$ 本身整系数。因此 $Q_0$ 的所有系数深度至多为一，而 $p q_0\equiv Cg_{p-1}\pmod p$ 为单位。因此 $Q_0/q_0$ 仍为 $p$ 整系数。

在以上两个区间，归一化 $Q_0/q_0$ 的常数项为 $1$，所以其逆 Taylor 多项式 $J$ 及 $((Q_0/q_0)J-1)/s^7$ 都有 $p$ 整系数，$v_p(A)\ge0$。

**$N<p<3N/2$。** 这时 $v_p(C)=1$，且 $M+1<3p$。常数项 $q_0$ 的模 $p$ 值只来自 $g_{p-1}$ 与 $g_{2p-1}$ 两项，故 $q_0\equiv (C/p)g_{p-1}\pmod p$ 为单位。$pQ_0$ 有 $p$ 整系数。其模 $p$ 多项式中，$j<2p$ 的项全部消失。对 $j<2p-1$，这是因为最多只有一个 $p$ 分母。对 $j=2p-1$，用 $p\mid g_{2p-1}$。其余各项来自 $j\ge2p$，它们的 $E_j$ 都含两个完整的模 $p$ 块。因此
$$
pQ_0(s)\pmod p\quad\text{被}\quad s^2(1-s^{p-1})^2\quad\text{整除}.
$$
归一化 $Q_0/q_0$ 的一次系数为 $p$ 整数，其余系数的分母深度至多一。于是 $v_p(J_i)\ge-\lfloor i/2\rfloor$，$p^3J$ 模 $p$ 为 $s^6$ 的纯倍数。令 $\widehat U=((Q_0/q_0)J-1)/s^7$。$p^4\widehat U$ 模 $p$ 等于 $s^{-1}(pQ_0\bmod p)$ 的一个倍数，因此在所有剩余类均消失，包含 $s=0$。于是 $p^3\widehat U$ 在整数上取 $p$ 整值。应用 Euler 泛函得到 $v_p(A)\ge-3$。

若 $N\ge4$ 且 $N$ 为 2 的幂，则 $3N/2$、$2N$ 不是素数，无额外边界项。

## 6. 余下条件和复核

一般的奇素数上界也可以直接由公式计算。记 $e_p=\lfloor\log_p(M+1)\rfloor$，$h_p=\max(0,e_p+v_p(q_0)-v_p(C))$。对所有奇 $p$ 有
$$
v_p(A)\ge-7(e_p+h_p).
$$
实际上，$Q_0/q_0$ 的 $s^i$ 系数赋值至少 $-ie_p-h_p$，$J_i$ 的赋值至少 $-i(e_p+h_p)$。各 $E_j$ 在整数上取整值，所以 $Q_0/q_0$ 的值赋值至少 $-h_p$。在 $v_p(s)<e_p$ 时将两者值界代入 $\widehat U(s)$ 即得所述深度。在 $v_p(s)\ge e_p$ 时，代入 $s=p^{e_p}z$ 后，多项式 $(Q_0/q_0)J-1$ 系数赋值至少 $-7h_p$，并由 $z^7$ 整除。随后除去 $p^{7e_p}$，再应用 Euler 泛函。这个通用界也包括大于 $M+1$ 且整除 $q_0$ 分子的素数。

第 5 节的两段结论与素数定理给出
$$
\sum_{N<p\le3N}(-v_p(A))_+\log p\le(3/2+o(1))N,\qquad
(-v_2(A))_+\log2\le(\log2+o(1))N.
$$
记其余奇素数的实际分母对数为
$$
D_{\mathrm{rem}}(N)=
\sum_{\substack{p\ {\rm odd}\\p\le N\ {\rm or}\ p>3N}}
(-v_p(A))_+\log p .
$$
若能对无穷多个 $N=2^\ell$ 证明
$$
D_{\mathrm{rem}}(N)
\le \big(\log(18\sqrt3)-3/2-\delta\big)N
$$
其中 $\delta>0$ 固定，则 $\eta(7)$ 有理时，用其固定分母和 $A$ 的分母同时乘上 $\mathcal L/q_0$，就会得到严格介于 $0$ 和 $1$ 的整数。右端允许的速率约为 $1.93968N$。目前尚无这一全局界，特别是 $q_0$ 可能带来的新大素数不能从这些区间论证排除。

对 $p>M+1$ 还有一个精确判据。写 $q_1=[s]Q_0$，$V=(Q_0-q_0)/s$。这些素数上 $Q_0$ 有整系数。若 $v_p(q_0)>0$，且 $q_1,\mathcal E(V)$ 都是 $p$ 单位，则
$$
v_p(A)=-7v_p(q_0).
$$
递归展开逆 Taylor 系数可知 $q_0^6J$ 模 $p$ 等于 $q_1^6s^6$。于是 $q_0^7\widehat U$ 模 $p$ 等于 $q_1^6V$，对其应用 Euler 泛函即得等式。因而只要归一化常数的这部分素因子的总对数超过 $(\log(36\sqrt3)/7+\delta)N$ 并最终持续，这部分分母就已超过实衰减。证明其分布或构造使 $q_0$ 与 $q_1\mathcal E(V)$ 共享足够因子的变体，是可明确检验的下一步。

[有理数精确复核脚本](../checks/zeta7-euler-jet-two-boosters-check.py) 以 Python 标准库独立构造 $Q_0,J,\mathcal E$，核对中心平移、各素数区间以及有限样本的实际分母。脚本中的有限规模只用于核算，区间结论依赖以上符号推导。
