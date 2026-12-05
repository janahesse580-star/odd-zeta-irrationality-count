# 奇数 ζ 值计数的逐素数最优整数基

设 $N_s$ 为经典黎曼 ζ 函数在 $3,5,\ldots,s$ 取无理值的次数，$c=\zeta(2)\zeta(3)/\zeta(6)$，$L=\log s$，$\ell=\log L$，$j=\log\ell$。将整数基与实轴上首一多项式的零点一起优化，得到对任意固定 $\eta>0$ 和充分大的奇数 $s$，
$$
 \frac{N_s^2 L}{4cs}\ \ge\
 \ell-2j-2-\log4+
 \frac{4j+\tfrac72+3\log2-\gamma-\eta}{\ell} . \tag{1}
$$
其中 $\gamma$ 是 Euler–Mascheroni 常数。本轮改进在第三阶，主项系数来自原论文。 [原论文](https://arxiv.org/html/2611.16156v1) · [上一轮的次阶下界](odd-zeta-count-refinement.md)

## 最优的 Taylor 整数条件

令 $d_n=\operatorname{lcm}(1,\ldots,n)$，$a_p=v_p(d_n)$。原文引理 3.1 使用 $d_n^h U^{[h]}(k)\in\mathbb Z$ 对所有整数 $k$ 和 $h\ge0$ 成立，其中 $U^{[h]}$ 是 Taylor 系数。在单个素数处，条件等价于 $U(k+p^{a_p}z)\in\mathbb Z_p[z]$。定义
$$
 \alpha_{n,p}(i)=\sum_{h=1}^{a_p}\left\lfloor\frac{i}{p^h}\right\rfloor,\qquad
 T_{n,i}=\prod_{p\le n}p^{\alpha_{n,p}(i)} . \tag{2}
$$
次数 $i$ 的多项式在满足上述条件时，首项系数的 $p$-估值至少为 $-\alpha_{n,p}(i)$。此下界同时在所有素数处由 $(t)_i/T_{n,i}$ 取得。这里 $(t)_i=t(t+1)\cdots(t+i-1)$。

首先证明取得下界。任意 $i$ 个连续整数中，至少 $\lfloor i/p^h\rfloor$ 个是 $p^h$ 的倍数。$(t)_i$ 的第 $r$ 阶 Taylor 系数是删去 $r$ 个因子后各乘积的和。每个乘积在深度 $h\le a_p$ 损失至多 $r$ 个倍数。因此其估值至少 $\alpha_{n,p}(i)-a_pr$，恰好给出整性条件。

反过来，取 $i+1$ 个点 $z_k=b_k+p^{a_p}\xi_k$（$0\le k\le i$），其中 $b_k$ 是 $k$ 模 $p^{a_p}$ 的标准代表。在非分歧扩张中令 $\xi_k$ 的剩余类两两不同。也可用不定元和 Gauss 估值。每个 $U(z_k)$ 都是整的。若 $k\ne j$，则 $v_p(z_k-z_j)=\min(a_p,v_p(k-j))$。对每个 $k$，其余指标中至多 $\lfloor i/p^h\rfloor$ 个与它模 $p^h$ 同余。Lagrange 插值给出首项系数
$$
 [t^i]U(t)=\sum_{k=0}^i\frac{U(z_k)}{\prod_{j\ne k}(z_k-z_j)} .
$$
每项分母的估值至多 $\alpha_{n,p}(i)$，证得上限。由于各整数 Taylor 条件对乘积封闭，使用这组基后，原文的行列式 $\Delta_{n,m}$ 可整数化为
$$
 \frac{d_n^{sm}}{\prod_{i<m}T_{n,i}^2}\Delta_{n,m}\in\mathbb Z . \tag{3}
$$
这是原引理所要求的全部 Taylor 条件下的最优三角整数基。实际矩出现共同因子时，可以另有节省。 [原论文的整性引理与行列式](https://arxiv.org/html/2611.16156v1#S3)

在本应用的维数内，最优性甚至只需要在 $n+1$ 个连续整数极点检查前 $s$ 阶数据，即 $0\le h<s$，而且在 $i+1\le s(n+1)/2$ 内对每个素数成立。证明时平移整数区间至 $0,\ldots,n$，令 $q=p^{a_p}$。把指标 $0,\ldots,i$ 按模 $q$ 分类。每个类在极点区间至少有 $\lfloor(n+1)/q\rfloor$ 个代表，每个代表可赋重数至多 $s$。因为 $q\lfloor(n+1)/q\rfloor\ge(n+1)/2$，可将每个指标移到同余的某个极点上，同时满足这些重数上限。记所得重数为 $\mu_b$，并置 $W(z)=\prod_b(z-b)^{\mu_b}$。首项系数是 $U/W$ 在各 $b$ 的留数之和。

写 $W_b(z)=W(z)/(z-b)^{\mu_b}$。各 $v_p(b-b')\le a_p$，所以 $(W_b^{-1})^{[r]}(b)$ 的估值至少为 $-\sum_{b'\ne b}\mu_{b'}v_p(b-b')-a_pr$。把它与 $U^{[h]}(b)$ 相乘，取 $h+r=\mu_b-1$，即可用现有的 $h<s$ 阶 Taylor 条件。得到每个留数的估值至少为
$$
 -\sum_{b'\ne b}\mu_{b'}v_p(b-b')-a_p(\mu_b-1)
 =-\sum_{j=1}^{a_p}\bigl(\#\{k\in[0,i]:k\equiv b\pmod{p^j}\}-1\bigr)
 \ge-\alpha_{n,p}(i).
$$
因此，连只在极点处检查有限阶的原系数证明，也已经达到这一三角基的极限。此结论保留了利用混合矩、公共素因子或更弱条件的可能性。

## 整数基的实指数

由 $\log T_{n,i}=\sum_{d\le n}\Lambda(d)\lfloor i/d\rfloor$ 得到 $\log T_{n,i}=\log i!-\sum_{n<d\le i}\Lambda(d)\lfloor i/d\rfloor$，后一项在 $i\le n$ 时为空。固定 $C$，取 $0\le i/n=u\le C$。在尾和中分开有限个 $k\le \lfloor C\rfloor$，每个 $k$ 的贡献是 $\psi(i/k)-\psi(n)$（只取 $i/k\ge n$）。素数定理及 Stirling 公式给出一致展开
$$
 \log T_{n,i}=i\log n+n g(u)+o_C(n),\quad
 g(u)=u\log u-u-\sum_{1\le k\le u}(u/k-1).
$$
当 $u\ge1$ 时，和为 $uH_{\lfloor u\rfloor}-\lfloor u\rfloor$。由调和数的展开，$g(u)=-\gamma u-\tfrac12+O(1/u)$。因此原来实上界中由阶乘贡献的 $C^2+O(C)$，现在变为 $-2\int_0^C g(u)\,du=\gamma C^2+O(C)$。优势是 $(1-\gamma) C^2+O(C)$，单位为 $n^2$ 的对数指数。

## 保留首一多项式的零点位置

仍使用原文 (4.5) 的基 $V_i$。写 $Z=|\mathcal Z_B|$、$K=Z+1$、$x_0=u/(2K)$，其中 $u=i/n$，行列式维数 $m/n\to C$。上一轮的实相位为
$$
 \Phi_u(x)=2u\log(x+1/2)-(s-Z)I(x),\qquad
 I(x)=(1+x)\log(1+x)-x\log x.
$$
下面取 $C=s/\ell$ 以及 $B^2\sim 4s\ell/(cL)$，从而 $C/(2K)\sim L/(4\ell^2)\to\infty$。设 $\delta=\ell^{-1/2}$。当 $u\ge\delta C$ 时，一致地有 $1/(2x_0)<\delta$。对正半轴的取样点写 $x=t/n$，$t=v+a/b$。在 $x<(\lfloor i/(2K)\rfloor)/n$ 的格点，$V_i$ 为零。对非零且 $x\le(1+\delta)x_0$ 的点，每对根来自 $n/2+\theta+v'$（$v'<\lfloor i/(2K)\rfloor$）。将 $|V_i(t+n/2)|^2$ 除以 $(t+n/2)^{2i}$，每对根的剩余因子至多为
$$
 \left(1-\frac{(v'/n)^2}{(1+2\delta)^2 x_0^2}\right)^2 .
$$
逐块对 $v'$ 求对数并用 Riemann 和，归一化后的行对数指数在 $\Phi_u(x_0)$ 的基础上多出至多 $u\chi_\delta+o(1)$，其中 $\chi_\delta=\int_0^1\log(1-v^2/(1+2\delta)^2)\,dv$。所有 $o(1)$ 在固定 $s,B,C$ 下先令 $n\to\infty$。

对 $x>(1+\delta)x_0$，由 $I'(x)\ge1/(x+1/2)$，有
$$
 \Phi_u(x)-\Phi_u(x_0)\le -(s-Z-2u)\log(1+\delta/2).
$$
右端的绝对值比 $C$ 大一个趋于无穷的因子，所以同一行估计在这一段也成立。余下的 $u<\delta C$ 仍用原行上界。最后 $\chi_\delta\to 2\log2-2$，得到行列式指数相对原实上界额外下降 $(1-\log2+o(1))C^2$。结合 (3)，$C^2$ 的系数成为 $\rho=\gamma+\log2-1$。 [原论文的实估计](https://arxiv.org/html/2611.16156v1#S4)

## 代回计数

沿用 $A=A_1(B)A_2(B)$ 和上轮的逆 totient 余项。令
$$
 B^2=\frac{4s}{cL}D,\quad
 D=\ell-2j-2-\log4+
 \frac{4j+\tfrac52+2\log4-\rho-\eta/2}{\ell},
 \quad C=\frac{s}{\ell},\quad Y=\frac{C}{2K}.
$$
上轮误差项在这里给出 $\log A/s=D+o(1/\ell)$、$\log Y=\ell-2j-\log4+(2j+2+\log4)/\ell+o(1/\ell)$。两个实积分仍给 $\int_0^1 I(Yv)\,dv=\log Y+o(1/\ell)$ 和 $2\int_0^1v\log(1/2+Yv)\,dv=\log Y-1/2+o(1)$。这些误差可分别取 $O((1+\log Y)/Y)$ 与 $O(1/Y)$。乘积公式中余下的 $Z/s$ 也满足 $(Z/s)\log Y=o(1/\ell)$。

归一化后的实上界除以 $sC$ 是
$$
 D+1+\frac{\rho}{\ell}+\frac{\log Y-1/2}{\ell}-\log Y+o(1/\ell)
 =-\frac{\eta}{2\ell}+o(1/\ell).
$$
对充分大的 $s$ 这给出严格负指数。沿原命题 5.5 选取的非零行列式序列，与 (3) 的非零整数性矛盾。于是 $N_s\ge |\Psi_B|$，而上轮逆 totient 余项在 $N_s^2L/(4cs)$ 的尺度上为 $o(1/\ell)$。最后使用 $\tfrac52+2\log4-\rho=\tfrac72+3\log2-\gamma$ 得到 (1)。 [逆 totient 余项](odd-zeta-count-refinement.md) · [原论文非零性](https://arxiv.org/html/2611.16156v1#S5)

## 移动下端点

同一第三阶改进适用于上一轮的移动下端点。记 $h\ge0$ 为偶数、$r=h+1$、$X=s/r$，同时把 (1) 左端的 $N_s$ 换成窗口 $\{h+3,h+5,\ldots,s\}$ 的无理值计数，把 (1) 两边其余的 $s$ 换成 $X$（于是 $L=\log X$）。移动窗口所用整数化前提仍是同一组 Taylor 整性条件，因此用 (2)–(3)。

对实界，每块零点的重数升为 $r$，行截止点换成 $x_0=u/(2rK)$。在取样点 $y=n/2+t$ 的固定小圆盘 $|w|\le\delta_0$ 上，所有已排除的根位置 $a\le y$，所以 $|(y+w)^2-a^2|\le (y+\delta_0)^2-a^2$。各根的重数乘以截止块数使行对数修正仍为 $u\chi_\delta$。$\delta_0/n$ 在固定 $s,h,B$ 时消失，Cauchy 常因子也不贡献 $n^2$ 指数。解析相位的系数 $s-Z$ 改为 $(s-h)-rZ$，其中 $(h+rZ)\log Y/s=o(1/\ell)$。参数取 $B^2=4XD/(cL)$、$C=s/\ell$、$Y=C/(2rK)$，章末的展开因此全部成立，且 $\log A/s$ 由 $\log A/X$ 代替。非零性和导数整数化仍使用上一轮的论证。 [带导数的移动窗口证明](odd-zeta-count-moving-window.md)
