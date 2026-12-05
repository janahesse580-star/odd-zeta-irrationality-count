# 整系数双平坦 Beta 核与第六层压缩

可以去掉双平坦零头种子原有的系数公分母 $5192$，并保留比例素数带的第七层消除和实余项的正指数衰减。第二层模压缩还有一个简化。Beta 核在支撑上自动消去所有不完整块的调和权。实际第六层仍取决于一个剩余的有限域头。

## 整系数种子

写 $u=x/(1+x)$、$D=x\partial_x=u(1-u)\partial_u$，以及 $V=u(1-u)$、$w=1-4V=(1-2u)^2$。从 $F_0(s)=1+4s^3$ 出发，其物理生成多项式为
$$
 \sigma_0(u)=u(5-28u+48u^2-24u^3).
$$
令 $S_H(x)=U(V)$，其中 $U(0)=0$。由于 $U(V)$ 在 $u\mapsto1-u$ 下不变，Euler 变换 $H(s)$ 为奇多项式。这也可由每一项 $V^k$ 的 Beta 积分直接得到。构造
$$
 F_*(s)=1+4s^3+s^7H(s),\qquad \sigma(u)=\sigma_0(u)+D^7U(V).
$$
逆截取保持为 $J_*=1-4s^3+16s^6$。由交错 Euler 值 $\mathcal E(s^j H)=(D^j U(V))|_{u=1/2}$ 得知，要实现双平坦和零头，只须满足
$$
 \bigl(\mathcal E(s^8H),\ \mathcal E(H)+16\mathcal E(s^6H)\bigr)=(-1/4,0).
$$
第一项给出一阶端点导数的抵消，零阶由奇偶性保留。第二项给出 $A(F_*)=0$，因为 $\mathcal E(s^3H)=0$。

上述两条件仅取决于 $U$ 在 $w=0$ 的前五项。整数多项式
$$
 U_d(V)=1167V-1637V^2+1092V^3
$$
是一个解。三项 $V,V^2,V^3$ 各自对应的两项矩是 $(31/4,-67/4)$、$(251/16,-375/16)$、$(975/64,-1103/64)$。另一组满足两条件的 Taylor 系数是 $\alpha^{\rm ideal}=(0,0,0,0,-1/630)$，因为 $D^8w^4|_{u=1/2}=8!/2^8$。若 $\alpha^d$ 是 $U_d((1-w)/4)$ 的前五项，取
$$
 q_L=315\frac{\lfloor 2^{2L-6}/315\rfloor}{2^{2L-6}},\qquad
 \alpha_L=(1-q_L)\alpha^d+q_L\alpha^{\rm ideal},\qquad L\ge3.
$$
各项的分母整除 $4^L$。再令
$$
 U_L(V)=(4V)^L\left[(1-w)^{-L}\sum_{j=0}^4\alpha_{L,j}w^j\right]_{\le4},
 \qquad w=1-4V,
$$
其中截取按 $w$ 进行。这个多项式属于 $\mathbb Z[V]$，且 Taylor 系数恰为 $\alpha_L$，所以精确保留两项矩。故 $\sigma_L=\sigma_0+D^7U_L$ 属于 $\mathbb Z[u]$，满足 $\sigma_L(0)=0,\sigma_L(1)=1$，并在 $u=1/2$ 至少有二阶零点。种子 $P_*$ 即 $\sigma_L/u$。

## 正余项和比例带消层

在 $[0,1]$ 上，$\|D^7U_L\|_\infty=O(L^{-1/2})$。令 $v=1-2u$，可将 $U_L$ 写作 $(1-v^2)^L\sum_{j=0}^4 b_jv^{2j}$。其中 $b_4=-1/630+O(L^4 4^{-L})$、$b_j=O(L^j4^{-L})$ 对 $j<4$。对固定的 $j,k$，逐项求导并用 $(1-v^2)^{L-h}\le e^{-(L-h)v^2}$，得到
$$
 \left\|\partial_v^k\big((1-v^2)^Lv^{2j}\big)\right\|_\infty=O(L^{k/2-j}),
 \qquad k\le8.
$$
各导数在离开 $v=0$ 的固定区间后指数衰减。对 $\sigma_0$ 的精确 Bernstein 检查给出 $-0.04<\sigma_0<0.28$ 于 $[0,1/2]$、$\sigma_0(1/8)=141/512$、全区间上界 $1.09$。它在 $(13/20,3/4)$ 的导数为正，且区间两侧分别严格低于和高于 $1/2$。因此，固定充分大的 $L$，$\sigma=\sigma_L$ 仍仅在 $u_0\in(13/20,3/4)$ 一次穿过 $1/2$。物理区间可用 $-0.05<\sigma<0.29$，最大值 $\rho>0.26$，全区间可用上界 $1.10$。物理区间以外的全区间下界也大于 $-0.05$，因为 $\sigma_0\ge0$ 于 $[1/2,1]$。

令 $a$ 为偶数，取 $P=I_{\sigma(u)}(a,a+1)/u$，并记其 Euler 变换为 $F$。当 $\sigma(u)<0$ 时，Beta 积分仍非负，因为 $v^{a-1}(1-v)^a$ 在负轴为负，而积分方向相反。该部分至多是多项式因子乘 $[4(0.05)(1.05)]^a$，严格小于正最大值提供的指数尺度。若 $\sigma(u)>1$，$|1-I_{\sigma(u)}|$ 至多是多项式因子乘 $[4(0.10)(1.10)]^a$。其余区间用标准 Beta 尾界，端点则保留 $\sigma(u)^a$ 或 $(1-\sigma(u))^{a+1}$ 以支配 Euler 积分。与[整数 Beta 变换](zeta7-euler-smooth-beta.md)同样，原点附近的变换极限为
$$
 \frac{\sin\pi s}{\pi s}\left(\frac{1-u_0}{u_0}\right)^s.
$$
其逆截取最终系数为正。物理区间的最大正值控制上界和下界，所以
$$
 0<\eta(7)-A(F),\qquad \log(\eta(7)-A(F))=-2aD(1/2\|\rho)+o(a).
$$

对 $a<p\le2a$ 且 $p^2>\deg P$ 的素数，$F(pz)\equiv F_*(z)\pmod p$，因为 $I_\sigma\equiv\sigma(u^p)\pmod p$。因此第七层消失。端点零阶至少 $2a$，可使用[消矩乘子](zeta7-euler-endpoint-filter.md)中的一次全单位过滤。由 $[z^6]J_F(pz)\equiv16\pmod p$ 得
$$
 p^6A(F)\equiv p^{-1}A(F(pz))\pmod p.
$$
这是一整个比例素数带的实际消层结论，且种子本身为整数多项式。小素数的总分母与同一带的第六层尚需控制。

## 模平方的无调和压缩

设 $j=rp+t<p^2$、$0\le t<p$。将 $E_j(pz)=\prod_{i=1}^j(1-pz/i)$ 按块分解。每个完整块里单位的倒数和为零模 $p$，故
$$
 E_j(pz)\equiv E_r(z)(1-pzH_t)\pmod{p^2},\qquad H_t=\sum_{i=1}^t1/i.
$$
在一般 Beta 带 $\max(a,n)<p\le a+n$，$P=I_\sigma(a,n+1)/u$ 模 $p$ 的所有支撑位置都满足 $t=p-1$，而 $H_{p-1}=0\pmod p$。所以 $F(pz)$ 模 $p^2$ 恰是普通块和的 Euler 变换，不需要附加调和加权块。

更明确地，设 $C=a\binom{a+n}{n}$，并对 $a\le j\le a+n$、$j\ne p$ 取
$$
 d_j=\frac Cp\frac{(-1)^{j-a}\binom{n}{j-a}}{j}\pmod p,
 \qquad \Delta_p^\sigma=\frac{\sigma(u)^p-\sigma(u^p)}p\pmod p.
$$
对无常数项的 $G$，定义 $\mathcal B_p^*(G)=\sum_{r\ge0}y^r\sum_{rp<j\le(r+1)p}[u^j]G$。Beta 归一化给出普通块和多项式
$$
 \frac{\sigma(y)}{y}+p\mathcal B_p^*\left(\Delta_p^\sigma+
               \sum_{j\ne p}d_j(\sigma(u)^j-\sigma(u^p))\right)\pmod{p^2}.
$$
若括号内块和的 Euler 变换为 $H$，则 $F(pz)\equiv F_*+pH\pmod{p^2}$。零头条件将第六层化为一个线性泛函
$$
 p^6 A(F)\equiv -\mathcal E\left(
 \frac{HJ_*-F_*[J_*^2H]_{\le6}}{z^7}\right)\pmod p.
$$
这个公式可直接计算平方层，但还没有证明其在正比例素数上为零或非零。

本构造若保持整数 $U$ 及固定基种子 $1+4s^3$，无法再增加到三阶物理端点零点。模 $3$ 有 $D^7=D$，且在 $t=x-1$ 中 $S_{F_0}(x)/x\equiv t/(2+t)^2=t-t^2+O(t^3)$。若三阶消失，$\partial_x U$ 必须具有指定非零的 $t^2$ 项，但特征三中的导数无此项。此限制只针对上述整数微分修正形式。

## 反向小偏移的外段实际分母

固定上述充分大的 $L$，设 $d=\deg\sigma_L$、$M=2ad$、$S=I_{\sigma_L}(a,a+1)$。取 $P_\ell=u^{-\ell-1}S$，其中 $W\le\ell<2W$、整数 $W\to\infty$、$W=o(a^{1/4})$。这是整系数多项式，且在内段 $a<p\le2a$ 的压缩仍返回同一零头种子。模 $p$ 的支撑指数 $jp-\ell-1$ 仍落在第 $j-1$ 块。

外段 $ad+\epsilon a<p<2ad-\epsilon a$ 的紧致多项式为 $1-B_{p,\ell}z$，其中 $B_{p,\ell}=\sum_{m\ge p+\ell+1}[u^m]S$。一旦 $B_{p,\ell}\ne0\pmod p$，头有精确七层，因为 $p^7A\equiv B_{p,\ell}^7/2\pmod p$。固定此段的一个大素数，$3d-1$ 个相邻的偏移不可能都使 $B_{p,\ell}$ 为零。

确实，记 $Y=S'=C\sigma^{a-1}(1-\sigma)^a\sigma'$，则 $GY'=NY$，其中
$$
 G=\sigma(1-\sigma)\sigma',\qquad
 N=((a-1)(1-\sigma)-a\sigma)(\sigma')^2+\sigma(1-\sigma)\sigma''.
$$
系数递推的长度为 $3d-2$，最低端系数为 $\sigma'(0)^2(n-a+1)$，最高端系数为 $[u^{3d-1}]G\cdot(j-M+1)$，这里 $n,j$ 是两端的 $Y$ 指标。若 $3d-1$ 个连续的尾和为零，相减使 $Y$ 在 $p+\ell$ 附近有 $3d-2$ 个连续系数为零。用两端系数分别向前、向后传播，得到 $Y$ 在 $[M-p,p+a-2]$ 内全零。传播到达 $Y$ 的最高非零项时已经矛盾，否则可写 $Y=A+u^pB$，且 $\deg A,\deg B\le M-1-p$。

在特征 $p$ 中，$A'B-AB'=Y'B-YB'$ 被 $Y/\operatorname{rad}(Y)$ 整除。$Y$ 的不同根至多 $3d-1$ 个，而 Wronskian 的次数至多 $2(M-1-p)-1<M-3d$。于是 Wronskian 为零。由于 $\deg A,\deg B<p$，它们成比例，这会使 $Y$ 有一个至少 $p$ 重的根。实际每个根的重数不超过 $(a+1)d-1<p$，矛盾。

对偏移平均并用素数定理，以上外段单独给出的实际分母对数下界为
$$
 \frac1W\sum_{W\le\ell<2W}\log\operatorname{den}(A(F_\ell))
 \ge \left(\frac{7d}{3d-1}-o(1)\right)a.
$$
这里可以先固定 $\epsilon>0$ 后令其趋零。

这些偏移仍有统一的正指数余项。写 $u_0$ 为 $\sigma(u_0)=1/2$ 的交叉点，$D_\ell=u_0^{-\ell}/(\ell(1-u_0))$。在 Euler 变换中减去 $S_1=u$，则
$$
 F_\ell(s)=1+\frac{\sin\pi s}{\pi}\int_0^1
 (u^{-\ell}S(u)-u)u^{-s-1}(1-u)^{s-1}\,du.
$$
在原点小圆盘上，上式积分一致为 $D_\ell((1-u_0)/u_0)^s+o(D_\ell)$。可先把 $S$ 换成 $\mathbf 1_{u>u_0}$。宽度 $a^{-1/4}$ 的交叉邻域误差为 $O(a^{-1/4}u_0^{-\ell}e^{O(\ell a^{-1/4})})=o(D_\ell)$，外侧为指数误差，在两个端点保留先前的幂界。阶跃积分由 $u_0$ 处的 Laplace 估计得到主项。记 $q_j=[s^j]F_\ell$，则 $q_1\sim D_\ell$、$q_j=O(D_\ell)$ 对固定 $j\ge1$。故 $J_j=(-q_1)^j+O(D_\ell^{j-1})$，六次项为正且支配其他项。物理对数矩之比一致有界，因为可在固定的大 $t$ 截断，剩余尾由 $\sigma(u)=O(u)$ 控制。因而余项的实指数仍为 $2D(1/2\|\rho)a<a/3$。结合外段贡献的一致 $O(a)$ 上界，可知有正比例的偏移，其归一化余项指数增长。此结论没有覆盖全部偏移，也没有排除原来未偏移的家族。

[精确校验器](../checks/zeta7-euler-integral-flat-beta-check.py) 验证六个整数种子、原四次形状的精确区间约束、六个模平方普通块压缩、64 组外段素数递推和 670 个模素数尾和。
