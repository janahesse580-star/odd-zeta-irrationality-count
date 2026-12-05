# 奇数 ζ 值无理个数的平方根下界

记 $N_s=\#\{i=3,5,\ldots,s:\zeta(i)\notin\mathbb Q\}$，$c=\zeta(2)\zeta(3)/\zeta(6)$，并令 $I(x)=(1+x)\log(1+x)-x\log x$。则
$$
\boxed{\quad \liminf_{\substack{s\to\infty\\s\text{ 为奇数}}}\frac{N_s}{\sqrt s}
\ \ge\ \sqrt c\,\sup_{\tau>0:\ I(\tau)>1}
\sqrt{\frac{1-I(\tau)^{-1}}{\tau+1/2}}\quad}. \tag{1}
$$
特别地，对充分大的奇数 $s$，$N_s\ge\tfrac58\sqrt s$。取 $\tau=7/5$ 已给出超过 $0.628$ 的极限下界。这里把同一个有理核乘上按分母分别选择的多项式，逐点消去未知的 ζ 项。用鸽巢原理控制这些多项式的系数，再以有限阶差分证明至少一个很小的和非零。计数规模由此前的 $\sqrt{s\log\log s/\log s}$ 提升为 $\sqrt s$。[FLSSZ 原计数与差分方法](https://arxiv.org/html/2611.16156v1) · [Fischler 的 Siegel 引理方法](https://arxiv.org/abs/2109.10136)

## 1. 构造各分母的低高度分子

固定 $\tau>0$，使 $I(\tau)>1$。令 $0<\beta<\beta'$，并选 $\eta>0$，满足
$$
 \left(1-(1+\eta)(\tau+1/2)\frac{(\beta')^2}{c}\right) I(\tau)>1. \tag{2}
$$
证明对充分大的奇数 $s$ 有 $N_s\ge\beta\sqrt s$。反设 $N_s<\beta\sqrt s$，记无理指标集合为 $\mathcal I$。置 $B=(\beta'/c)\sqrt s$、$\mathcal B=\{b\ge1:\varphi(b)\le B\}$、$K=|\mathcal B|$、$Z=\sum_{b\in\mathcal B}\varphi(b)$。用逆欧拉函数计数
$$
 K\sim c B=\beta'\sqrt s,\qquad Z\sim c B^2/2=\frac{(\beta')^2}{2c}s.
$$
第一式是原文所用的式 (2.2)，第二式由第一式分部求和得到。下文先固定 $s$，再令正偶数 $n\to\infty$。[逆欧拉函数统计](https://arxiv.org/html/2611.16156v1#S2)

对于 $b\ge1$，记 $\Theta_b=\{a/b:1\le a\le b,\ (a,b)=1\}$，所以 $\Theta_1=\{1\}$。设
$$
 J_i(b)=\sum_{d\mid b}\mu(d)(b/d)^i,
 \qquad \sum_{\theta\in\Theta_b}\zeta(i,\theta)=J_i(b)\zeta(i)\quad(i>1),
$$
后一句由对正整数的互素指示函数做 Möbius 反演得到。取矩阵 $(J_i(b))_{i\in\mathcal I,b\in\mathcal B}$ 的有理零空间的一组整数基 $v_1,\ldots,v_u$。无须该矩阵有满行秩，已有 $u\ge K-N_s\gg_{\beta,\beta'}\sqrt s$。构造偶多项式向量 $P_b(x)=\sum_{a=1}^u v_{a,b}U_a(x)$，所以对每个 $i\in\mathcal I$ 有恒等式
$$
 \sum_{b\in\mathcal B} J_i(b)P_b(x)=0 . \tag{3}
$$

要求 $P_b(t+n/2)=0$ 于本组全部负的分式采样点 $t=-k+\theta$，$1\le k\le n$、$\theta\in\Theta_b\setminus\{1\}$，并于本组所有 $0<t\le\tau n$ 的采样点 $t=\nu+\theta$。负点条件关于 $x=0$ 成对对称，且没有中心的分式点。按偶性去掉重复条件后，全部条件数 $F_n$ 满足
$$
 F_n\le n(\tau+1/2)Z+Z. \tag{4}
$$
取 $H=\lceil(1+\eta)F_n/u\rceil$、$D=2H$。令 $j=an+r$、$0\le r<n$，并记
$$
 V_j(x)=\binom{x+n/2}{n}^{a}\binom{x+n/2}{r}.
$$
令各 $U_a$ 为 $V_{2h}(x)+V_{2h}(-x)$、$0\le h\le H$ 的整数线性组合。该组偶多项式的度数两两不同、首项非零，故非零的未知系数向量会给出至少一个非零 $P_b$。这里未知数有 $M=u(H+1)\ge(1+\eta)F_n$ 个，且
$$
 uD\le 2(1+\eta)F_n+2u,\qquad D/n=O_{\tau,\eta,\beta,\beta'}(\sqrt s)+O_s(1/n). \tag{5}
$$

在分母为 $b$ 的采样点，乘 $b^{2D}$ 即可把一整行齐次方程化为整数。若 $p\nmid b$，每个二项式块的取值在 $p$ 处整，因为分子是单位步长的级数，覆盖了相应阶乘的赋值。若 $p\mid b$，长度 $j$ 的所有线性因子与块阶乘一共至多引入 $jv_p(b)+j/(p-1)\le2Dv_p(b)$ 层分母。由 $|x|=O_\tau(n)$ 与 $n^r/r!\le e^n$，清分母后的行系数最大值 $H_n$ 满足
$$
 \log H_n\le 2D\log b_*+O_\tau(D+n)+O_s(1),\qquad b_*:=\max\mathcal B.
$$
这里 $O_s(1)$ 含有固定的整数零空间基。又 $b_*\le2 B^2$，可由 $\varphi(b)^2/b\ge1/2$ 逐素数相乘得到。考虑各坐标在 $0,\ldots,T$ 内的整数向量。对 $T\ge (2M H_n+1)^{F_n/(M-F_n)}$，其像至多有 $(2M H_nT+1)^{F_n}$ 个，而原向量更多，两向量之差就是一个非零解。其最大系数 $L_n$ 满足
$$
 \limsup_{n\to\infty}\frac{\log L_n}{n}=O_{\tau,\eta,\beta,\beta'}(\sqrt s\log s)=o(s). \tag{6}
$$

## 2. 共同整数化

令 $R_n(t)=(n!)^s/(t)_{n+1}^s$，$\widehat R(x)=R_n(x-n/2)$，其中 $(t)_{n+1}=t(t+1)\cdots(t+n)$。因 $s$ 为奇数且 $n$ 为偶数，$\widehat R$ 为奇函数。定义
$$
 \mathcal L(Q)=\sum_{b\in\mathcal B}\sum_{\theta\in\Theta_b}\sum_{\nu\ge0}
 R_n(t)P_b(t+n/2)\bigl(Q(t+n/2)+Q(-t-n/2)\bigr),\qquad t=\nu+\theta.
 \tag{7}
$$
设 $d_n=\operatorname{lcm}(1,\ldots,n)$，$A_0$ 是所有指标不在 $\mathcal I$ 的奇数 ζ 值的固定正公分母。若 $Q=V_j$ 且 $D+j\le(n+1)s-2$，则
$$
 A_0 d_n^s\mathcal L(V_j)\in\mathbb Z . \tag{8}
$$

证明 (8) 时，对 (7) 每个有理被加项做部分分式，记 $(t+k)^{-i}$ 的系数为 $a_{i,k}^{(b)}$。有 $d_n^{s-i}a_{i,k}^{(b)}\in\mathbb Z$。其中 $n!/(\prod_{\ell\ne k}(t+\ell))$ 在 $-k$ 的值为带符号的二项式，每多取一个 Taylor 次数只引入一个整除 $d_n$ 的分母。对长度 $r\le n$ 的二项式块，在整数点取第 $h$ 阶 Taylor 系数表示为删去 $h$ 项线性因子后各乘积的和。按每个 $p^a\le r$ 的计数，原因子中至少有 $\lfloor r/p^a\rfloor$ 项可除，删去 $h$ 项最多损失 $h$ 个，因此乘 $d_n^h$ 后为整数。乘积、反射与整数平移都保持这一性质，证得系数整性。

反射使偶数 $i$ 的 ζ 系数为零。因有理被加项在无穷远为 $O(t^{-2})$，其各极点的留数之和为零，故 $i=1$ 的发散项在平移求和时抵消。对奇数 $i\ge3$，全部 ζ 系数等于在共同核乘以 $[Q(x)+Q(-x)]\sum_b J_i(b)P_b(x)$ 后所取的同一线性系数。因此 (3) 消去无理指标。

余项是有限和，由 $\ell=0,\ldots,k-1$ 的 $a_{i,k}^{(b)}(\ell+\theta)^{-i}$ 给出。固定其中的 $b,k,\theta,\ell$ 及素数 $p$。若 $v_p(\ell+\theta)\le v_p(d_n)$，整性直接成立。否则 $\theta<1$，在 $t_0=-k+\ell+\theta$ 处因中心分式零点而整个被加项为零。它的 $k$ 极点部分等于其余极点部分之负和；对另一个极点 $-h$，$v_p(t_0+h)=v_p(h-k)\le v_p(d_n)$，仍可用上述整性。这对每个 $p$ 成立，和 ζ 余项的整数化合在一起即 (8)。

## 3. 至少一个低次数测试非零

将 (7) 写成实直线上的有符号离散测度。令 $\mu_b(x)=\operatorname{sgn}(x)\widehat R(x)$，当 $|x|>n/2$ 且 $x\bmod1$ 属于本原 $b$ 组时取该值，其他格点取零。令 $f_b(z)=\sum_x\mu_b(x)/(z-x)$ 和 $F(z)=\sum_{b,x}\mu_b(x)P_b(x)/(z-x)$。于是 $F$ 的矩为 $\mathcal L(x^j)$。这些 Cauchy 和局部一致收敛为亚纯函数，且由差商恒等式
$$
 F(z)=\sum_b P_b(z) f_b(z)+\Pi(z)
$$
对某个多项式 $\Pi$ 成立，所需的矩均在下文的度数限制内。

记 $A(z)=(z+n/2+1)^s$、$B_*(z)=(z-n/2)^s$。因为 $A(z)\widehat R(z+1)=B_*(z)\widehat R(z)$，$A(x)\mu_b(x+1)-B_*(x)\mu_b(x)$ 只支持在中间区间两端各一格宽的边界。因此
$$
 A(z)f_b(z+1)-B_*(z)f_b(z)
$$
是有理函数，其可能极点来自这些边界格点，且均为单极点。具体地，先移位求和指标，将 $A(z)$ 和 $B_*(z)$ 分别替换为 $A(x)$ 和 $B_*(x)$。差商项给多项式，剩余项是上述有限边界的 Cauchy 和。故存在一个公共多项式 $T_0(z)$，次数为 $O_s(1)$，可消去全部这些极点。设
$$
 H_j(z)=\prod_{h=0}^{j-1}\frac{B_*(z+h)}{A(z+h)},\qquad
 T(z)=\prod_{h=0}^{K-1}A(z+h)B_*(z+h)T_0(z+h).
$$
迭代移位给 $f_b(z+j)=H_j(z)f_b(z)+r_{b,j}(z)$，其中 $T(z)/H_j(z)$ 与 $T(z)r_{b,j}(z)/H_j(z)$ 都是多项式，对 $0\le j\le K$ 成立。$\deg T=O_s(1)$，不随 $n$ 增长。

取 $P_b$ 之 $\mathbb Q$-线性张成空间的一组多项式基 $S_1,\ldots,S_k$，其中 $1\le k\le u$。移位行列式 $\det(S_i(z+j))_{0\le j<k,1\le i\le k}$ 非零。证明可把基变为次数互异，再把各移位行替换为逐阶前向差分。首项系数行列式成为这些互异次数的下降阶乘 Vandermonde 行列式。对从 $j=0$ 到 $k$ 的 $k+1$ 行取带符号余子式 $q_j(z)$，则 $\deg q_j\le kD$、$q_0 q_k\ne0$，且每个 $b$ 满足 $\sum_j q_j(z)P_b(z+j)=0$。因此
$$
 \sum_{j=0}^{k} q_j(z)\frac{T(z)}{H_j(z)} F(z+j)=C(z) \tag{9}
$$
对某个多项式 $C(z)$ 成立，左侧的系数次数至多 $d:=kD+\deg T$。这是将 $F$ 按 $f_b$ 分解后，所有 $f_b(z)$ 项由余子式关系相消的结果。

断言 $C\ne0$。若 $C=0$，则 $Y=F/\widehat R$ 与每个 $S_i$ 满足同一齐次余子式差分关系，因为 $H_j(z)=\widehat R(z+j)/\widehat R(z)$。用前 $k$ 个移位建立可逆线性系统，可以写 $Y(z+j)=\sum_i h_i(z)S_i(z+j)$ 对 $0\le j<k$ 成立，其中 $h_i$ 亚纯。由 $q_k\ne0$，该表示适用于第 $k$ 个移位。比较 $z$ 与 $z+1$ 的系统得 $h_i(z+1)=h_i(z)$。

取任一 $P_b\ne0$ 的本原轨道。它与其他分母的本原轨道不交。在该轨道两端足够远的点，移位行列式无零点，$Y$ 的各移位至多有单极点，因此 $h_i$ 在这些点至多有单极点。由周期性，在整个轨道上，每个 $h_i$ 的留数都是同一个常数 $c_i$。所以 $Y$ 的留数沿轨道等于同一个多项式 $\sum_i c_i S_i(x)$。实际上，$Y$ 的留数在正端等于 $P_b(x)$，在负端等于 $-P_b(x)$。两个无限点集分别推出该多项式恒等于 $P_b$ 和 $-P_b$，矛盾。这证得 $C\ne0$。

当 $D+d\le(n+1)s-2$ 时，求和测度的 $d$ 阶绝对矩存在。若全部 $\mathcal L(x^i)=0$ 对 $0\le i<d$ 成立，则沿 $z=iy$ 用 Cauchy 核有限展开得 $F(iy+j)=O(|y|^{-d-1})$。利用 (9) 的系数次数上界，右侧多项式 $C(iy)=O(|y|^{-1})$，与 $C\ne0$ 矛盾。由于 $V_j$ 的首项非零且次数为 $j$，故有 $\mathcal L(V_j)\ne0$ 对某个 $0\le j<d$ 成立。注意 $d\le uD+O_s(1)$，所以由 (5) 得到
$$
 \limsup_{n\to\infty}\frac{D+d}{n}\le \bigl((1+\eta)(\tau+1/2)(\beta')^2/c+o(1)\bigr)s, \tag{10}
$$
其中 $o(1)$ 按 $s\to\infty$ 计算。由 (2)，该系数 <1，故以上度数限制在大 $s$ 后取大 $n$ 时成立。

## 4. 实轴估计与矛盾

令 $K_n(t)=(t+1)_n/n!$，于是 $R_n(t)=t^{-s}K_n(t)^{-s}$ 对 $t>0$ 成立。在 $x=\pm(t+n/2)$ 上，完整二项式块的绝对值至多 $K_n(t)$。对剩余长度 $r$，其绝对值至多 $\binom{t+n}{r}\le\binom nr K_n(t)\le2^nK_n(t)$。最后一个带 $\binom nr$ 的不等式可将长度 $n$ 的积除以长度 $r$ 的积，利用剩余 $n-r$ 个因子之积至少为 $(n-r)!$。故 $|V_j(\pm(t+n/2))|\le2^n K_n(t)^{j/n+1}$。由已设正根，(7) 只需估计 $t>\tau n$ 的项。结合 (6)，对 $j<d$ 一致有
$$
 |\mathcal L(V_j)|\le \exp(O(n)+\log L_n+o_{s}(n))\,
 K_n(\tau n)^{-s+(D+d)/n+2}\,C_s,
$$
其中指数为负时用了 $K_n(t)$ 的单调性，以及 $\sum_{b,\theta,\nu}(\nu+\theta)^{-s}\le C_s<\infty$。固定 $s$ 后令 $n\to\infty$，有 $\log K_n(\tau n)/n\to I(\tau)$（Stirling 或 Riemann 和），且 $\log d_n/n\to1$（素数定理）。由 (10)，乘上 $A_0 d_n^s$ 后的对数上界除以 $sn$ 至多为
$$
 1-\left(1-(1+\eta)(\tau+1/2)(\beta')^2/c\right) I(\tau)+o(1).
$$
按 (2) 这是负的，所以对充分大的 $s$ 和随后充分大的偶数 $n$，至少一个 (8) 的非零整数绝对值小于一，矛盾。令 $\beta'$ 与 $\beta$ 逼近允许的上端并对 $\tau$ 取上确界，得到 (1)。例如 $\tau=7/5$、$\beta=5/8$、$\beta'=627/1000$、$\eta=1/2000$ 满足 (2)。
