# 从移动下端点起算的奇数 ζ 值无理数下界

记 $\mathfrak c=\zeta(2)\zeta(3)/\zeta(6)$。给定 $\varepsilon>0$，存在 $X_0(\varepsilon)$，使得对奇数 $s$、非负偶数 $\ell$ 及 $X=s/(\ell+1)\ge X_0(\varepsilon)$，有
$$
 \#\{j\in\{\ell+3,\ell+5,\ldots,s\}:\zeta(j)\notin\mathbb Q\}
 \  \ge (2\sqrt{\mathfrak c}-\varepsilon)
           \sqrt{\frac{X\log\log X}{\log X}}. \tag{1}
$$
这里 $\zeta$ 是经典 Riemann ζ 函数。取 $\ell$ 为使 $\ell+3\ge s^\gamma$ 的最小非负偶数，对每个固定 $0<\gamma<1$，得到 $[s^\gamma,s]$ 内至少
$$
 \left(\frac{2\sqrt{\mathfrak c}}{\sqrt{1-\gamma}}-\varepsilon\right)
 \sqrt{\frac{s^{1-\gamma}\log\log s}{\log s}}
$$
个奇数指标的 ζ 值无理。也可取下端点约为 $s/\log s$，得到数量下界的量级 $\sqrt{\log s\,\log\log\log s/\log\log s}$。以下证明延伸 Fischler、Lai、Sprang、Zudilin 的 Hankel 消元构造。所用新增步骤是对整个有理被加项取高阶除阶乘导数，同时对分数根增加重数。 [原论文](https://arxiv.org/html/2611.16156v1)

## 1. 整性和低指标消去

写 $r=\ell+1$、$S=s-\ell$。沿用原论文的集合及两个整数
$$
 \Psi_B=\{b\ge1:\varphi(b)\le B\},\quad
 \mathcal Z_B=\{a/b\in(0,1):b\in\Psi_B,\ (a,b)=1\},\quad A_1(B), A_2(B).
$$
其中 $A_1=\prod_{b\in\Psi_B} b^{\varphi(b)}$，$A_2=\prod_{b\in\Psi_B}\prod_{p\mid b}p^{\varphi(b)/(p-1)}$。令 $H=r|\mathcal Z_B|$。对正偶数 $n$ 定义
$$
 R_n(t)=(A_1A_2)^{nr}(n!)^{S-H}
      \frac{\prod_{\theta\in\mathcal Z_B}(t+\theta)_n^{r}}
           {(t)_{n+1}^{S}},\quad D_n=(n+1)S-nH,
 \qquad \widehat R_n(t)=R_n(t-n/2).
$$
取 $S>H$，具体参数在第 4 节给出。反射 $\theta\mapsto1-\theta$、$n$ 偶及 $S$ 奇给出 $\widehat R_n(-t)=-\widehat R_n(t)$。记 $\partial^{[j]}=\partial^j/j!$。若窗口内的无理指标组成的集合 $I$ 小于 $|\Psi_B|$，可选整数权 $w_b$，并非全零，满足 $\sum_b w_b b^j=0$ 对每个 $j\in I$ 成立。令 $A_0$ 为窗口内其余 ζ 值的公共分母。令
$$
 \mathcal L_n(U)=A_0\sum_{b\in\Psi_B}w_b\sum_{a=1}^{b}\sum_{v\ge0}
     \partial_t^{[\ell]}\left[R_n(t)\{U(t+n/2)+U(-t-n/2)\}\right]_{t=v+a/b}.
 \tag{2}
$$
以下始终用 $\deg U\le D_n-2$，因此原有理被加项已有 $O(t^{-2})$ 衰减。

设 $d_n=\operatorname{lcm}(1,\ldots,n)$。若 $d_n^j\partial^{[j]}U(k)\in\mathbb Z$ 对所有整数 $k$ 和 $j\ge0$ 成立，则 $d_n^s\mathcal L_n(U)\in\mathbb Z$。为证此事，先对 (2) 中导数以前的有理函数作部分分式，记 $(t+k)^{-i}$ 的系数为 $a_{i,k}$，其中 $1\le i\le S$、$0\le k\le n$。有
$$
 d_n^{S-i}a_{i,k}\in\mathbb Z. \tag{3}
$$
可直接验证这一点。在 $t=-k$，块 $n!(t+k)/(t)_{n+1}$ 的值为带符号的二项式，展开中每多取一阶只引入整除 $d_n$ 的分母。对 $\theta=a/b$（既约），块
$$
 \frac{\prod_{h=0}^{n-1}(b(t+h)+a)}{n!}
 \prod_{p\mid b}p^{\lfloor n/(p-1)\rfloor}
$$
的第 $j$ 个 Taylor 系数乘 $d_n^j$ 也为整数。对 $p\mid b$，外因子已覆盖 $v_p(n!)$。对 $p\nmid b$，每个 $p^u\le n$ 至少整除 $\lfloor n/p^u\rfloor$ 个原线性因子在整数点的值。取第 $j$ 阶系数至多从该计数去掉 $j$ 项，损失由 $d_n^j$ 覆盖。权 $(A_1A_2)^{nr}$ 含有全部此类块的整数正规化因子。因而对去掉 $(t+k)^{-S}$ 后的乘积取第 $S-i$ 阶系数即得 (3)。

取 $\ell$ 阶导数后，极点阶 $i$ 移到 $h=i+\ell$，对应系数为 $a'_{h,k}=\binom{i+\ell-1}{\ell}a_{i,k}$。于是 $d_n^{s-h}a'_{h,k}$ 仍为整数。反射使偶数 $h$ 的 ζ 系数为零。因导数以前的有理函数是 $O(t^{-2})$，$\sum_k a_{1,k}=0$，故 $h=\ell+1$ 的系数也为零。对于 $\ell=0$，同一留数恒等式同时消去 Hurwitz 和中的对数项。因此只剩 $\ell+3,\ell+5,\ldots,s$。Hurwitz 乘法式把 $\sum_{a=1}^b\zeta(h,a/b)$ 化为 $b^h\zeta(h)$，并由 $w_b$ 消去 $I$ 中各项。

剩下的有理边界项是 $a'_{h,k}/(u+a/b)^h$ 的有限和，其中 $0\le u<k\le n$。这也包括 $\ell=0$ 时先利用留数和为零再作有限平移所得的边界。如果 $a=b$，分母底数在 $[1,n]$。如果 $a<b$，则 $t_0=-k+u+a/b$ 是 $R_n$ 的至少 $r=\ell+1$ 重零点，所以导数后的被加项在该处仍为零。固定素数 $p$。在 $v_p(u+a/b)\le v_p(d_n)$ 时，(3) 直接保证整性；若严格反向，则每个 $k'\ne k$ 满足
$$
 v_p(t_0+k')=v_p(k'-k)\le v_p(d_n).
$$
用导数后在 $t_0$ 的精确零点，把整个 $k$ 极点部分表达为其余极点部分的负和。乘 $d_n^s$ 后后者为 $p$-整。于是所有边界项按极点分组后为整，证得所述整性。

令 $\Delta_{n,m}=\det_{0\le i,j<m}\mathcal L_n(t^{i+j})$。写 $F_i=n!^{\lfloor i/n\rfloor}(i-n\lfloor i/n\rfloor)!$。首项为 $1/F_i$ 的 $(t)_i/F_i$ 可拆成若干长度至多 $n$ 的归一化连续因子块，上面的 Taylor 系数论证适用于这些块及其乘积。故当 $2m\le D_n$ 时
$$
 J_{n,m}=\frac{d_n^{sm}}{\prod_{0\le i<m}F_i^2}\Delta_{n,m}\in\mathbb Z. \tag{4}
$$

## 2. 带导数的 Hankel 非零性

设 $\mathcal X=\mathbb Z+(\mathcal Z_B\cup\{1\})$、$w(x)=\sum_{bx\in\mathbb Z}w_b$，其中只对 $b\in\Psi_B$ 求和。权 $w(x)$ 偶且以 1 为周期。令 $\epsilon_n(x)=1$ 若 $x>n/2$、$-1$ 若 $x<-n/2$，其余为零。对在外部格点附近正则且增长合适的 $P$，可将 (2) 写成
$$
 \mathcal L_n(P)=A_0\sum_{x\in\mathcal X,\ |x|>n/2}\epsilon_n(x)w(x)
  \partial_x^{[\ell]}[\widehat R_n(x)P(x)]. \tag{5}
$$
确实，负支与正支的反射求和给出式 (2) 中的 $P(-t-n/2)$。这里 $\ell$ 偶，反射导数不再产生符号。

定义
$$
 \begin{aligned}
 T(z)&=(z-n/2)^r(z+1+n/2)^r,\\
 A(z)&=T(z)(z+1+n/2)^S\prod_{\theta\in\mathcal Z_B}(z+\theta-n/2)^r,\\
 B_*(z)&=T(z)(z-n/2)^S\prod_{\theta\in\mathcal Z_B}(z+\theta+n/2)^r,
 \end{aligned}
$$
则 $A(z)\widehat R_n(z+1)=B_*(z)\widehat R_n(z)$，且两多项式的次数为 $d=S+H+2r$。将 (5) 中的下标由 $x$ 改为 $x-1$ 后得到移位恒等式
$$
 \mathcal L_n(A(t-1)P(t-1))=\mathcal L_n(B_*(t)P(t)). \tag{6}
$$
在左右都处于相同外支的格点，该恒等式来自有理函数恒等式。在正端跨界，改换下标后出现的新增格点为 $y=n/2-\theta$，$\theta\in\mathcal Z_B\cup\{0\}$。此时 $\widehat R_n(y+1)$ 正则，$A(y)$ 有至少 $r$ 重零。负端失去的格点是 $y=-n/2-\theta$，$\theta\in\mathcal Z_B\cup\{1\}$，此时 $\widehat R_n(y)$ 正则，$B_*(y)$ 有至少 $r$ 重零。$T$ 特别覆盖两个整数跨界点。故这些点的第 $\ell$ 阶导数全为零。

在 $D_n>d$ 时令 $f(z)=\mathcal L_n((z-t)^{-1})$。外部格点离散，且 (5) 中每个固定阶的 $\widehat R_n$ 导数在尾部为 $O(|x|^{-D_n})$ 或更小，所以展开局部正规收敛。用 (6) 和多项式差商得到
$$
 A(z)f(z+1)-B_*(z)f(z)=C_*(z), \tag{7}
$$
其中 $C_*(z)=\mathcal L_n((A(z)-A(t-1))/(z+1-t)-(B_*(z)-B_*(t))/(z-t))$ 为次数至多 $d-1$ 的多项式。式 (6) 在此用于 $P(t)=(z-t)^{-1}$，相关项含至多 $d$ 次多项式因子及一个 Cauchy 分母，故绝对收敛。

式 (7) 没有有理解。如果 $f_*$ 是有理解，则 $(f-f_*)/\widehat R_n$ 以 1 为周期。对足够大的外部格点 $x$，$\widehat R_n(x)\ne0$，且来自该格点的 $f$ 的完整极部为
$$
 A_0\epsilon_n(x)w(x)
 \sum_{j=0}^{\ell}\frac{\partial^{[j]}\widehat R_n(x)}{(z-x)^{\ell-j+1}}.
$$
除以 $\widehat R_n(z)$ 后，极部只剩 $A_0\epsilon_n(x)w(x)(z-x)^{-\ell-1}$，因为上面的和正是 $\widehat R_n(z)/(z-x)^{\ell+1}$ 的极部。取最大的 $b_0$ 使 $w_{b_0}\ne0$。在两点 $x_\pm=\pm K+1/b_0$ 上，$w(x_\pm)=w_{b_0}$，其中 $K$ 是足够大的正整数。这两点可避开 $f_*/\widehat R_n$ 的所有极点。最高极部系数相反且非零，同 1 周期性矛盾。

现取正整数 $M$、$N=M+d-1$，满足 $2N\le D_n$。若前 $N$ 行前 $M$ 列的 Hankel 矩阵列秩小于 $M$，有非零多项式 $Q$ 满足 $\deg Q<M$ 与 $\mathcal L_n(Qt^i)=0$（$0\le i<N$）。置 $P(z)=\mathcal L_n((Q(z)-Q(t))/(z-t))$，则
$$
 Q(z)f(z)-P(z)=z^{-N}\mathcal L_n\left(Q(t)t^{N-1}\frac{t}{z-t}\right)=o(y^{-N})
$$
当 $z=iy$ 或 $1+iy$、$y\to+\infty$ 时成立。详细地，分配 Taylor 导数后，$\widehat R_n(t)Q(t)t^{N-1}$ 及其固定阶导数在格点尾部均为 $O(|t|^{-2})$。$t/(z-t)$ 在实轴一致有界，而它的第 $j\ge1$ 阶除阶乘导数为 $z/(z-t)^{j+1}$，也一致有界。这些函数在每个固定格点都趋于零，故可对 (5) 用支配收敛。

由于 $N\ge d+\deg Q$，将最后一个小量代入 (7) 并清除 $Q(z)Q(z+1)$，得到一个沿虚轴趋零的多项式，故 $P/Q$ 是 (7) 的有理解，矛盾。矩形矩阵因而满列秩。按原论文引理 5.3 的纯 Hankel 秩论证，存在 $M\le m\le N$ 使 $\Delta_{n,m}\ne0$。 [Hankel 秩引理](https://arxiv.org/html/2611.16156v1#S5.SS1)

## 3. 实轴上的行列式界

置 $W=2r(|\mathcal Z_B|+1)$、$v_i=\lfloor i/W\rfloor$。对每个 $i$ 选首一多项式 $V_i(x)$，在每个 $x=\pm(n/2+v+\theta)$（$0\le v<v_i$，$\theta\in\mathcal Z_B\cup\{1\}$）放置 $r$ 重零，剩余次数用 $x$ 的幂补足。由于 $r>\ell$，$\partial^{[\ell]}[\widehat R_nV_iV_j]$ 在 $v<\max(v_i,v_j)$ 的格点为零。

固定参数 $s,\ell,B$，取 $\delta>0$ 小于所有正格点到 0 的最小距离的一半，且 $\delta<1/4$。对正格点 $x=n/2+t$ 且 $v\ge v_i$，其圆盘上 $|V_i(z)|\le (x+\delta)^i\le(n+t)^i$。这是因为每对实根 $\pm a$ 满足 $a\le x$，从而 $|z^2-a^2|\le x^2-a^2+2x\delta+\delta^2\le (x+\delta)^2$。同一圆盘上有
$$
 |\widehat R_n(z)|\le C_1(A_1A_2)^{nr}e^{Hn}
                            \left(\frac{n}{n+t}\right)^{D_n}, \tag{8}
$$
其中 $C_1$ 与 $n,t$ 无关。用分子的 $(n+t+\delta)^{nH}$ 上界，及 $(t-\delta)_{n+1}\ge c_1 n!(1+(t-\delta)/n)^{n+1}$ 作为分母每块的下界，即得到 (8)。把 $n+t\pm\delta$ 换为 $n+t$ 只引入 $\exp(O_{s,\ell,B}(1))$，而 $(n!)^{-H}\le e^{Hn}n^{-Hn}$。Cauchy 导数估计再引入固定因子 $\delta^{-\ell}$。

据此用 Cauchy–Schwarz 控制每个 $|\mathcal L_n(V_iV_j)|$，所用第 $i$ 行平方范数的上界为
$$
 C_2(A_1A_2)^{nr}e^{Hn} n^{2i}
       \sum_{v\ge v_i}\left(1+\frac vn\right)^{-(D_n-2i)},
$$
其中有限个 $a,b$、权重与反射已吸收到 $C_2$。若 $m/n\to C$、$2C<S-H$，令 $E=(S-H)n-2m$。积分比较和 $1+v_i/n\ge(i+1)/(Wn)$ 使最后的和至多为 $C_3(Wn/(i+1))^E$。乘积行界与 $\log m!\ge m\log m-m$ 给出 $\Delta_{n,m}$ 的上界。再用 $d_n\le e^{2n}$ 及 $\log F_i\ge i\log n-i-n$ 代入 (4)，得到
$$
 \limsup_{n\to\infty}\frac{\log|J_{n,m}|}{n^2}
 \le C r\log(A_1A_2)+C^2+(2(s+1)+H)C
             -C(S-H-2C)\log\frac C{\mathrm e W}. \tag{9}
$$
首一基的变换矩阵行列式为 1。行列式展开中的 $m!$ 和各固定常因子的增长均为 $\exp(o(n^2))$。

## 4. 参数选择

取 $0<\eta<1$、$B=2(1-\eta)\mathfrak c^{-1/2}\sqrt{X\log\log X/\log X}$、$C=s/\log\log X$。原论文第 2 节给出 $|\Psi_B|\sim\mathfrak c B$、$|\mathcal Z_B|\le B^2-1$，并且
$$
 \log(A_1A_2)=(\mathfrak c/2+o(1))B^2\log B.
$$
所以 $S/s\to1$、$H/s\to0$、$2C/s\to0$，并有
$$
 r\log(A_1A_2)=((1-\eta)^2+o(1))s\log\log X,
 \qquad \log\frac C{\mathrm e W}\ge(1-o(1))\log\log X.
$$
因此 $X$ 充分大时 (9) 右边为负。上述小量只需要 $X\to\infty$。在每组 $(s,\ell,B)$ 固定后，令偶数 $n\to\infty$；用第 2 节取 $M=\lceil Cn\rceil$，从而得到 $m/n\to C$ 且 $J_{n,m}$ 为非零整数，矛盾。故窗口中的无理值至少有 $|\Psi_B|$ 个。按 $\varepsilon$ 选取 $\eta$ 后即得 (1)。 [欧拉函数计数和正规化因子的估计](https://arxiv.org/html/2611.16156v1#S2)

## 5. 移动窗口的次阶项

对任意固定 $\eta>0$，令 $L=\log X$、$u_0=\log L$。对充分大的 $X=s/(\ell+1)$，同一个窗口的下界还可写成
$$
 2\sqrt{\mathfrak c}\sqrt{\frac{X}{L}\left(u_0-2\log u_0-2-\log 4-\eta\right)}.
 \tag{10}
$$
把第 3 节的 Cauchy 估计与[逐行实估计及欧拉函数计数余项](odd-zeta-count-refinement.md)合并即可。令 $K=|\mathcal Z_B|+1$、$A_*=A_1A_2$。选取更小的固定 $\delta$，使 $t-\delta\ge t/2$，并且 $\theta+\delta\le1$ 对所有 $\theta\in\mathcal Z_B$ 成立。在正格点的圆盘上，每个分子块至多 $(t+1)_n$；分母每块至少 $(t-\delta)_{n+1}$。以 $\prod_{j=1}^n(t+j)$ 替代 $\prod_{j=1}^n(t+j-\delta)$ 的对数误差为 $O(\log(n+1))$，对全部 $t\ge\min(\mathcal Z_B\cup\{1\})$ 一致。这给出
$$
 |\widehat R_n(z)|\le A_*^{nr} t^{-S} n^{O_{s,\ell,B}(1)}\exp\left(-(S-H)n I(t/n)\right),
 \quad I(x)=(1+x)\log(1+x)-x\log x .
$$
逐行多项式估计保持 $(t+n/2+\delta)^i$，Cauchy 导数只引入 $\delta^{-\ell}$。同一单调性证明适用于 $2(i/n)<S-H$，而 $t^{-S}$ 可和。把行截止点保留到 Riemann 积分里，得到归一化实指数的上界
$$
 \begin{split}
 C r\log A_*+sC+C^2-2\int_0^C\{u\}\log\{u\}\,du
 &+2\int_0^C u\log(1/2+u/(2rK))\,du\\
 &-(S-H)\int_0^C I(u/(2rK))\,du .
 \end{split}
$$
其中 $sC$ 仍来自 (4) 的清分母指数，$S-H$ 来自实轴上的有理核。取
$$
 B^2=\frac{4X}{\mathfrak c L}\left(u_0-2\log u_0-2-\log4-\frac\eta2\right),\qquad C=\frac{s}{u_0}.
$$
则 $Y=C/(2rK)\sim L/(4u_0^2)$，$r\log A_*/s=\log A_*/X=u_0-2\log u_0-2-\log4-\eta/2+o(1)$。此外 $((\ell+H)/s)\log Y=o(1)$，因为 $\ell/s\le1/X$、$H/s=|\mathcal Z_B|/X=O(u_0/L)$。用实积分平均值 $\int_0^1 I(Yv)\,dv=\log Y+o(1)$ 以及 $2\int_0^1 v\log(1/2+Yv)\,dv=\log Y-1/2+o(1)$，上界除以 $sC$ 等于 $-\eta/2+o(1)$。第 1–2 节保证沿某个 $m=Cn+O_{s,\ell,B}(1)$ 的序列，行列式归一化后为非零整数，遂得矛盾。最后，$|\Psi_B|=\mathfrak c B+O(B L^{-1/3})$ 对下界平方中括号的误差是 $o(1)$，由余留的 $\eta/2$ 吸收。给定 $s,\ell$ 后先令 $n\to\infty$，最终所有用于选取窗口的误差都趋于零于 $X\to\infty$。
