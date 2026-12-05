# 静态消元格与真实相对商的内在截顶

设 $\mathcal S\subseteq[2,B]$ 对大于一的约数封闭，$I$ 是 $r$ 个互异正奇消元指标，$p$ 为奇素数，$T=p^k$。设 $D\ge\max_{d\in\mathcal S} n_d$，其中 $n_d=T\varphi(d)$。令 $\Lambda_D$ 为在 $Y=x^2$、$x\in\mathbb Z_p$ 上整值的平方次数至多 $D$ 的多项式格。使用[第 43 轮的真实约分分母坐标](odd-zeta-count-round43-own-remainder.md)，各轨道只观察自己的多项式，消元的列为 $w_d=(J_i(d))_{i\in I}$，消元映射为 $C$。

记 $H,U$ 分别为全部紧致根、全部自身根的真核，并设 $A=C(U)$、$M=C(H)$、$Q=C(U\cap H)$、$F=A\cap M$。真正的相对商是 $R=F/Q$。定义两个只含静态 Jordan 列的格

$$
L_c=\sum_{p\nmid d}\mathbb Z_p w_d,\qquad L=\sum_d\mathbb Z_p w_d.
$$

若有至少 $r$ 个 $p$ 单位尺度，$L_c$ 满秩。原因是 $p$ 单位尺度集仍向下封闭，其 Jordan 矩阵与原广义 Vandermonde 矩阵的列格等价。令 $\sigma=\operatorname{length}(L/L_c)$，并令 $e$ 为杀死 $L/L_c$ 所需的最小 $p$ 指数。二者均不依赖窗宽。

## 1. 余项压缩的全部损失只来自静态缺口

从紧致列中取 $L_c$ 的一组基 $\{w_h:h\in P\}$。这样的列子集存在，因为生成矩阵模 $p$ 在自身格 $L_c$ 上满秩。也可用非零子式的最小 $p$ 赋值来选择。设 $\pi$ 为在这些基方向上的逐分量真根余项，即以每条 $h$ 轨道的真根多项式为除数。它是域上的多项式操作，余项无需预设整值。

写 $E_C=L\otimes\Lambda_D=C(\bigoplus_d\Lambda_D)$，$E_c=L_c\otimes\Lambda_D$，$K=\ker\pi\cap E_C$，$K_c=K\cap E_c$。在紧致列基中，一个 $K_c$ 元素恰由 $r$ 个故意在对应真根上消失的整值多项式组成。在各个枢轴轨道输入这些多项式，其它轨道为零，便得到同一元素，且输入属于 $U\cap H$。因此 $K_c\subseteq Q$。没有执行多项式整值除法，也无须对真根因子估计反向清分母。

自然映射

$$
f:R=F/Q\longrightarrow R_{\rm rem}=(\pi A\cap\pi M)/\pi Q
$$

的核是 $(K\cap F)/(K\cap Q)$。对目标侧，取 $a\in A,m\in M$ 实现同一个余项，然后取 $a-m$ 的类，给出

$$
\operatorname{coker} f\hookrightarrow K/((K\cap A)+(K\cap M)).
$$

确实，换取 $a,m$ 改变的只是分母，减掉一个 $Q$ 的公共代表不影响差。若差在分母，则可改取两个代表使其相等，便来自 $F$。再由 $K_c\subseteq K\cap Q\subseteq K\cap F\subseteq (K\cap A)+(K\cap M)$，得到

$$
\operatorname{length}(\ker f)+\operatorname{length}(\operatorname{coker} f)
 \le\operatorname{length}(K/K_c)\le (D+1)\sigma.
$$

最后一步来自 $K/K_c\hookrightarrow E_C/E_c\simeq(L/L_c)^{D+1}$。同样，核和余核均被 $p^e$ 杀掉，内在任意截顶的长度差绝对值至多 $(D+1)\sigma$，由先取 $f$ 的像再对两条正合列模 $p^P$ 得到。这里的误差统一于真实根间距及素数。它只受静态格控制。

特别是若 $L=L_c$，余项约化为整同构，而且 $A=E_C$，故 $R=M/Q$。连续高奇指标的向下封闭主元构造满足此条件。一般只需 $L_c$ 的列基，主元无需向下封闭。

## 2. 自身因子可以在内在截顶里直接省掉

设 $K_0$ 为所有紧致轴用真实根核、自身轴为零的消元像。对每个 $p\mid d$ 记 $m_d=D-n_d$，以及常数项为一的真实自身因子 $U_d$。置

$$
 M=K_0+\sum_{p\mid d}w_d\Lambda_D,\qquad
 Q=K_0+\sum_{p\mid d}w_d U_d\Lambda_{m_d},\qquad
 Q^-=K_0+\sum_{p\mid d}w_d\Lambda_{m_d}.
$$

由于 $E_c\subseteq A$，有 $p^eM\subseteq F$。若 $a=v_p(d)$，第 43 轮给出 $U_d-1\in p^{k+3a-\mathbf1_{p=3}}\mathbb Z_p[Y]$。对 $q\in\Lambda_{m_d}$，因总次数仍在 $D$ 内，

$$
w_d(U_d-1)q\in p^{k+3a-\mathbf1_{p=3}} w_d\Lambda_D\subseteq p^{k+3a-\mathbf1_{p=3}}M.
$$

这一包含在 $M$ 内成立，因而可以转到 $F$ 内的截顶。若自身轴非空，记 $b=\min_{p\mid d}(k+3v_p(d)-\mathbf1_{p=3})$。当 $b\ge e$，$Q^-\subseteq F$。对 $1\le P\le b-e$ 有 $Q+p^P F=Q^-+p^P F$，故以原始商的内在精度得到

$$
R/p^P R=(F/Q^-)/p^P(F/Q^-).
$$

此处的嵌入核不会把环境精度误当成内在精度。少掉的 $e$ 层来自静态格。若 $e=0$，所有 $P\le k+3$（$p\ge5$）自动适用。

## 3. 更深时的双向因子计数比较

若 $a=v_p(d)$，置 $n=k+a$。将 $U_d=1+\sum_{j\ge1}u_jY^j$。对 $1\le j\le n_d$ 有

$$
v_p(u_j)\ge c_{d,j}:=2aj+
\begin{cases}
n,&p-1\nmid2j,\\
\max(0,n-1-v_p(j)),&p-1\mid2j.
\end{cases}
$$

把 $u_j/((-1)^j d^{2j})$ 写成分子倒平方的第 $j$ 个初等对称和。每个模 $p^n$ 单位类出现 $\varphi(d/p^a)$ 次，乘单位 $g$ 置换这些类，初等和同余于其 $g^{-2j}$ 倍。这给出第一分支。其次所有幂和均在 $p^{n-1}\mathbb Z_p$，在 Newton 恒等式里除去 $j$ 得第二分支，再用初等和为整。

假设 $b\ge e$，定义 $\lambda_d(P)$ 为所有满足 $c_{d,j}<P+e$ 的 $j$ 的最大值，空集用零。令 $N_P(X)=\dim_{\mathbb F_p}(p^{P-1}X/p^P X)$，包括自由因子的贡献，则

$$
\big|N_P(R)-N_P(F/Q^-)\big|\le\sum_{p\mid d}\min\{\lambda_d(P),\,m_d+1\}.
$$

在 $\Lambda_{m_d-\lambda_d(P)}$ 上乘 $U_d$ 与把它截到次数 $\lambda_d(P)$ 后再乘，在 $F/p^PF$ 中同像。超出的项在 $p^{P+e}M\subseteq p^P F$。截断乘积留在 $\Lambda_{m_d}$；取其前 $m_d-\lambda_d(P)+1$ 个整数值 Mahler 坐标，其矩阵模 $p$ 为恒等，故像在 $\Lambda_{m_d}$ 中是一个直和项。这样真模型的每条自身轴与参考轴共享一组关系，两边各只需额外添加至多 $\min\{\lambda_d(P),m_d+1\}$ 个关系。对同一个模 $p^P$ 的商添加 $s$ 个关系，最深层只能减少至多 $s$ 个维度，因为交上的子模仍至多 $s$ 个生成元。结论随之成立。对截顶总长度也有同一右边乘 $P$ 的上界。

这给的是实际内在因子数的双向误差。要用到计数提阶，仍需控制参考模型的高阶因子，或找到它与真模型误差相比足够大的稳定部分。

## 4. 任意混合指标下静态缺口可以很大

取 $p=5$、$\mathcal S=\{2,3,5\}$、$I=\{1,1+4\cdot5^m\}$，$m\ge1$。消元行改成第一行与第二行减第一行后，紧致列的第二项都可被 $5^{m+1}$ 整除，除后模 5 与第一项组成的两列分别为 $(1,1)$、$(2,3)$。这个行列式是单位，故 $L_c=\mathbb Z_5\oplus5^{m+1}\mathbb Z_5$。自身列 $J_i(5)$ 的第二项 $5(5^{4\cdot5^m}-1)$ 恰有一层，故 $L=\mathbb Z_5\oplus5\mathbb Z_5$，$e=\sigma=m$。

因此任意指数下的静态缺口无法只由 $B,p,r$ 统一界定。这个例子使用增长很快的指标。实际计数中的指标还有全局上界 $s$，大规模下怎样利用该上界仍是独立问题。

## 5. 整数值格精确复算

[核验器](../checks/odd-zeta-count-round44-static-remainder-check.py)以偶整数值 Newton 基作精确有理格消元，检查了 1,220 个自身因子系数的加权赋值下界及 $1\le m\le5$ 的静态缺口。对 $(p,T,D)=(5,1,6)$、尺度 $\{2,3,5\}$、指标 $I=\{1,101\}$，真实相对商的首四个截顶长度均为 1，较小次数参考商也同样；直接压成紧致余项后的商为零。这里 $\sigma=e=2$，实际展示了非单位静态格下可能丢失因子。单位静态格对照例在多个精度上给出相等的商长度。

## 6. 余数分布均衡的混合指标也没有静态缺口

假定尺度族含 $2,\ldots,M$，且 $2M<p^2$。按 $i=a+(p-1)b$ 分组，其中 $a$ 取 $1,3,\ldots,p-2$。每组有 $r_a$ 个指标，假定同组的 $b\bmod p$ 互异。令 $m_* =\max_a r_a$，并假定 $\min I\ge m_*$。对每个 $1\le\rho\le(p-1)/2$，在 $2\le m\le M$ 中的相反剩余类 $m\equiv\pm\rho\pmod p$ 至少有 $m_*$ 个点。再假定至少一个 $\rho\ne1$ 的纤维有 $m_*+1$ 个点且含两个符号。则 $L=L_c$。例如 $M\ge p$、$p\ge5$ 且 $m_*\le2\lfloor M/p\rfloor-2$ 时，纤维假设成立。这个条件允许指标间隔和各组人数不同。若所有指标小于 $p(p-1)$，同组的 $b$ 互异自动成立。

证明用原消元列 $m^i-1$。令 $q_p(m)=(m^{p-1}-1)/p$（$p\nmid m$）。在一组固定的 $a$ 中，矩阵 $\bigl(\binom b j\bigr)_{b,0\le j<r_a}$ 的行列式为 $p$ 进单位，因为 $b$ 互异且各 $j!$ 均是单位。用其逆作行变换，再除掉第 $j$ 行的 $p^j$。展开 $m^i=m^a(1+p q_p(m))^b$ 得，对所有 $p$ 单位列，这些归一行都整，其模 $p$ 元素为

$$
m^a-1\quad(j=0),\qquad m^a q_p(m)^j\quad(1\le j<r_a).
$$

常数项由同一矩阵的第零列处理。对 $p\mid m$，$\min I\ge m_*$ 使幂项归一后全部消失模 $p$，而第零行的常数减项仍为 $-1$。因此全体原尺度列都在同一个归一整框架内。

若这些行的某个模 $p$ 线性组合在 $2,\ldots,M$ 中全部紧致列为零，写成 $\sum_a m^a f_a(q_p(m))-c=0$，其中 $\deg f_a<r_a$，$c$ 为第零行系数之和。对固定 $\rho$，写 $m=|\rho+pt|$；因 $a$ 奇且 $q_p$ 对符号不变，得到

$$
\sum_a \rho^a f_a(q_p(\rho)-t/\rho)=c\,\operatorname{sgn}(\rho+pt)\pmod p.
$$

这里 $q_p(\rho+pt)\equiv q_p(\rho)-t/\rho\pmod p$ 由二项式展开而来。$2M<p^2$ 保证同一纤维的 $t$ 模 $p$ 互异。取有两个符号且不含被排除的 $m=1$ 的纤维；其 $t$ 为连续整数，右边是一段阶跃。若 $c\ne0$，相邻差在除转换点以外的至少 $m_*-1$ 个点为零，在转换点非零。左边相邻差次数至多 $m_*-2$；当 $m_*=1$ 左边恒为零。这排除 $c\ne0$。

于是在每个纤维左边都是至少 $m_*$ 个根的次数小于 $m_*$ 的多项式。其各次系数在所有 $\rho$ 上为零。除以 $\rho$ 后，这些关系是变量 $\rho^2$ 上次数至多 $(p-3)/2$ 的普通多项式，在 $(p-1)/2$ 个不同平方上为零，故每个 $f_a$ 都为零。紧致列模 $p$ 满秩，从而整生成整个归一方向格。原列到 Jordan 列的整单位三角变换分别保持紧致列格及全部列格，结论随之成立。

对 $M=\lfloor.43B\rfloor$ 及 $p^2$ 大于两倍尺度上界和指标范围的稠密模型，可据此把均衡的非连续指标纳入无损内在比较。要覆盖任意混合指标，还要解决某些奇余数类中指标集中这一情形。

同一核验器在 $(p,B,M)=(23,168,72)$ 复算一组非连续混合指标。直接归一原消元列，逐列核对费马商表达及自身列归一，最后在紧致尺度上作有限域消元。
