# 跨包内容关于次数截断的凸性

固定素数 $p$、互异整数值节点 $y_i\in\mathbb Z_p$ 和原始方向 $\ell_i$，记 $R$ 为根行数。令 $M_D\subseteq\mathbb Z_p^R$ 是次数至多 $D$ 的向量多项式 $P$ 的评价 $(\ell_iP(y_i))_i$ 所张的格。令 $L=M_{R-1}$。完整次数的有理秩是 $R$，而按模 $p$ 的包作整 CRT，$L$ 正是各包完整评价格的直和。故 $L/M_D$ 的扭子给出独立于逐包内容的跨包赋值。

记 $\mathcal A(v)_i=y_i v_i$。由 $\Phi(Y)=\prod_i(Y-y_i)$ 首一，乘 $Y$ 后可以模 $\Phi$ 以整系数降到次数 $<R$，故 $\mathcal A L\subseteq L$。另外
$$
M_{D+1}=M_D+\mathcal A M_D .
$$
从而 $\mathcal A$ 诱导满射 $M_D/M_{D-1}\twoheadrightarrow M_{D+1}/M_D$。这里取 $M_{-1}=0$。

给定任意精度 $P\ge1$，定义
$$
F_P(D)=\operatorname{length}_{\mathbb Z_p} L/(M_D+p^P L).
$$
因 $p^P L$ 对 $\mathcal A$ 不变，同一满射适用于这些模 $p^P$ 的商。于是
$$
 F_P(D-1)-F_P(D)\ \ge\ F_P(D)-F_P(D+1)\ \ge0.
$$
即 $F_P$ 关于次数是非增的离散凸函数。等价地，累计被生成的 $p$-进长度是凹的。若 $M_D$ 已有秩 $R$，则 $F_P(D)=\sum_i\min(P,e_i(D))$，其中 $e_i(D)$ 是真实跨包 Smith 指数。故让 $P\to\infty$，完整跨包赋值在满秩的次数段仍为离散凸函数。若有一般秩亏，缺少的每个秩在 $F_P$ 中按长度 $P$ 计入。

此式可插值传递任何两组已知的次数—精度上界。若 $D_0\le D\le D_1$ 且 $F_P(D_1)=0$，则
$$
F_P(D)\le\frac{D_1-D}{D_1-D_0}F_P(D_0)
\qquad(D_0<D_1).
$$
饱和的最早次数与 $P\ge1$ 无关：满射模 $p$ 后由 Nakayama 引理立即在 $L$ 中满射。若一个增量为零，则整个 $\mathcal A$ 生成过程已经稳定，之后不再增长。

注意上述凸性是**各层的累计长度**，不是单个 $p^P$ 层的秩亏一定凸。它没有独自给出随 $B$ 增长的早端上界 $F_P(D_0)$；这是用于把这类早端控制传递到实际次数的确定结构。
