# 增加截断素数时常数公式的统一收敛

本说明针对全分格计数公式中的欧拉算术量。对有限截断素数集 $A$，令 $X_p$ 独立且 $\Pr(X_p=1)=1/p$，并记

$$
F_A=\prod_{p\in A}(1-1/p)^{X_p},\qquad F=\prod_p(1-1/p)^{X_p}.
$$

有限整除型的密度由 CRT 给出。由于 $\mathbb E(1/F_A)=\prod_{p\in A}(1+1/[p(p-1)])\le \mathrm e$，$F>0$ 几乎处处成立，且 $\mathbb E(1/F)\le\mathrm e$。令 $G=\mathbb E(1/F)$。对 $0<c\le1$，令 $U_A=\min(1/c,1/F_A)$。计数公式的三个量除以相应的 $c,c^2,c^3$ 后是

$$
C_A^*=\mathbb E U_A,\qquad Z_A^*=\tfrac12\mathbb E(F U_A^2),\qquad W_A^*=\tfrac13\mathbb E(F^2U_A^3).
$$

这三个式子直接还原到有限遮盖的矩，因 $F/F_A$ 与 $F_A$ 独立，而 $\mathbb E F=6/\pi^2$，$\mathbb E F^2=\prod_p(1-2p^{-2}+p^{-3})$。原式中的 $\psi$ 只乘奇素数。素数 2 的二阶因子是 $5/8$，故 $(5/24)\psi=(1/3)\mathbb E F^2$。

## 尾部变化界

设 $A\subset A'$，后一集合允许是全部素数。记 $S(A,A')=\sum_{p\in A'\setminus A}1/[p(p-1)]$。则

$$
0\le \mathbb E(U_{A'}-U_A)\le \mathbb E(1/F_{A'}-1/F_A)\le \mathrm e^2 S(A,A').
$$

末步将逆积期望因子化，并用 $e^s-1\le es$（$0\le s\le1$）。另外 $F U_{A'}\le1$。由差平方与差立方得

$$
0\le \Delta Z^*\le\mathbb E(U_{A'}-U_A),\qquad
0\le\Delta W^*\le\mathbb E(U_{A'}-U_A).
$$

这些估计对整个 $0<c\le1$ 一致，包括趋于零的截断。

## 算术优化包络

令 $\tau=\gamma/c$，把计数公式写成

$$
\mathcal C_A(c,\tau)
=\Big(\frac{3\pi^2}{16}\Big)^{1/3}(C_A^*-\tau)
\left(\frac{\tau}{(Z_A^*)^2-\tau W_A^*}\right)^{1/3}.
$$

它原有的正斜率条件是 $0<\tau<Z_A^*$。这里在闭包 $0\le\tau\le Z_A^*$ 对公式取上确界，记为 $E_A$。由 $1\le U_A\le1/F$ 及 $FU_A\le1$，

$$
1\le C_A^*\le\mathrm e,\quad 3/\pi^2\le Z_A^*\le C_A^*/2,\quad
0\le W_A^*\le (2/3)Z_A^* .
$$

所以分母至少为 $(Z_A^*)^2/3$。固定共同可行的 $\tau$，公式对三个矩一致 Lipschitz，因为各偏导数在这组紧条件内有界。添加素数时 $Z_A^*$ 单增；若新的 $\tau$ 超过旧的上限，将它裁到旧上限只移动 $O(S(A,A'))$。这一小段远离 $\tau=0$，其 $\tau$ 偏导数也一致有界。因此

$$
|E_{A'}-E_A|=O\big(S(A,A')\big).
$$

当 $A$ 含所有不超过 $P$ 的素数，算术包络与全欧拉积包络相差 $O(1/P)$；单加一个大素数的算术包络变化是 $O(p^{-2})$。这只是公式的算术优化。实际可证参数还须通过全域秩和正余量条件。

## 算术包络的精确最优值

对有限 $A$，记 $R=F/F_A$，$a=\mathbb ER$、$b=\mathbb ER^2$、$G_A=\mathbb E(1/F_A)$。算术包络在薄截断 $c\le\prod_{p\in A}(1-1/p)$ 的参数闭包上达到，其精确立方为

$$
E_A^3=\frac{3\pi^2}{16}G_A^2\frac{(1-a/2)^3}{a/2-b/3}.
$$

为证，将概率以 $1/(GF)$ 倾斜，$G=\mathbb E(1/F)$。独立的 $F_A$ 和 $R$ 在新概率下仍独立。令 $V=\min(F_A/c,1)$，$H=RV$。记新概率下 $H$ 的均值为 $m$，归一化二、三阶矩为 $z=\mathbb E(H^2)/m^2$、$w=\mathbb E(H^3)/m^3$，并写 $x=\tau/(Gm)$。于是系数立方除以 $3\pi^2G^2/16$ 后为

$$
\frac{(1-x)^3 x}{z^2/4-wx/3},\qquad 0\le x\le mz/2\le1/2.
$$

独立性给 $z=z_R z_V$、$w=w_R w_V$。令 $m_R,m_V$ 是各自的均值。由于 $R,V\le1$，有 $w_Rm_R/z_R\le1$ 和 $m_V z_V\le1$。由三次式在均值展开，

$$
w_V-1\le(1/m_V+2)(z_V-1).
$$

再用 $x\le m_Rz_R m_Vz_V/2$，得到

$$
4x w_R(w_V-1)\le(2z_V+4)z_R^2(z_V-1)
\le3z_R^2(z_V^2-1).
$$

因而把 $V$ 换为常数 1 时，分母减小或相等，同一 $x$ 仍可行，算术值无法下降。薄截断下正好 $V=1$。这时 $C_A^*=G_A$、$Z_A^*=G_A a/2$、$W_A^*=G_A b/3$。写 $\tau=G_A u$ 后，待最大化的核心是

$$
\frac{(1-u)^3u}{a^2/4-bu/3},\qquad 0\le u\le a/2.
$$

其导数的符号等于 $bu^2-a^2u+a^2/4$，判别式 $a^2(a^2-b)\le0$，故最大值在 $u=a/2$。令全部欧拉因子进入截断，则 $a,b\to1$、$G_A\to G$，算术上限趋于 $(9\pi^2G^2/64)^{1/3}$。实际的秩判据可能进一步降低可证值。

用向外整数取整乘到第 $100000$ 个整数之前的素数，并将之后的逆积乘积以 $\exp(1/100000)$ 上估，得到严格区间 $(1.73723,1.73725)$。运行 `python -B advances/checks/odd-zeta-count-round48-cap-tail.py` 可核验该区间及 35 组有限截断比较。
