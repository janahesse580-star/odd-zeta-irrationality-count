# Catalan Hankel 的低素数块与实际第六层

在零前缀 Catalan 行列式中，完整配对素数带的第七层可按下标模 $p$ 分块。这给出原完整行列式在 $p\le 2K$ 时新的分母上界。第六层进一步化为一个只由余块大小决定的 Hankel 形式。下述第六层公式也给出继续约分的精确有限域判据。

## 第七层的块秩

沿用[Catalan 正 Hankel 形式](zeta7-catalan-gram.md)中 $r=0$ 的 $M_v(X)$ 与 $\Delta_K(X)$。设
$$
m=qp+b,\quad a=(p+1)/2,\quad a\le b<p,\quad p^2>2m+4K,\quad K=Lp+s,\quad 0\le s<p .
$$
在 $X$ 为 $p$ 整数时，原第七层公式为 $p^7M_v(X)\equiv C_{\lfloor v/p\rfloor}\pmod p$，其中
$$
C_I=-H_{2I}^{\rm alt,(7)}-\sum_{\ell=0}^{q}d_\ell
\sum_{j=0}^{\ell}(2I+2j+1)^{-7},\qquad
D_q(Y)=\sum_{\ell=0}^q d_\ell Y^\ell
=\sum_{\ell=0}^q 4^{-\ell}\binom{2\ell}\ell(1-Y)^\ell .
$$
记 $A_I=C_{I+1}-C_I$。由 $\sum d_\ell=1$ 以及 Mellin 积分，
$$
A_I=\frac1{720}\int_0^1 x^{2I+1}(-\log x)^6
\bigl(1-xD_q(x^2)\bigr)\,dx.
$$
截断的正二项式级数满足 $xD_q(x^2)<1$，所以 $A_I$ 是严格正测度的矩列，以 $t=x^2$ 为变量。又有 $C_I\to-\eta(7)$ 且
$$
-C_I=\eta(7)+\sum_{j\ge I}A_j.
$$
因此 $-C_I$ 也是严格正测度的矩列。相应的任意固定阶有理 Hankel 行列式均非零。

写原矩阵下标为 $pI+i$、$pJ+j$，其中 $0\le i,j<p$。顶层矩阵的块写成
$$
C_{I+J}\mathbf 1\mathbf 1^{\mathsf T}
+A_{I+J}\bigl(\mathbf 1_{i+j\ge p}\bigr)_{ij}.
$$
在每个块内保留 $i=0$ 的向量，并将其余向量改为 $e_i-e_0$。各首向量之间的块是 $C$ 的 Hankel，差分向量之间的块是 $A$ 的 Hankel 与反三角矩阵 $H_{ij}=\mathbf 1_{i+j\ge p}$ 的张量积，其中 $1\le i,j<p$。首向量与差分向量之间为零。

在完整差分块可逆时，最后不足一整块的 Schur 补是 $A$ 的一个标量 Schur 补乘上 $H$ 的前 $s-1$ 阶主子阵。后者秩为 $\max(0,2s-p-1)$。具体地，最前面的 $\min(s-1,p-s)$ 行为零，剩余反三角的反对角线为一。因此模 $p$ 的第七层秩为
$$
K-\delta,\qquad
\delta=
\begin{cases}
0,&s=0,\\
\min(s-1,p-s),&s>0
\end{cases}
\tag{1}
$$
只要涉及的 $A$、$C$ 商下标行列式均为 $p$ 单位。固定 $q,L$ 时，正测度所给的有理非零性表明仅需排除有限个素数。

即使某个商下标行列式在模 $p$ 退化，$K-\delta$ 仍是第七层秩的上界。将 $C_I$ 看成形式变量，使用 $A_I=C_{I+1}-C_I$ 作上述计算。因为确有非退化的有理特化，该计算在有理函数域成立。所有超过 $K-\delta$ 阶的子式都是整系数恒零多项式，故也在模 $p$ 的任意特化中为零。因此无条件有
$$
v_p(\Delta_K(X))\ge -7K+\delta
$$
对 $p$ 整的 $X$ 成立。

## 低素数带的充分分母节约

若 $K/m\to\kappa$，写 $x=p/m$，则 $\delta/m=x\,\operatorname{dist}(\kappa/x,\mathbb Z)+o(1)$。在以前未使用这一降秩的 $p\le2K$ 完整配对带，逐素数节约的对数预算，除以 $m^2$，至少趋于
$$
\sum_{q\ge0}
\int_{\left(\frac1{q+1},\frac{2}{2q+1}\right)\cap(0,2\kappa)}
x\,\operatorname{dist}(\kappa/x,\mathbb Z)\,dx .
\tag{2}
$$
先用素数定理计算有限个 $q$ 的积分即可给严格下界。余下积分被 $\int_0^{1/(q+1)}x/2\,dx$ 所控制。比如 $\kappa=1/3$ 时，单独 $q=1$ 的贡献为
$\int_{1/2}^{2/3}(x-1/3)\,dx=1/24$。取前四十个 $q$ 的有理积分，总节约超过 $0.05m^2$。此处比较的是第七层给原完整行列式带来的充分预算节约。

## 第六层在零空间上的精确形式

现回到商下标 Hankel 均为 $p$ 单位的情形。若 $s>0$，令 $P_L(t)=\sum_{I=0}^L\gamma_I t^I$ 为 $A_I$ 所给正测度的首一 $L$ 次正交多项式。最后一个残块的顶层零空间由
$$
\sum_{I=0}^L\gamma_I(e_{pI+i+1}-e_{pI+i}),\qquad 0\le i<\delta
\tag{3}
$$
表示。因为这些 $i$ 都处于 $H$ 的残块根基，且在完整块间由 $P_L$ 的正交性消去。相邻向量之差与原来的 $e_i-e_0$ 系统生成同一个空间。

记
$$
S_q(I)=\sum_{\ell=0}^q\frac{(-1)^\ell\binom q\ell}{(2I+2\ell+1)^7},
\qquad W_\epsilon=\sum_{I,J=0}^L\gamma_I\gamma_J S_q(I+J+\epsilon)
\quad(\epsilon=0,1).
$$
因为 $S_q(I)$ 是正权 $x^{2I}(1-x^2)^q(-\log x)^6/720$ 的矩，两者都是非零有理数。固定 $q,L$ 时仅需排除有限个素数即可使它们均为单位。

对 $0\le w\le p-2$，令
$$
\epsilon(w)=\mathbf 1_{w\ge a},\qquad k(w)=a-1-w+p\,\epsilon(w),\qquad
f_w=\frac{(-1)^{k(w)}\binom b{k(w)}}{w+1},
$$
约定 $k(w)>b$ 的二项式为零。原相邻差分可精确写为
$$
M_{v+1}-M_v=(2v+2)^{-7}
-\sum_{k=0}^m\frac{[w^k]G_m(w)}{(2v+1+2k)^7}.
$$
将 $v=pI+w$ 代入，并用 Lucas 公式处理 $k=k(w)+p\ell$，得
$$
p^6(M_{pI+w+1}-M_{pI+w})
\equiv c\,S_q(I+\epsilon(w))f_w\pmod p,\qquad
c=-(-1)^{q+b} C_m/p,
$$
其中 $C_m=\prod_{j=0}^m(1/2-j)/m!$ 恰有一层 $p$。第一个偶数分母在 $w\le p-2$ 时是单位。这也说明即使 $w\ge a$ 后共振越过一个 $p$ 块，只需把 $I$ 增加一。

对 (3) 的两个向量作两次相邻差分，得到第六层在顶层零空间上的矩阵，模 $p$ 为
$$
c\left(W_{\epsilon(i+j+1)}f_{i+j+1}
-W_{\epsilon(i+j)}f_{i+j}\right)_{0\le i,j<\delta}.
\tag{3a}
$$
全部指数小于 $p-1$，因为 $\delta\le(p-1)/2$。除掉顶层可逆块及行缩放后，
$p^{7K-\delta}\Delta_K(X)\bmod p$ 就是 (3a) 的行列式乘一个单位因子。特别地，当 $2\delta-1<a$ 时，$\epsilon=0$，而 $f_w/f_0$ 与熟悉的 Beta 乘积矩
$$
\frac{(1/2)_w}{(b+3/2)_w(w+1)}
$$
相同。此时低素数六层完全归约到同一形式，只把尺寸换成 $\delta$。第六层矩阵非退化的实例给实际深度 $7K-\delta$。一般情形则由 (3a) 决定是否继续约分。

在工作区根目录运行 **python outputs/zeta7-catalan-low-prime-blocks-check.py**，可复核原完整矩阵的第七层块、顶层零空间中的实际六层矩阵、以及分母预算积分。
