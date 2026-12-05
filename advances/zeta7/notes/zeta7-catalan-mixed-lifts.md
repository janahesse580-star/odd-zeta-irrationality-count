# Catalan 完整行列式的混合第六层与第五层

接续[完整配对素数带的低素数块](zeta7-catalan-low-prime-blocks.md)。第六层在混合余块中可化成一个 Hilbert 矩阵的首尾两处修正。若第六层继续退化，第五层可用明确的调和系数及一次 Schur 补计算。这个计算作用于原完整行列式，且保留若干层对变量 $X$ 的独立性。

## 混合第六层的首尾修正

沿用 $m=qp+b$、$a=(p+1)/2$、$b\ge a$、$K=Lp+s$、$p^2>2m+4K$ 的记号。设商块可逆，并令 $\delta=\min(s-1,p-s)>0$ 为顶层余秩。上一构造中，六层的余块矩列是 $W_{\epsilon(n+1)} f_{n+1}-W_{\epsilon(n)} f_n$，乘一个 $p$ 单位 $c$，其中 $\epsilon(n)=\mathbf1_{n\ge a}$。

记 $d_*=p-b-1$。由于 $b\equiv-d_*-1\pmod p$，Lucas 层系数中的广义二项式恒等式给出
$$
f_n\equiv \frac{Q(n)}{n+1},\qquad
Q(n)=\binom{d_*+a-1-n}{d_*}\quad(0\le n\le p-2).
$$
这在 $n<a$ 与 $n\ge a$ 两侧同时成立，因为原指标 $k(n)$ 模 $p$ 总是 $a-1-n$。多项式 $Q$ 在 $a,\dots,a+d_*-1$ 为零，且 $Q(-1)=\binom{d_*+a}{d_*}$ 是 $p$ 单位。

把 $Q(n)=Q(-1)+(n+1)P(n)$ 代入相邻差分。若第 $i$ 个基向量改成 $(1-w)^i$，原 $1/((i+j+1)(i+j+2))$ 矩列变为 $H_{ij}=1/(i+j+2)$。六层除去公因子 $c$ 后变成
$$
-W_0Q(-1)H+W_0D+(W_1-W_0)E.
\tag{1}
$$
$D$ 来自 $P(n+1)-P(n)$。它的次数至多 $d_*-2$，所以差分基底中只在前 $\ell=\min(\delta,(d_*-1)_+)$ 阶主块有支撑。$E$ 来自
$\mathbf1_{n+1\ge a}f_{n+1}-\mathbf1_{n\ge a}f_n$，首次非零的反对角线为 $n=a+d_*-1$。在差分变换后该首次非零对角线仍保留，故它仅在后 $\tau=(2\delta-a-d_*)_+$ 阶主块有支撑，并在 $\tau>0$ 时秩恰为 $\tau$。如果 $\tau>0$，则 $\ell+\tau\le2\delta-a-1<\delta$，所以两个角块互不交叠。

$H$ 是 $p$ 单位的 Cauchy 矩阵。因而可将 (1) 的行列式化为阶数 $\ell+\tau$ 的显式修正行列式。若 $J$ 表示首尾支撑的下标集合，$F_J$ 是对应的修正块，则该行列式等于
$$
\det(-W_0Q(-1)H)
\det\!\left(I-\frac{(H^{-1})_{J,J}F_J}{W_0Q(-1)}\right).
$$
这给第六层秩下界 $\delta-\ell-\tau$，也给其是否继续退化的精确条件。该表示对低模式和跨过 $a$ 的混合模式均成立。

## 第五层的 Schur 补

设 $N=p^7(M_{i+j}(X))_{0\le i,j<K}$，先选定顶层零空间的整提升，由[商块正交多项式](zeta7-catalan-low-prime-blocks.md)与相邻差分给出。补齐到一个 $p$ 幺模基底后，写
$$
N=\begin{pmatrix}
A&pD_1\\
pD_1^{\mathsf T}&pR
\end{pmatrix}
$$
其中 $A$ 为 $p$ 单位矩阵。若 $T$ 的列是 $R\bmod p$ 的零空间的一组整提升，维数为 $e$，则第五层在其上的矩阵为
$$
\frac{T^{\mathsf T}RT}{p}
-T^{\mathsf T}D_1^{\mathsf T}A^{-1}D_1T\pmod p.
\tag{2}
$$
这是先消去顶层可逆块、再消去第六层可逆块所得的 Schur 补。第二次消去的交叉项已含两个 $p$ 因子，故不进入 (2)。若 (2) 非退化，则
$$
v_p(\Delta_K(X))=-7K+\delta+e .
$$

顶层零空间的每个选定整提升的坐标和严格为零，因为它们是相邻差分的线性组合。因此 $X$ 对上述矩阵的影响只在可逆块，且带因子 $p^7$。从而对于任何 $p$ 整的 $X,Y$，
$$
p^{7K-\delta}\bigl(\Delta_K(X)-\Delta_K(Y)\bigr)\equiv0\pmod{p^7}.
\tag{3}
$$
所以前七个归一化数字可在 $X=0$ 上直接计算。

这个独立范围还可以按 Schur 补的 Smith 赋值细化。设
$S(X)=R-pD_1^{\mathsf T}A(X)^{-1}D_1$，且 $S(0)$ 的 Smith 赋值为 $t_i$，其中 $t_{\max}<8$。则 $S(X)-S(0)$ 在 $p^8$ 中，因为 $A(X)-A(0)$ 在 $p^7$ 中，而 $D_1,R$ 不含 $X$。乘以 $S(0)^{-1}$ 后，行列式单位比值模 $p^{8-t_{\max}}$ 为一。故再除去 $p^{\sum_i t_i}$ 后，归一化完整行列式的前 $\min(7,8-t_{\max})$ 个单位数字仍与 $X$ 无关。特别是 (2) 非退化时，所有 $t_i$ 都为 $0$ 或 $1$，实际赋值及其后的七个单位数字都可从 $X=0$ 得到。

## 调和和给出的下一位

计算直接零空间限制中的 $R\bmod p^2$ 时，不需要展开整个行列式。令 $v=pI+w$、$0\le w\le p-2$，并设 $k=k(w)=a-1-w+p\epsilon(w)$、$\alpha=1/2$、$C_m=\prod_{j=0}^m(\alpha-j)/m!$。由 Catalan 差分公式，
$$
p^6(M_{v+1}-M_v)\equiv
-(-1)^{q+b-k}\frac{C_m}{p}
\sum_{\ell\ge0}
\frac{(-1)^\ell\,\binom{qp+b}{\ell p+k}}
{(\alpha-k-\ell p)(2I+2\ell+2\epsilon(w)+1)^7}\pmod {p^2}.
\tag{4}
$$
和式取 $\ell p+k\le m$ 的项。若 $k\le b$，模 $p^2$ 可用
$$
\binom{qp+b}{\ell p+k}\equiv
\binom q\ell\binom bk
\left(1+p\left[qH_b-\ell H_k-(q-\ell)H_{b-k}\right]\right),
\tag{5}
$$
其中 $H_j=\sum_{t=1}^j1/t$。若 $k>b$，则 $0\le\ell<q$，并使用
$$
p^{-1}\binom{qp+b}{\ell p+k}\equiv
(-1)^{k-b+1}q\binom{q-1}{\ell}\frac{b!(k-b-1)!}{k!}\pmod p.
\tag{6}
$$
式 (5) 可把去掉 $p$ 因子的阶乘分为完整块与末段来验证。每个完整块的单位积模 $p^2$ 为 $(p-1)!$，因为 $H_{p-1}\equiv0\pmod p$。末段在一阶只产生相应的 $H_j$。式 (6) 同理，借位情形多出一层 $p$。

因此 (4) 可用两个固定商下标矩及常规调和和计算。它给零空间直接限制和 (2) 第一项所需的数字。$D_1\bmod p$ 则可用精确共振和求出。计算不依赖项数随 $X$ 的变化。

在工作区根目录运行 **python outputs/zeta7-catalan-mixed-lifts-check.py**，可复核首尾修正、调和合模以及第五层实际赋值。
