# Catalan 行列式的整层素数消去与端点小矩阵

沿用 [Catalan 正 Hankel 形式](zeta7-catalan-gram.md)。偶数前缀移位可以让一整段奇素数的分母只出现一次，而不随行列式维数逐行累积。在另一组素数上，第六层的正规余块可化成 Hilbert 矩阵的有限秩端点修正，因而有精确的继续约分判据。

## 保留偶数前缀后的整层消去

取偶数 $r\ge0$、截取参数 $m$ 和维数 $K$。矩的有理式为
$$
M_v(X)=X-H_{r+2v}^{\mathrm{alt},(7)}
-\sum_{j<m}c_j\sum_{k=0}^j
\frac{(-1)^k\binom jk}{(r+2v+1+2k)^7},
\qquad c_j=\frac{\binom{2j}{j}}{2^{2j+1}(j+1)} .
$$
在 $0\le v\le2K-2$ 上，尾项的分母指标都是奇数，落在
$$
r+1\le r+2v+1+2k\le r+4K+2m-5 .
$$
设奇素数 $p$ 满足 $\lfloor r/p\rfloor=\lfloor (r+4K-4)/p\rfloor$，且上面的奇数指标均不被 $p$ 整除。此时
$$
M_v(X)=X-H_r^{\mathrm{alt},(7)}+a_v,\qquad a_v\in\mathbb Z_p
$$
对所有矩同时成立。共同项在矩阵中是秩一方向，所以 $H_r$ 的分母在行列式中只出现一次。特别是 $p^2>r+4K+2m$ 时，行列式在 $p$ 的深度至多七，而不只是上一份第七层降秩给出的 $6K+1$。

一个连续的比例区间来自 $r=2m$、$K/m\to\kappa<1/2$。对
$$
\frac{4m+4K-5}{3}<p\le2m
$$
的奇素数，前缀中唯一的倍数恒为 $p$，尾项只可能遇到偶数 $2p$，因此实际不会遇到。于是 $M_v(X)+p^{-7}\in\mathbb Z_p[X]$。这段素数的对数质量为 $\bigl((2-4\kappa)/3+o(1)\bigr)m$，每个这样的素数可把原来的充分分母预算从 $p^{7K}$ 降到 $p^7$。矩的正性和原有 Catalan 二进制对数界保持。

不依赖素数之间的位置，也可先全局提取共同项 $X-H_r^{\mathrm{alt},(7)}$。若 $D_r=\operatorname{lcm}(1,\ldots,r)$，$B$ 是前缀新增窗口 $r+1,\ldots,r+4K-4$ 中全部整数及上述尾部奇数的最小公倍数，则行列式奇分母整除 $D_r^7 B^{7K}$ 的奇部。这个表示在 $r$ 远大于 $m+K$ 时只需对短窗口逐行计费。

## 上带第六层的有限秩判据

现在取 $r=0$、$m<p\le2m-1$、$p>4K$，令
$$
h=K-1,\qquad d=p-m-1,\qquad a=(p+1)/2 .
$$
上带的第七层为常数 $-1$。由原第六层公式作相邻差分，再作一次列差分后，底部 $h$ 阶余块是 $\operatorname{Beta}(1/2,m+1)$ 与均匀 $[0,1]$ 的变量乘积，再乘 $1-w$ 后的 Gram，模 $p$ 差一个单位。将其基底改为 $1,(1-w),\ldots$，得矩阵 $\mathcal R$。

精确地，设 $U\sim \operatorname{Beta}(\alpha,\beta)$、$V\sim\operatorname{Unif}(0,1)$ 独立。积分先对 $V$ 进行，得到
$$
\mathbb E(1-UV)^n
=\frac{\alpha+\beta-1}{(\alpha-1)(n+1)}
\left[1-\frac{(\beta)_{n+1}}{(\alpha+\beta-1)_{n+1}}\right].
\tag{1}
$$
可先取 $\alpha>1$ 分开两积分，再由两侧的有理恒等式延拓到 $\alpha=1/2,\beta=m+1$。使用 (1)，$\beta\equiv-d\pmod p$，从而
$$
\mathcal R_{ij}\equiv (2d+1)(H_{ij}-T_{ij})\pmod p,\quad
H_{ij}=\frac1{i+j+2},\quad
T_{ij}=\frac{(-d)_{i+j+2}}{(i+j+2)(-d-\tfrac12)_{i+j+2}} .
\tag{2}
$$
所有半整数 Pochhammer 分母在此区间均为单位。它们的二倍大于 $p$、小于 $3p$，且为奇数，所以也不能等于 $2p$。前置因子 $2d+1$ 为单位。矩阵 $T$ 只在 $i+j\le d-2$ 上可能非零。这使第六层的偏差全部集中在左上角。

设 $\ell=\min(h,(d-1)_+)$，$T_\ell$ 是左上子块，$S_\ell$ 是 $H^{-1}$ 的左上子块。Cauchy 矩阵 $H$ 模 $p$ 非退化，故
$$
\det\mathcal R\equiv(2d+1)^h\det(H)\det(I_\ell-T_\ell S_\ell)\pmod p .
\tag{3}
$$
最后的行列式只有 $\ell$ 阶，且 $S_\ell$ 的条目显式为
$$
(H^{-1})_{ij}=
\frac{(i+2)_h(j+2)_h}
{(i+j+2)\prod_{s\ne i}(i-s)\prod_{s\ne j}(j-s)},\qquad 0\le s<h.
$$
例如可乘回 $H$ 作部分分式校验。于是 $\operatorname{rank}\mathcal R\ge h-\ell$。当 $p$ 靠近 $m$ 时，这比一般的三分之一秩下界更强。

## 实际行列式深度

把 $p^7$ 乘入原 $K$ 阶矩阵。作相邻行列差分后，首项模 $p$ 是单位 $-1$，其余各行可除一个 $p$。除后左上以外的首行仍在模 $p$ 下为零，而右下余块为 (2) 乘以单位 $u_p=\binom{m}{a-1}/(2\binom ma)$ 与一次基变换。因此对 $p$ 整的 $X$，
$$
p^{6K+1}\Delta_K(X)\equiv -u_p^h\det\mathcal R\pmod p .
$$
这给出原行列式实际是否还可消去一层的精确条件。若 $d=0,1$，(3) 的末因子为空行列式，故深度恰为 $6K+1$。若 $d=2$，唯一的 $T$ 条目为 $4/15$，$(H^{-1})_{00}=h^2(h+1)^2/2$。此时继续消去当且仅当
$$
15-2h^2(h+1)^2\equiv0\pmod p .
$$
例如 $m=16,\ p=19,\ K=3$ 满足这一条件，直接计算还给出行列式对任意 $19$ 整的 $X$ 恰有十八层，较 $6K+1=19$ 进一步约去一层。固定 $d$ 的例子尚未给出正比例素数质量上的继续约分。

[精确核验脚本](../checks/zeta7-catalan-shift-and-endpoint-check.py)检查两种基底、有限秩行列式、实际缩放行列式和移位后的整七层消去。
