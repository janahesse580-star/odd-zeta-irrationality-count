# 二进制成本为对数级的 Catalan 正 Hankel 形式

构造一个新的正 Hankel 形式，其变量仅为 $\eta(7)=\tfrac{63}{64}\zeta(7)$。每个矩的二进制分母只需对数个二进位，尽管构造的多项式系数本身可以有指数大的二进制分母。奇素数的第七层在多个比例区间可精确降为秩一。在其中的大素数带，第六层由一个具体的正 Beta 乘积测度给出。

## 正余项和二进制消去

取偶数 $r\ge0$、$m\ge1$，置
$$
c_j=\frac1{2^{2j+1}(j+1)}\binom{2j}{j},
\qquad W_m(w)=\sum_{j=0}^{m-1}c_j(1-w)^j .
$$
从 $(1-\sqrt{1-t})/t=\sum_{j\ge0}c_j t^j$ 得 $W_m(z^2)<1/(1+z)$ 对 $0<z<1$ 成立。对于 $v\ge0$，记 $R=r+2v$、$x=R+1$，定义
$$
M_v(X)=X-H_R^{\mathrm{alt},(7)}
-\sum_{j=0}^{m-1}c_j\sum_{k=0}^j\frac{(-1)^k\binom jk}{(x+2k)^7}.
\tag{1}
$$
其中 $H_R^{\mathrm{alt},(7)}=\sum_{i=1}^R(-1)^{i-1}/i^7$。由 Mellin 积分，$M_v(\eta(7))$ 是下列正测度的 $v$ 阶矩：
$$
d\mu(w)=\frac{w^{(r-1)/2}(-\log w)^6}{2^7\,6!}
\left(\frac1{1+\sqrt w}-W_m(w)\right)\,dw,\qquad 0<w<1 .
$$
所以 $\Delta_K(X)=\det(M_{i+j}(X))_{0\le i,j<K}$ 在 $\eta(7)$ 处严格为正。由于 $X$ 的系数矩阵秩一，$\deg_X\Delta_K\le1$。

用 $h_6$ 记六次完全齐次对称多项式。有限差分有精确公式
$$
\sum_{k=0}^j\frac{(-1)^k\binom jk}{(x+2k)^7}
=\frac{2^jj!}{\prod_{k=0}^j(x+2k)}
h_6\left(\frac1x,\frac1{x+2},\ldots,\frac1{x+2j}\right).
\tag{2}
$$
先对一次倒数作部分分式，再取六次导数即得。这里 $x$ 为奇数，所以右边至少有 $j+v_2(j!)$ 层。再用 $v_2\bigl((j+1)^{-1}\binom{2j}{j}\bigr)=s_2(j+1)-1$，乘以 $c_j$ 后的二进制深度至多 $1+v_2(j+1)$。于是每个矩的二进制分母深度至多
$$
\max\left(7\lfloor\log_2\max(1,R)\rfloor,\ 1+\lfloor\log_2m\rfloor\right).
$$
整个 Hankel 行列式的二进制对数预算为 $O(K\log(r+m+K))$。奇素数处 $c_j$ 都整，且 (1) 的奇分母整除 $\operatorname{lcm}(1,\ldots,r+4K+2m-5)^7$ 的奇部，行列式相应以第 $K$ 次幂为界。

## 第七层的配对区间

设 $p$ 是奇素数，$m=qp+b$、$0\le b<p$、$a=(p+1)/2$，且
$$
b\ge a,\qquad p^2>r+4K+2m.
\tag{3}
$$
在 $\mathbb F_p[[t]]$ 中，
$$
(1-t)^{1/2}\equiv(1-t)^a(1-t^p)^{-1/2}\pmod{t^{p^2}} .
$$
因为 $1/2=a-p/2$，这是 Frobenius 对平方根的恒等式，也可逐项用二项式展开。截取到次数 $m$ 时，$b\ge a$ 恰好保留最后一块的全部因子。若
$$
\sum_{\ell=0}^q d_\ell Y^\ell
=\sum_{\ell=0}^q \frac1{4^\ell}\binom{2\ell}{\ell}(1-Y)^\ell ,
$$
则 $\sum d_\ell=1$，而
$$
W_m(w)\equiv \sum_{\ell=0}^q d_\ell\sum_{k=0}^{a+p\ell-1}w^k\pmod p .
$$
对于 $R=r+2v$，令 $J=\lfloor R/(2p)\rfloor$。在第 $\ell$ 项中，共振的奇数 $R+1+2k$ 是 $p$ 乘以若干连续奇数。它们的最大商为 $2J+2\ell+1$。把 $R$ 从 $2Jp\le R<(2J+1)p$ 改到 $(2J+1)p\le R<(2J+2)p$ 时，最小共振商 $2J+1$ 转入前缀调和和中。因为 $\sum d_\ell=1$，两者的和完全一致。由此对 $p$ 整数 $X$ 有
$$
p^7 M_v(X)\equiv
-H_{2J}^{\mathrm{alt},(7)}
-\sum_{\ell=0}^q d_\ell\sum_{k=0}^\ell (2J+2k+1)^{-7}\pmod p .
\tag{4}
$$
这只依赖 $\lfloor (r+2v)/(2p)\rfloor$。当 $r=0$、$p>2K-2$ 时，整张 $p^7$ 缩放矩阵模 $p$ 恒定，秩至多一，因而行列式分母深度至多 $6K+1$。条件 (3) 对应素数区间
$$
\frac{m}{q+1}<p\le\frac{2m-1}{2q+1}.
$$
前 $q=0,\ldots,J_0$ 段的对数素数质量为 $\bigl(\sum_{q=0}^{J_0}[(q+1/2)^{-1}-(q+1)^{-1}]+o(1)\bigr)m$。若 $K/m$ 充分小，可纳入任意固定个这样的区间。系数和趋向 $2\log2$。

## 大素数第六层与 Beta 乘积

取 $m<p\le2m-1$、$R<p-1$。在前缀中没有 $p$ 的倍数，尾段的唯一共振指数为 $p$。写 $k_*=(p-R-1)/2$。若 $G_m(w)$ 是 $w^\alpha$ 在 $w=1$ 的 $m$ 次 Taylor 截取，则
$$
W_m(w)=(1-G_m(w))/(1-w),\quad\alpha=\tfrac12,
\qquad
[w^h]G_m=\binom{\alpha}{h}(-1)^{m-h}\binom{\alpha-h-1}{m-h}.
$$
对 $h<a$，这个系数在 $\alpha=a$ 有零点。其一阶导数为
$$
(-1)^{a-h}\frac{\binom mh}{(a-h)\binom ma}.
$$
因 $m<p$，各阶分母是 $p$ 单位，可在 $\alpha=a-p/2$ 模 $p^2$ 展开。由 (1) 得
$$
B_v:=p^6\bigl(M_v(X)+p^{-7}\bigr)\equiv
-\frac1{2\binom ma}\sum_{h=0}^{k_*}\frac{(-1)^{a-h}\binom mh}{a-h}\pmod p.
\tag{5}
$$
当 $r=0$，相邻差分 $B_{v+1}-B_v$ 等于固定的非零常数乘上
$$
\frac{(1/2)_v}{(m+3/2)_v(v+1)}.
$$
这是 $\operatorname{Beta}(1/2,m+1)$ 与均匀 $[0,1]$ 两个变量乘积的 $v$ 阶矩。对矩阵的行、列各作一次相邻差分，消去第七层秩一项后，第六层的余块就是此乘积测度再乘一阶权 $1-w$ 的 Hankel 矩阵，模 $p$ 只差一个单位常数。

在进一步的区间 $p>\max(4K,m+2K+2)$ 中，这个余块的秩至少为 $\lceil(K-2)/3\rceil$。令 $a_n=(1/2)_n/(m+3/2)_n$，记余块的矩为 $b_n=a_n/(n+1)-a_{n+1}/(n+2)$。把 $b_n$ 乘以 $(n+1)(n+2)$ 后得到 $(n+2)a_n-(n+1)a_{n+1}$。在原 Beta 积分中分部积分表明，该序列对应 $\operatorname{Beta}(1/2,m+1)$ 乘以 $\frac32+(m+\frac12)w$。原 Beta 的低阶 Jacobi 行列式由积式可知是 $p$ 单位，在乘以这个非零一次多项式后，$K-1$ 阶余块的零化维数至多一。确实，把一个零向量多项式乘以该因子后，落在次数至多 $K-1$ 并正交于所有次数至多 $K-2$ 的一维空间中。另一方面，把 $(i+j+1)(i+j+2)$ 乘入矩阵元素，所得矩阵的列空间包含于原列空间及其对角乘子 $i$、$i^2$ 的两个像之和。秩因而至多增加三倍。两者结合即得下界，说明第七层的秩一结构不会直接传递到第六层。

## 真实的行列式衰减指数

正尾和在 $c_m(1-w)^m$ 与 $(1-w)^m$ 之间，$c_m\asymp m^{-3/2}$。又有 $(1-w)^6\le(-\log w)^6\le C_\epsilon w^{-\epsilon}$ 对固定 $0<\epsilon<1/2$ 成立。由正测度的 Gram 比较，$\Delta_K(\eta(7))$ 可用两侧普通 Jacobi 行列式夹住。它们的精确积式为
$$
D_K(A,B)=\det\left(\int_0^1 w^{i+j+A}(1-w)^B\,dw\right)
=\prod_{j=0}^{K-1}\frac{\Gamma(A+j+1)\Gamma(B+j+1)\Gamma(j+1)}
{\Gamma(A+B+K+j+1)} .
$$
例如可用首一 Jacobi 多项式的 Rodrigues 式和平方范数得到。上下界之间只有固定参数移位和多项式因子。令 $r/(2m)\to\alpha\ge0$、$K/m\to\kappa>0$，以 $f(x)=x\log x$ 并约定 $f(0)=0$，则
$$
\lim_{m\to\infty}\frac{\log\Delta_K(\eta(7))}{m^2}
=\int_0^\kappa
\bigl(f(\alpha+x)+f(1+x)+f(x)-f(\alpha+1+\kappa+x)\bigr)\,dx .
$$
二进制消去与这些奇素数降秩结论同时成立。已获得的奇素数总分母上界仍不能与该真实衰减率匹配。

[精确核验脚本](../checks/zeta7-catalan-gram-check.py)直接对比分母和式、二进制深度、两层有限域首项及 Beta 相邻差分。

[移位与端点修正](zeta7-catalan-shift-and-endpoint.md) 给出整段素数上的七层同步消去及上带第六层的有限秩判据。
