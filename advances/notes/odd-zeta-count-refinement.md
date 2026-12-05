# 奇数 ζ 值计数的次阶下界

令 $N_s=\#\{j\in\{3,5,\ldots,s\}:\zeta(j)\notin\mathbb Q\}$，$c=\zeta(2)\zeta(3)/\zeta(6)$，并记 $L=\log s$、$\ell=\log L$。对任意固定 $\eta>0$，当奇数 $s$ 充分大时，
$$
 N_s\ \ge\ 2\sqrt c\sqrt{\frac{s}{L}\left(\ell-2\log\ell-2-\log 4-\eta\right)}.
 \tag{1}
$$
原论文的主项常数已经是 $2\sqrt c$。这里补出主项趋近的次阶误差，保留该常数。证明使用原论文 §§2–3 和命题 5.5 的整数化与非零性，并细化其 §4 的实估计。所有对数均为自然对数。 [原论文 v1](https://arxiv.org/html/2611.16156v1)

## 原核算术因子的误差项

记 $F(x)=\#\{b:\varphi(b)\le x\}$。先用下述初等估计保留足够的精度：
$$
 F(x)=cx+O\bigl(x(\log x)^{-1/3}\bigr).
 \tag{2}
$$
设 $r(b)=b/\varphi(b)$ 并令 $r_y(b)$ 只保留 $p\le y$ 的因子。其周期 $Q_y=\prod_{p\le y}p$。逐剩余类计数给出
$$
 \#\{b:b\le x r_y(b)\}=x\prod_{p\le y}\left(1+\frac{1}{p(p-1)}\right)+O(Q_y).
$$
完整 Euler 乘积等于 $c$，截断误差 $O(1/y)$。此外
$$
 r(b)-r_y(b)=\sum_{\substack{d\mid b, d\text{ 无平方因子}\\\exists p>y:p\mid d}}\frac{1}{\varphi(d)},
$$
所以对任意 $u\ge1$，$\sum_{b\le u}(r(b)-r_y(b))\ll u/y$。这里交换求和，使用 $\lfloor u/d\rfloor\le u/d$，再以收敛的 Euler 乘积乘上 $\sum_{p>y}(p(p-1))^{-1}$ 估计尾项。同理，展开 $r(b)^2$ 的平方自由因子得到 $\sum_{b\le u}r(b)^2\ll u$，因为每个素数的乘积增量是 $((p/(p-1))^2-1)/p=O(p^{-2})$。

取 $T>1$、$0<\delta<1$。在 $b>xT$ 的二进区间 $(2^k xT,2^{k+1}xT]$ 上，若 $\varphi(b)\le x$，则 $r(b)>2^kT$。平方矩对这些区间的贡献给出总数 $O(x/T)$。对 $b\le xT$，满足 $r(b)-r_y(b)>\delta$ 的例外有 $O(xT/(y\delta))$ 个。其余若 $\varphi(b)\le x$，便有 $b\le x(r_y(b)+\delta)\le (1+\delta)xr_y(b)$。令 $y=(\log x)/4$、$T=y^{1/3}$、$\delta=y^{-1/3}$。初等 Chebyshev 界给 $Q_y\le e^{2y}$，代入上下界得到 (2)。

分部求和给 $\sum_{\varphi(b)\le B}\varphi(b)=cB^2/2+O(B^2/(\log B)^{1/3})$。对 $p\mid b$ 写 $b=pm$，由 $\varphi(pm)\ge(p-1)\varphi(m)$ 知相关 $b$ 的数目是 $O(B/(p-1))$，且 $p-1>B$ 时为空。于是
$$
 \log A_2(B)\ll B^2\sum_p\frac{\log p}{(p-1)^2}\ll B^2.
$$
同样，$\sum_{\varphi(b)\le B}\varphi(b)\log(b/\varphi(b))=O(B^2)$，因为 $\log(p/(p-1))\le1/(p-1)$。另一方面 $0\le u\log(B/u)\le B/e$（$0<u\le B$），故在 $\log A_1(B)=\sum\varphi(b)\log b$ 中用 $\log B$ 代替 $\log b$ 的总误差是 $O(B^2)$。合并得到
$$
 \log(A_1(B)A_2(B))=\frac c2 B^2\log B+O\bigl(B^2(\log B)^{2/3}\bigr),
 \quad K=|\mathcal Z_B|+1=\frac c2 B^2+O\bigl(B^2(\log B)^{-1/3}\bigr).
 \tag{3}
$$
最后一式按约分分母计数，分母 1 的贡献恰好对应额外的 1。

## 保留每一个 Hankel 基函数的实估计

记 $A=A_1A_2$、$Z=|\mathcal Z_B|$，并置 $I(x)=(1+x)\log(1+x)-x\log x$，在零点连续延拓。原文 (2.1) 的分子每组至多 $(t+1)_n$。对 $t>0$，积分比较及 Stirling 公式给出
$$
 |R_n(t)|\le A^n t^{-s}n^{O_s(1)}\exp\bigl(-(s-Z)n I(t/n)\bigr).
$$
使用原文 (4.5) 的首一基 $V_i$。在 $t=\nu+j/b$ 上，若 $\nu<\lfloor i/(2K)\rfloor$，则 $V_i(\pm(t+n/2))=0$。其余项中二次根的位置小于 $t+n/2$，故 $|V_i(\pm(t+n/2))|\le(t+n/2)^i$。对 $u=i/n$，函数 $2u\log(x+1/2)-(s-Z)I(x)$ 单调下降，只要 $2u<s-Z$。这是因为 $I'(x)=\int_0^1(x+v)^{-1}dv\ge(x+1/2)^{-1}$。用截止点 $x=\lfloor i/(2K)\rfloor/n$ 控制所有该行的非零项，且 $\sum_{\nu\ge0}(\nu+j/b)^{-s}$ 有限。对每组固定的 $s,B,C=m/n+o(1)$，所有与 $n$ 相关的误差在 $n^{-2}\log|J_n|$ 中趋于零。

按原文 (4.8) 展开行列式之绝对值。对清分母，用素数定理 $\log d_n=n+o(n)$，并对各 $i$ 保留 $\lfloor i/n\rfloor\log n!+\log((i\bmod n)!)=i\log n-i+n\{i/n\}\log\{i/n\}+O_C(\log(n+1))$。于是对于 $2C<s-Z$，
$$
 \begin{split}
 \limsup_{n\to\infty}\frac{\log |J_n|}{n^2}\le{}&C\log A+sC+C^2-2\int_0^C\{u\}\log\{u\}\,du\\
 &+2\int_0^C u\log(1/2+u/(2K))\,du\\
 &-(s-Z)\int_0^C I(u/(2K))\,du .
 \end{split}
 \tag{4}
$$
按原文的顺序，先固定 $s$ 并取偶数 $n\to\infty$，后令奇数 $s\to\infty$。 [原论文 §4–6](https://arxiv.org/html/2611.16156v1#S4)

## 参数代入与矛盾

令
$$
 C=\frac{s}{\ell},\qquad
 B^2=\frac{4s}{cL}\left(\ell-2\log\ell-2-\log 4-\frac\eta2\right).
$$
原文命题 5.5 可取 $m=Cn+O_s(1)$ 且 $\Delta_{n,m}\ne0$。这里 $C/s\to0$、$Z/s\to0$，所以满足命题 5.5 的矩数条件。假定 $N_s<|\Psi_B|$ 时，原文命题 3.2 保证 $J_n$ 为非零整数。

令 $Y=C/(2K)$。由 (3)，$Y\sim L/(4\ell^2)$，$\log A/s=\ell-2\log\ell-2-\log 4-\eta/2+o(1)$。两个实积分的平均值为
$$
 \int_0^1 I(Yv)\,dv=\log Y+o(1),\qquad
 2\int_0^1 v\log(1/2+Yv)\,dv=\log Y-\tfrac12+o(1).
$$
对第一式，$I(x)=\log x+1+O(1/x)$ 在 $x\ge1$ 成立，$0\le v<1/Y$ 的积分误差趋于零。第二式同法得到。注意 $(Z/s)\log Y=o(1)$ 以及 $(C/s)\log Y\to1$。将 (4) 除以 $sC$，上界变为
$$
 \frac{\log A}{s}+1+1-\log Y+o(1)=-\frac\eta2+o(1).
$$
因此对充分大的 $s$，沿非零行列式序列最终有 $0<|J_n|<1$，矛盾。结论 $N_s\ge F(B)$，再用 (2)，误差在 $N_s^2 L/(4cs)$ 的尺度上是 $O(\ell/L^{1/3})=o(1)$。余下的 $\eta/2$ 吸收这一项，得到 (1)。[原论文的非零性与整数化](https://arxiv.org/html/2611.16156v1#S6)

## 目前的范围

(1) 控制主项如何取得，增长阶为 $\sqrt{s\log\log s/\log s}$。当时复查的哥德巴赫工作台 [#8110](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/8110) 涉及二元 Goldbach–Chowla 的条件归约。此处的行列式随 $s$ 变化，使用的是上述实估计与原论文的整数化、非零性定理。
