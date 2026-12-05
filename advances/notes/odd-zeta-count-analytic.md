# 奇数 zeta 值计数的 Hankel 行列式实估计

以下细化 Fischler–Lai–Sprang–Zudilin 预印本第 4 节的实估计，原函数、算术整数化和第 5 节的非零判据均可直接使用。先固定 $s,B$，再取偶整数 $n\to\infty$。[原论文第 2–6 节](https://arxiv.org/html/2611.16156v1)

## 一个保留对数项的实上界

写 $A=A_1(B)A_2(B)$、$Z=|\mathcal Z_B|$、$K=Z+1$，令 $J_{n,m}$ 为原文第 6 节用 $d_n^{sm}$ 和第 3.2 命题的阶乘积归一化的行列式。设 $m/n\to C$，其中 $0<2C<s-Z$。定义
$$
F(x)=(1+x)\log(1+x)-x\log x,\qquad F(0)=0,
$$
约定 $0\log 0=0$。则有
$$
\begin{aligned}
\limsup_{n\to\infty}\frac{\log|J_{n,m}|}{n^2}
\le {}& C\log A+sC+C^2-2\int_0^C \{u\}\log\{u\}\,du\\
&+2\int_0^C u\log\left(\tfrac12+\tfrac{u}{2K}\right)\,du
-(s-Z)\int_0^C F\left(\tfrac{u}{2K}\right)\,du.
\end{aligned}
\tag{1}
$$

对 $t>0$、$\theta\in\mathcal Z_B\subset(0,1)$，有 $(t+\theta)_n\le(t+1)_n$，故
$$
0<R_n(t)\le A^n t^{-s}\left(\frac{n!}{(t+1)_n}\right)^{s-Z}.
$$
对递增函数 $x\mapsto\log(t+x)$，右端点求和给出
$$
\log(t+1)_n\ge\int_0^n\log(t+x)\,dx
=n\log n+n\bigl(F(t/n)-1\bigr).
$$
因此由 Stirling 公式，$R_n(t)\le A^n n^{O_{s,B}(1)}t^{-s}\exp[-(s-Z)nF(t/n)]$。此界在整个正半轴有效，且 $t^{-s}$ 在每个分母格点上从任意固定正的首点开始求和可积。

采用原式 (4.5) 的首一多项式 $V_i$，记 $\nu_i=\lfloor i/(2K)\rfloor$。它在前 $\nu_i$ 个格点块上为零，余下的点满足 $|V_i(\pm(t+n/2))|\le(t+n/2)^i$。取 $u=i/n$。相应指数函数
$$
\Phi_u(x)=2u\log(x+1/2)-(s-Z)F(x)
$$
在 $x>0$ 上递减，因为
$$
F'(x)=\int_0^1\frac{dy}{x+y}\ge\frac1{x+1/2},\qquad 2u<s-Z
$$
对充分大的 $n$ 和所有 $i<m$ 成立。原式 (4.7) 的正对角上界 $S_i$ 因而满足
$$
S_i\le A^n n^{2i+O_{s,B,C}(1)}\exp\bigl(n\Phi_{i/n}(\nu_i/n)\bigr).
$$
所有消元权与共同分母对固定 $s,B$ 是常数；求和中的 $t^{-s}$ 统一可和。再用原式 (4.8) 的 $|\Delta_{n,m}|\le m!\prod_i S_i$，$\log(m!)=o(n^2)$。函数在 $x=0$ 连续，因此 $\nu_i/n=i/(2Kn)+O(1/n)$ 的 Riemann 和给出 (1) 的最后两项。

令 $F_{n,i}=n!^{\lfloor i/n\rfloor}(i-n\lfloor i/n\rfloor)!$。在 $0\le i<m$ 中统一取 Stirling 余项，得
$$
\log F_{n,i}=i\log n-i+n\{i/n\}\log\{i/n\}+O_C(\log(n+1)).
$$
相乘后 $-2\sum_i i\log n$ 抵消对角上界的相应因子。素数定理给 $\log d_n=n+o(n)$，故归一化贡献 (1) 的 $sC+C^2-2\int_0^C\{u\}\log\{u\}\,du$。

## 再下一阶的实常数

记 $L=\log s$、$\ell=\log\log s$、$j=\log\log\log s$ 和 $c=\zeta(2)\zeta(3)/\zeta(6)$。若取
$$
B^2=\frac4c\frac{s}{L}(\ell-2j+k),\qquad C=\frac{\alpha s}{\ell},\qquad \alpha>0,
$$
并用[逆 totient 余项估计](odd-zeta-count-refinement.md)给出的 $\log A/s=\ell-2j+k+o(1)$ 和 $K\sim cB^2/2$，则 $X=C/(2K)\to\infty$，且 $\log X=\ell-2j+\log(\alpha/4)+o(1)$。由于 $F(x)=\log x+1+o(1)$ 当 $x\to\infty$，
$$
\int_0^1 F(Xv)\,dv=\log X+o(1),\qquad
2\int_0^1v\log(\tfrac12+Xv)\,dv=\log X-\tfrac12+o(1).
$$
这两个极限也可把积分在 $v=1/X$ 处分开直接估计。第一式的常数消失是因为 $\int_0^1\log v\,dv=-1$。将 (1) 除以 $sC$，其右端为
$$
k+1+\alpha-\log(\alpha/4)+o(1).
$$
这里 $(Z/s)\log X=o(1)$、$C/s=o(1)$，分数部积分除以 $sC$ 也为 $o(1)$。最佳固定 $\alpha$ 为 1，所以任一 $k<-2-\log4$ 都给严格负指数。在原第 5.5 命题中取 $M=\lceil Cn\rceil$，得到满足同样 $m/n\to C$ 的非零行列式。此处的非零论证不需要更改。

## 同一核的正绝对测度上界的限制

把原第 5 节的有符号离散测度 $\mu_n$ 换成其绝对值测度 $|\mu_n|$，令 $J^+_{n,m}$ 为对应的正 Hankel 行列式，使用与 $J_{n,m}$ 相同的归一化。由离散 Andréief 恒等式，$|J_{n,m}|\le J^+_{n,m}$。这个正行列式实际上有一个一致的下界。它限制了在相同核上先取测度绝对值、再估计整个正行列式的做法。

先选出每个格点块中 $K_*\gg B^2$ 个非零权点。原消元条件 (2.8) 的矩阵每个最大方阵都是非奇异的广义 Vandermonde 矩阵。因此所有整数权重 $w_b$ 非零：否则其余权重给出某个最大方阵的核向量。这里非奇异性来自 $r$ 个不同幂次的非零线性组合至多有 $r-1$ 个不同正根，对最小幂作除法、再微分和使用 Rolle 定理可归纳证明。

只取偶数分母 $b\le2B$ 且 $B/2<\varphi(b)\le B$。这类分母的任何真倍数都会使 totient 至少翻倍，所以约化分数 $a/b$ 对应的合并权正是 $w_b$。这类 $b$ 至少有正比例数量。具体地，写 $b=2r$，在 $0.9B<r\le B$ 中要求 $\gcd(r,\prod_{p\le P}p)=1$。条件密度是一固定正数；按固定模数的周期计数，剩余大素因子倒数和的条件平均至多为 $\sum_{p>P}p^{-2}+o(1)$。取固定充分大的 $P$，Markov 不等式保留正比例的 $r$ 使该倒数和至多 $1/4$。于是 $\varphi(b)=\varphi(r)\ge3r/4>B/2$。这给出所需的 $K_*\gg B^2$ 个约化分数，且其权重绝对值至少为一。

在正半轴上，从 $t=n$ 之后选连续的 $m$ 个这种格点。若 $m/n\to C>0$，则所有选点满足 $1\le t/n\le1+C/K_*+o(1)$。分母至多 $2B$ 的不同有理数间距至少 $1/(4B^2)$。因此，第 $i,j$ 个点的间距至少为 $(j-i)/(4B^2)$。取离散 Andréief 正展开中的这一项，可以得到
$$
\liminf_{n\to\infty}\frac{\log J^+_{n,m}}{Cn^2}
\ge \log A+Z-s\log(2+C/K_*)+C\log\frac{C}{4B^2}-\frac32 C.
\tag{2}
$$
事实上，选点上 $(t+\theta)_n\ge n^n$、$(t)_{n+1}\le(t+n)^{n+1}$，并且 $n!\ge(n/e)^n$。于是每点权的对数除以 $n$ 至少为 $\log A-(s-Z)-s\log(2+C/K_*)+o(1)$。归一化中的 $d_n^{sm}$ 加回 $s$，而阶乘分母可用 $F_{n,i}\le n^i$。间距平方积的阶乘因子为 $\prod_{j=1}^{m-1}(j!)^2$，其对数是 $m^2\log m-3m^2/2+o(m^2)$。合并即得 (2)。

令 $B=\beta\sqrt{s\log\log s/\log s}$，$c=\zeta(2)\zeta(3)/\zeta(6)$。对任一容许的 $0<C\le s/2$，(2) 的右端至少为 $(c\beta^2/4-1+o(1))s\log\log s$。所以如果 $\beta>2/\sqrt c$，正绝对测度行列式已经在指数增长，无法用它作为趋于零的上界来提高原领先常数。

这一限制还覆盖上一节的 $-2\log\log\log s$ 系数。若 $C\le B^2$，(2) 除以 $s$ 后的实损失为 $O(1)$。否则置 $x=C/s$、$\lambda=\log(s/B^2)$，则实损失至多
$$
(1-x)(\lambda+\log x)+O(1)\le \lambda-\log\lambda+O(1),
$$
因为 $x\lambda-\log x\ge1+\log\lambda$ 且 $x\log x\ge-1/e$。对 $B^2=(4/c)(s/\log s)(\ell-\gamma j+O(1))$，此上界为 $\ell-2j+O(1)$，而 $\log A/s=\ell-\gamma j+O(1)$。只要 $\gamma<2$，(2) 就统一给出指数增长。该限制针对同一核、同一整数化和整个正绝对测度行列式；有符号行列式仍可能受符号抵消控制。
