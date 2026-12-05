# 单块 Euler 删根构造的第六层

设 $p$ 为奇素数，$d=p+b$，$0\le b<p$。取奇数删根集合 $D\subset\{1,\ldots,p-1\}$，满足 $|D|>b$。沿用[删根构造](zeta7-euler-root-deletion.md)中的 $E_d$、$A(B)$ 及交错 Euler 泛函 $\mathcal E$，并置
$$
B(s)=\frac{E_d(s)}{\prod_{a\in D}(1-s/a)},\qquad
w_a=\prod_{u\in D,\ u\ne a}(1-a/u)^{-1},\qquad
m=(p-1)/2.
$$
记 $H_i=\sum_{j=1}^i1/j$，$H_0=0$。则
$$
\boxed{\displaystyle p^6 A(B)\equiv
\frac12\left(H_m-\sum_{a\in D}w_a E_b(a)H_{(a-1)/2}\right)\pmod p.}
$$
这是实际分母第六层的充要判据。此前的第七层同余保证 $p^6A(B)$ 在 $p$ 处整。在这些假设下，盒内同余为零当且仅当 $A(B)$ 的分母至多需要 $p^5$。

## 约掉整个尾块的一阶扰动

写 $B=(1-s/p)B_0$，$F=E_{p-1}/\prod_{a\in D}(1-s/a)$ 及 $T(s)=\prod_{j=1}^b(1-s/(p+j))$。于是 $B_0=FT$，且 $A(B_0)$ 在 $p$ 处整。由[单根递推](zeta7-euler-deletion-interpolation.md)可知
$$
p^7 A(B) = p^7 A(B_0) + u_p\,\mathcal E(B_0),
\qquad
u_p=p^6[s^6](1/B)\equiv1\pmod p .
$$
所以在深度零到七的范围内，全部实际分母层由 $\mathcal E(B_0)$ 决定。该式也保留了再向下计算的入口。

若 $R$ 的系数在 $p$ 处整、且 $\deg R<|D|$，部分分式给出
$$
F(s)R(s)=\sum_{a\in D}w_aR(a)\frac{E_{p-1}(s)}{1-s/a}.
$$
删单根的实积分在 $x=1$ 的取值为
$$
\mathcal E\left(\frac{E_{p-1}(s)}{1-s/a}\right)
=\frac{2^{-(p-1)}}{\binom{p-1}{a}}\sum_{k=a}^{p-1}\binom{p-1}{k}.
$$
确实，速率 $a$ 的一次指数积分等于 $a\int_0^{1/2}u^{a-1}(1-u)^{p-1-a}du$，即右侧的二项式尾量。在模 $p^2$ 下用 $\binom{p-1}k\equiv(-1)^k(1-pH_k)$。因 $a$ 为奇数，常数交错和为零，成对合并调和项即得
$$
\frac1p\,\mathcal E\left(\frac{E_{p-1}(s)}{1-s/a}\right)
\equiv\sum_{k=a}^{p-1}(-1)^kH_k
=\frac12(H_m-H_{(a-1)/2})\pmod p.
$$
尤其 $\mathcal E(FR)$ 对上述所有 $R$ 都被 $p$ 整除。尾块满足 $T-E_b=pR$，$\deg R\le b<|D|$，从而
$\mathcal E(FT)\equiv\mathcal E(FE_b)\pmod{p^2}$。取 $R=E_b$ 作部分分式，再用 $\sum_{a\in D}w_a E_b(a)=1$，即得盒内公式。

同一论证允许将 $T$ 替换成任何次数至多 $b$、系数模 $p$ 等于 $E_b$ 的多项式。特别是对 $a\in D\cap[1,b]$，可以改为删去 $a+p$ 并保留 $a$。这种操作保持第六层的值，因此仅靠在这两个位置之间调换删根，无法消去一个原本非零的第六层。

## 连续奇数区间和两层消去的无穷族

设 $D=\{2i+1:L\le i\le m-1-h\}$，$n=m-L$，$n-h>b$。令 $V(i)=(-1)^b\binom{2i}{b} H_i$。插值点 $s=0$ 对应 $i=-1/2$，在模 $p$ 下等于 $m$。又因 $(-1)^b\binom{2m}b\equiv1$，上式就是从 $L,\ldots,m-1-h$ 外插到 $m$ 的 Newton 误差
$$
p^6 A(B)\equiv\frac12\sum_{k=n-h}^{n}\binom nk\Delta^k V(L)\pmod p.
$$
这条短尾公式适用于任意 $b$，其中 $h$ 是在删根区间上方保留的奇数根数。

当 $b=0$，用 $\Delta^k H_L=(-1)^{k-1}(k-1)!L!/(L+k)!$ 得
$$
p^6 A(B)\equiv
\frac{(-1)^{n-1}}{2\binom mL}
\sum_{j=0}^{h}\frac{(-1)^j\binom mj}{n-j}\pmod p.
$$
若 $h=0$，该值为单位。若 $h=1$，消去的条件为 $(1-m)n\equiv1$，即 $n\equiv2/3$。因此每个 $p\equiv1\pmod3$、$p\ge13$，可取 $d=p$、$L=(p-7)/6$、$h=1$，使第七和第六层同时消失。

当 $b=1$，$V(i)=-2iH_i$，而对 $k\ge2$ 有
$\Delta^k V(L)=2(L+k)\Delta^k H_L/(k-1)$。
对 $h=1$ 代入短尾，消去条件成为 $(2-m)n\equiv2$，即 $n\equiv4/5$。因此当 $p\equiv1,3\pmod5$ 且 $p$ 足够大时，可分别取 $n=(p+4)/5$ 或 $n=(2p+4)/5$，再令 $d=p+1$、$L=m-n$、$h=1$。

这两族最小删根与 $d$ 同阶。原来的正核切线估计仍给出指数衰减，因为取足够小的固定比例 $\lambda/d>0$ 时，删根的对数矩母函数损失为 $O(\lambda/d)\,d$，熵收益为 $dH(\lambda/d)$。这里的两层消去每个构造只保证一个由 $d$ 决定的大素数，因此分母对数只保证减少 $2\log p$。用于无理性证明还需要同一个构造在有正总权重的多段素数上取得相应的约分。

## 无尾块时的再下一层

取 $b=0$，并假定第六层已经消去。记
$$
S=\frac12\left(H_m-\sum_{a\in D}w_a H_{(a-1)/2}\right).
$$
此时 $S$ 是在 $p$ 处被 $p$ 整除的有理数。再展开一阶可得
$$
p^5 A(B)\equiv
\frac{S}{p}-\sum_{a\in D}w_a
\sum_{\substack{a<j<k<p\\2\mid k}}\frac1{jk}\pmod p.
$$
证明用 $\binom{p-1}k\equiv(-1)^k(1-pH_k+p^2\sum_{i<j\le k}(ij)^{-1})\pmod{p^3}$。对于每个奇数 $a$，将其后的奇偶相邻项配对。一次项给 $S_a=\sum_{a<k<p,\ 2\mid k}1/k$，二次项给 $-\sum_{a<k<p,\ 2\mid k}H_{k-1}/k$。二项式尾量外因子的修正为 $H_a-q_p(2)$，其中 $q_p(2)=(2^{p-1}-1)/p$。对 $a$ 乘权后，Fermat 商项为 $-q_p(2)S$，在此层归零，而 $H_a-H_{k-1}$ 给出上式的双和。最后由 $u_p\equiv1$ 将 $\mathcal E(B_0)/p^2$ 转回 $p^5 A(B)$。在核验的 $7\le p\le97$、$p\equiv1\pmod3$ 的 11 个样本中，所得余式全部非零。

[精确核验程序](../checks/zeta7-euler-deletion-sixth-layer-check.py)独立比较 Newton 差分、有理多项式的 Euler 泛函和二项式尾量。
