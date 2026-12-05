# Euler 删根方法中最坏余类预算的严格限制

在[正 Euler 删根构造](zeta7-euler-root-deletion.md)中，设保留根集合为 $K=\{1,\ldots,r\}\cup U$，其中 $U$ 只含大于 $r$ 的奇数，各根的素因子均不超过 $r$，最大根为 $O(r)$。记正实余项为 $L$。则原先用最坏余类亏损给出的充分整数化因子 $D_\gamma$ 满足
$$
\log(D_\gamma L)\ \ge\
(5+\gamma_{\rm E}-\log2)r+
\gamma_{\rm E}|U|+\sum_{j\in U}\log(j/r)-o(r),
$$
这里 $\gamma_{\rm E}$ 是 Euler 常数。即使省略二进制整数化，单靠该充分预算也不能完成这一范围的正删根构造。结论只针对这个上界所定义的因子，实际有理分母仍可能更小。

## 余类平均给出的下界

沿用 $e_p=\max_{j\in K}v_p(j)$ 和 $n_{p^a}(t)=|\{j\in K:j\equiv t\bmod p^a\}|$，记
$$
\gamma_p=\sum_{a=1}^{e_p}n_{p^a}(0)-
\min_t\sum_{a=1}^{e_p}n_{p^a}(t),\qquad
D_\gamma=\prod_{\substack{p\le r\\p\ {\rm odd}}}
p^{7e_p+(\gamma_p-1)_+}.
$$
这里 $|K|=r+|U|$。在 $p^{e_p}$ 个余类中取平均，得到
$$
\gamma_p\ge\sum_{j\in K}v_p(j)-|K|\sum_{a\ge1}p^{-a}.
$$
因此乘以 $\log p$ 对奇素数求和，并用 $(\gamma_p-1)_+\ge\gamma_p-1$，有
$$
\sum_{p\ {\rm odd}}(\gamma_p-1)_+\log p
\ge
\sum_{j\in K}\log(j/2^{v_2(j)})
-|K|\sum_{\substack{p\le r\\p\ {\rm odd}}}\frac{\log p}{p-1}
-\sum_{\substack{p\le r\\p\ {\rm odd}}}\log p.
$$
所需常数可直接由素数定理得到。阶乘恒等式给出
$$
\sum_{n\le r}\frac{\Lambda(n)}n
=\frac{\log(r!)}r+\frac1r\sum_{n\le r}\Lambda(n)\{r/n\}.
$$
固定 $\epsilon>0$，第二项在 $\epsilon r\le n\le r$ 上由素数定理趋于黎曼积分；余段绝对值不超过 $\psi(\epsilon r)/r$。令 $\epsilon\to0$，该项趋于 $\int_0^1\{1/x\}\,dx=1-\gamma_{\rm E}$。积分值可按区间 $[1/(j+1),1/j]$ 求和。补上 $p\le r,\ p^a>r$ 的素数幂项只增加 $o(1)$，故奇素数和为 $\log r-\gamma_{\rm E}-\log2+o(1)$。

另一方面，前缀根的奇部分之积满足 $\log(r!)-v_2(r!)\log2=r\log r-r-r\log2+o(r)$。因 $U$ 内的根均为奇数，代入即得
$$
\sum_{p\ {\rm odd}}(\gamma_p-1)_+\log p
\ge
(\gamma_{\rm E}-2)r+(\gamma_{\rm E}+\log2)|U|
+\sum_{j\in U}\log(j/r)-o(r).
$$
前缀还保证 $\sum_{p\ {\rm odd}}7e_p\log p\ge7r-o(r)$。同一平均论证若不减去 $\sum_{p\le r}\log p$，还表明所有奇素数上均有 $\gamma_p=0$ 时，$|U|\le ((1-\gamma_{\rm E})/(\gamma_{\rm E}+\log2)+o(1))r$。

## 删根形式的实下界

令 $E_H(s)=\prod_{j=1}^H(1-s/j)$。删去 $j$ 根有精确的正展开
$$
\frac{E_H(s)}{1-s/j}=\sum_{h=j-1}^{H-1}
\frac{\binom h{j-1}}{\binom Hj}E_h(s).
$$
乘回 $1-s/j$ 可用相邻 $E_h$ 的递推逐项核对。系数非负且和为一。把所有待删根按从大到小处理，便得到保留根多项式是 $E_h$ 的凸组合，且 $h\le |K|$。

因此其交错生成核在 $0<x<1$ 上至少为 $x^{|K|}/(1+x)^{|K|+1}$。逆截取的系数都非负，常数系数为一。只保留这项，在 $1-1/|K|\le x\le1-1/(2|K|)$ 上积分，得到
$$
L\ge c_0\,2^{-|K|}|K|^{-7}
$$
其中 $c_0>0$ 为绝对常数。这个实下界与上一节的算术下界合并即得结论。

因此推进该删根构造需要直接控制 Euler 泛函对亏损余类的交错收缩，或使用不同的分母机制。仅优化这里的最坏余类数字，无法使这项充分整数化通过。
