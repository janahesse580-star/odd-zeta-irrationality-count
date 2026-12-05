# 以可控整除关系选取合数分母

设 $N_s$ 为 $\zeta(3),\zeta(5),\ldots,\zeta(s)$ 中无理值的个数。继续使用稠密合数分母、轨道公因子和根约束行列式，本轮得到
$$
 \boxed{\displaystyle\liminf_{\substack{s\to\infty\\s\ {\rm odd}}}
 \frac{N_s(\log s)^{1/3}}{s^{2/3}}\ge
 \frac{13348903}{200000000}=0.066744515 .}
$$
新的分母选法扩大到两个相隔的区间，其中只在会发生三倍整除的那一段排除 $3$ 的倍数。各段的私有根方程个数分别平方，再计入公因子，保留了按总数统一作一次 Cauchy–Schwarz 时丢掉的量。 [已发布的三轮合稿](https://github.com/janahesse580-star/odd-zeta-irrationality-count/tree/v1.0.0) · [八段筛选的中间结果](odd-zeta-count-eight-band.md)

## 1. 分母选择和密度

取 $\delta=499/1000$、$\theta=287/1000$。分母始终是奇数 $b=ap$，其中 $a\le B^\delta$ 为奇数、$p$ 为素数。按 $b/B$ 划分四个区间，每个区间再等分成指定数目的小段：

| 区间 | 小段数 | 附加限制 |
| --- | ---: | --- |
| $(.201,.333]$ | 4 | 奇数 |
| $(.334,.603]$ | 5 | 奇数 |
| $(.603,.999]$ | 7 | 奇数且不被 3 整除 |
| $(.999,1]$ | 1 | 奇数 |

对小段 $(l_j,r_j]$，必须有 $l_j B/a<p\le r_j B/a$。独一的大素因子 $p>B^{1/2}$ 确定分解。任意两个选中分母均互不整除。确实，同在低段或同在高段的两个奇数之比小于 3；若一个高段分母是低段分母的倍数，唯一可能的倍数是 3（因为 $1/.201<5$），而对应高段位置在 $(.603,.999]$，已排除 $3$ 的倍数。这保留了各原分母的私有本原轨道。

在每个小段要求
$$
 \frac{\varphi(a)}a\ \ge\ t_j=\max(0,1-\theta/r_j+10^{-4}).
$$
由于 $p\to\infty$ 一致成立，这保证 $b-\varphi(b)\le\theta B$。沿用[八段筛选](odd-zeta-count-eight-band.md)的调和权 $1/[a\log(B/a)]$，总权常数为 $W=\frac12\log(1000/501)$。在奇数素因子 $3,5,\ldots,47$ 的每个固定整除模式中，模式概率为独立 Bernoulli 概率 $w(S)$，乘积 $\Phi(S)=\prod_{q\in S}(1-1/q)$ 给出有限部分。尾部 $\sum_{q>47,\,q\mid a}1/q$ 在每个固定模式下的极限均值至多 $1/250$。在排除 $3$ 的小段只计 $3\notin S$。这样用有理运算得到每段保留密度下界 $\ell_j$ 和保留后的无条件亏损上界 $e_j$。逐模式的两项估计为
$$
 \left(1-\frac{1/250}{1-t_j/\Phi}\right)_+\quad(\Phi>t_j),
 \qquad
 \min(1-t_j,\,1-\Phi+\Phi/250)\quad(\Phi\ge t_j).
$$
其他情形的密度或亏损取零。普通素数定理统一用于 $p$，每段的可用分母数除以 $B$ 至少趋近 $(r_j-l_j)W\ell_j$，而可用分母的总亏损除以 $B^2$ 至多趋近
$$
 U_j=(r_j-l_j)c_j W e_j,\qquad c_j=(l_j+r_j)/2 .
$$
每个小段的平均分母趋近 $c_j B$，因为这一均值对每个允许的 $a$ 一致成立。

精确核验给出可选数 $\lfloor k_j B\rfloor$，依次为以下整数乘 $10^{-5}B$ 后取整：
$$
 (1134,1134,1134,1133,\ 1846,1843,1836,1807,1746,\
   1287,1283,1276,1267,1255,1231,1222,\ 20).
$$
每段从排序的可用分母选一个连续窗口，使均值仍趋近 $c_jB$。记
$$
 K_*=\sum_j k_j,\quad z_j=k_j c_j,\quad Z_*=\sum_j z_j,\quad
 g_j=(z_j-U_j)_+,\quad S_*=\sum_j g_j,\quad W_*=\sum_j g_j^2/k_j .
$$
下界核验时用 $U_j$ 的向上有理界，因此最终使用的 $S_*,W_*$ 均为有理下界。选中分母数渐近为 $K_*B$，其中 $K_*=11227/50000$；所选分母大小之和渐近为 $Z_*B^2$，私有轨道数在第 $j$ 段至少为 $(g_j-o(1))B^2$。

## 2. 失活轨道和分段子式整除

沿用[稠密分母主证明](odd-zeta-count-dense-height.md)的逐点消元。令 $r_0=\lfloor\alpha K\rfloor$、$\alpha=29/40$，假设 $N_s\le r_0$，并补齐指标至 $r_0$ 个。任意 $r_0$ 列独立，核维数 $u=K-r_0$。若 $m_0$ 列失活，且失活共享轨道的指示向量模消元行空间有维数 $h$，则 $k\le u-m_0-h$。对于活跃分母的每个枢轴，所计失活轨道是它的真因子，亏损至多 $\theta B$。于是同一分块前缀论证给
$$
 Z-Z_a\le B\left[\left(1+\frac{\theta\alpha}{1-\alpha}\right)m_0+
                       \frac{\theta}{1-\alpha}h\right]+O(B^{1+\delta}).
$$
核验给出 $S_*/K_*>\max\{\theta,1-\alpha+\theta\alpha\}$。结合 $Z\ge (S_*-o(1))B^2$，得 $D\ge A n Z/u$ 可吸收两个系数。取 $A=1+2\tau$、$\tau=7/4$，则非零测试次数界
$$
 d\le A\eta n Z+O(nB^{1+\delta})+O_s(1),
 \qquad Z\le (Z_*+o(1))B^2 .
$$

在私有分母 $b$ 上，选中的 $R_b$ 行给最大子式提供 $b^{R_b(R_b-1)}$，这和辅助素数 $p>n$ 的整除相互独立。若独立行秩小于 $(1-\sqrt\eta)F$，其高度为 $e^{o(sn)}$ 如前。否则丢弃的方程只有 $o(F)$。第 $j$ 段的私有方程至少有 $(g_j-o(1))(A/2)nB^2$ 行。对每段单独用 Cauchy–Schwarz，
$$
 \sum_b R_b(R_b-1)\log b \ \ge\
 \left((A/2)^2 n^2 B^3 W_*-o(n^2 B^3)\right)\log B .
$$
这里的误差按先 $n\to\infty$ 后 $s\to\infty$ 理解。辅助素数仍至少扣去 $(F^2/u-o(n^2 B^3))\log B$。令 $z=Z/B^2$，则扣除后除以 $\eta F$ 给出高度率的系数
$$
 \frac A2\left(\frac{z}{(1-\alpha)K_*}-\frac{W_*}{z}\right)
 \le \frac A2\left(\frac{Z_*}{(1-\alpha)K_*}-\frac{W_*}{Z_*}\right)
$$
乘以 $B\log B/\eta$，其中右侧用 $z\le Z_*+o(1)$ 和单调性。

## 3. 参数和结论

取 $E=.396$、$\eta=Es/B^2$、$\beta=.41$、$B=\lfloor\beta(s^2/\log s)^{1/3}\rfloor$。配套程序核对的严格余量为
$$
 (1-AE Z_*)I(7/4)-1-
 \frac A2\left(\frac{Z_*}{(1-\alpha)K_*}-\frac{W_*}{Z_*}\right)
 \frac{2\beta^3}{3E}>0.004 .
$$
误差项 $B^{1+\delta}=o(s)$，各分子的次数 $D/n=O(B)=o(s)$。因此原来的非零测试清分母后仍具有严格负的实指数，与整数性矛盾。由 $N_s>r_0$ 得到常数 $\alpha K_*\beta$。本轮改进分母密度及系数高度，仍保留 $(\log s)^{1/3}$ 的损失。 [精确核验](../checks/odd-zeta-count-mixed-band-check.py)
