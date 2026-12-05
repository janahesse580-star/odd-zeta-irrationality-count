# 八段合数分母的无理值计数常数

记 $N_s=\#\{i=3,5,\ldots,s:\zeta(i)\notin\mathbb Q\}$。对稠密分母的消元、余子式与高度证明，按分母大小分段控制欧拉函数的绝对亏损，可以得到
$$
 \boxed{\displaystyle\liminf_{\substack{s\to\infty\\s\text{ 为奇数}}}
 \frac{N_s(\log s)^{1/3}}{s^{2/3}}\ \ge\
 \frac{563469633}{10000000000}=0.0563469633.}
\tag{1}
$$
这个估计提高了常数，增长阶仍是 $s^{2/3}/(\log s)^{1/3}$。本说明使用已经证明的分数头部整数化、周期留数非零性和方程格的两项公因子，各节给出改变分母选择后所需的新临界量。 [稠密分母主证明](odd-zeta-count-dense-height.md) · [合数根方程的公因子](odd-zeta-count-dense-height-gcd.md)

## 1. 分带并分别计算分母数和亏损

设 $\delta=499/1000$、$\theta=19/50$。用端点
$$
 x_j=\frac{17}{50}+\frac{33j}{400}\quad(0\le j\le8)
$$
将 $(.34B,B]$ 分成八段 $(x_jB,x_{j+1}B]$。每段内选 $b=ap$，其中 $a\le B^\delta$ 是奇数，$p$ 是位于 $(x_jB/a,x_{j+1}B/a]$ 的素数。因 $p>B^{1/2}$，每个 $b$ 的分解唯一。两条原分母若存在整除关系，比例是一个至少为三的奇数。而这里分母之比至多 $50/17<3$，故没有这样的关系，每组保有其私有本原轨道。

第 $j$ 段要求
$$
 \frac{\varphi(a)}a \ge t_j,\qquad
 t_j=\max\{0,1-\theta/x_{j+1}+1/10000\}.
$$
因 $p\to\infty$ 一致成立，这保证 $b-\varphi(b)\le\theta B$ 对大 $B$ 成立。此条件控制失活共享轨道的损失。为了估计全部私有根方程的高度，还需要分段的欧拉函数总和。

对 $a$ 用权重 $w_B(a)=1/[a\log(B/a)]$，只取奇数 $a\le B^\delta$。其权重和趋于 $W=\tfrac12\log(1000/501)$，由分部求和得到。固定奇素数集合
$$
 \mathcal P=\{3,5,7,11,13,17,19,23,29,31,37,41,43,47\}.
$$
对于 $S\subset\mathcal P$，恰含这些素因子的模式有极限概率
$$
 w(S)=\prod_{q\in S}\frac1q\prod_{q\in\mathcal P\setminus S}(1-1/q).
$$
为证此式，先对任一固定除数集合换元 $a=m a'$。因 $m$ 固定，去掉 $1/m$ 后的权重比一致趋于一，且删除的顶部区间的权重趋零，再用容斥。此论证还给任一固定 $q>47$ 在该模式下的条件概率趋于 $1/q$。可以取极限穿过 $\sum_{q>47}q^{-1}\mathbf1_{q\mid a}$，因为无条件的整除概率一致为 $O(1/q)$，而固定模式的概率有正极限。所以每个模式的条件尾期望至多 $\mathcal U=1/250$。这个上界可枚举素数至 10000，再补 $1/10000$ 的整数尾界。

设 $P(S)=\prod_{q\in S}(1-1/q)$。在模式 $S$ 中，
$\varphi(a)/a\ge P(S)(1-\sum_{q>47,\ q\mid a}1/q)$。于是对于门槛 $t_j$，可积求和的条件保留率有下界
$$
 \max\!\left(0,1-\frac{\mathcal U}{1-t_j/P(S)}\right)\qquad(P(S)>t_j),
$$
其余模式可使用零下界。另一方面，保留位置的亏损期望有上界
$$
 \min\{1-t_j,\ 1-P(S)+P(S)\mathcal U\}\qquad(P(S)\ge t_j).
$$
这里的期望包含保留指示函数。若 $P(S)<t_j$，该模式不能保留。记按概率 $w(S)$ 加权的两个界分别为 $l_j$ 和 $e_j$。

由素数定理，对每段，分母数除以 $B$ 的下界为 $(x_{j+1}-x_j)Wl_j+o(1)$。全部合格分母的平均值在该段为 $(x_j+x_{j+1})B/2+o(B)$，因为对任意一个合格的 $a$，这一平均值由素数定理一致给出。以 $B^2$ 除全部合格分母的 $\sum_b(b-\varphi(b))$，上界为
$$
 (x_{j+1}-x_j)\frac{x_j+x_{j+1}}2 We_j+o(1).
$$
这用同一素数定理的加权版本，且可忽略 $p$ 自身的亏损，因为 $p\to\infty$ 一致成立。

配套精确复算逐模式验证，八段可分别选取 $\lfloor K_jB\rfloor$ 个分母，其中
$$
 (K_j)_{j=0}^{7}=\frac1{100000}(2832,2828,2823,2806,2741,2575,2467,2347).
$$
每段选按大小排列的一个等长连续窗口，使其平均值仍为该段中心加 $o(B)$。这样的窗口存在，因为首尾均值夹住全体均值，相邻窗口的平均值只改变 $O(1)$。合计选取的分母数记 $K$，得到
$$
 \frac KB\to K_\star=\frac{21419}{100000},\qquad
 \frac{\sum_b b}{B^2}\to z_\star=\frac{11282287}{80000000}.
\tag{2}
$$
精确上界给出所选分母的 $\sum_b(b-\varphi(b))/B^2< (1-103/125)z_\star$ 对大 $B$ 成立。记 $\bar\kappa=103/125$、$\mu=z_\star/K_\star$。因此原证明中的总轨道权重 $Z$ 和私有轨道权重 $S_{\rm priv}$ 满足
$$
 Z\le(z_\star+o(1))B^2,\qquad
 S_{\rm priv}\ge(\bar\kappa z_\star-o(1))B^2,\qquad
 S_{\rm priv}\ge(\bar\kappa-o(1))Z.
\tag{3}
$$

## 2. 消元、失活损失和矩数

假设 $N_s\le r_0$，其中 $r_0=\lfloor\alpha K\rfloor$、$\alpha=37/50$，并补齐消元指标到 $r_0$ 个。任意 $r_0$ 列独立，故消元核维数为 $u=K-r_0$。按原证明，若有 $m_0$ 个失活列，剩余活跃列上的共享轨道关系模消元行空间的维数为 $h$，则分子张成秩 $k\le u-m_0-h$。共享失活指示向量空间的维数 $v$ 同时满足
$$
 v\le \frac{h+\alpha m_0+O(B^\delta)}{1-\alpha}.
$$
这是加权前缀论证给出的 $h+O(B^\delta)\ge v(u_a+1)/A_0$ 的改写，其中 $A_0=K-m_0,\ u_a=A_0-r_0$。失活共享轨道的每一个选中私有枢轴的权重损失至多 $\theta B$，因为该枢轴只分配真因子。完全没有活跃倍数的轨道损失至多 $m_0B$。因而
$$
 Z-Z_a
 \le B\left[\left(1+\frac{\theta\alpha}{1-\alpha}\right)m_0
             +\frac{\theta}{1-\alpha}h\right]+O(B^{1+\delta}).
\tag{4}
$$
这里 $Z_a$ 为合并后仍有非零分子的轨道数。小分母的损失仍由 $O(B^{2\delta})$ 控制。

取 $\tau=7/4$、$A=1+2\tau=9/2$，使 $n$ 沿 4 的倍数趋于无穷。设 $F=(A/2)n Z$、$\eta=E s/B^2$、$E=7/20$、$D=2\lceil(1+\eta)F/u\rceil$。用 (3)，可吸收 (4)，因为
$$
 \bar\kappa\mu >1-\alpha+\theta\alpha=\frac{1353}{2500}.
$$
等价地，$D/(A n B)$ 的下界 $\bar\kappa\mu/(1-\alpha)+o(1)$ 大于 (4) 里面的两个系数。原余子式公共零点论证便给出非零测试的次数 $j<d$，其中
$$
 d\le A\eta n Z+O(nB^{1+\delta})+O_s(1).
$$
按照先 $n\to\infty$ 后 $s\to\infty$ 的顺序，取 $B\asymp (s^2/\log s)^{1/3}$，有 $B^{1+\delta}=o(s)$，所以 $d/(sn)\le A E z_\star+o(1)$。整数化及周期性留数矛盾原样适用。 [共享轨道损失和余子式](odd-zeta-count-dense-height.md)

## 3. 高度与精确的参数余量

保持原两段公因子估计。若独立根方程的秩 $R<(1-\sqrt\eta)F$，则剩余自由度足够大，$\log L_n/n=o(s)$。若 $R\ge(1-\sqrt\eta)F$，则辅助素数的公因子对数至少为 $(F^2/u)(1-o(1))\log B$，分母素数给出至少
$$
 \left(\frac{\bar\kappa^2 F^2}{K}-o(F n B)\right)\log B
$$
的私有行贡献，因为私有方程至少有 $(\bar\kappa-o(1))F$ 行。原行格对数上界为 $(D F+o(FnB))\log B$，剩余自由度至少为 $\eta F$。合并取
$$
 \frac{\log L_n}{n}\le
 \left[\frac A2\,\mu\left(\frac1{1-\alpha}-\bar\kappa^2\right)+o(1)\right]
 \frac{B\log B}{\eta}.
$$
最后取 $B=\lfloor \beta(s^2/\log s)^{1/3}\rfloor$、$\beta=711/2000$。用 $I(7/4)>901287/500000$，复算给出下列严格正余量：
$$
 (1-AEz_\star)\frac{901287}{500000}
 -1-\frac A2\,\mu\left(\frac1{1-\alpha}-\bar\kappa^2\right)\frac{2\beta^3}{3E}
 =\frac{50841518962815151213}{77965160000000000000000}.
$$
所以原构造中的非零整数绝对值小于一，矛盾。故 $N_s>r_0$，得到 (1) 的系数 $\alpha K_\star\beta$。此结果仍是无理值个数的下界，未确定 $\zeta(7)$ 单独的无理性。

复算使用有理运算，验证了 8 段分母下界、欧拉函数总亏损上界和两个严格余量。 [精确核验脚本](../checks/odd-zeta-count-eight-band-check.py)
