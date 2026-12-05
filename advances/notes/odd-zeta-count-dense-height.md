# 稠密分母和根约束矩阵的公因子

记 $N_s$ 为 $\zeta(3),\zeta(5),\ldots,\zeta(s)$ 中无理值的个数。本轮得到
$$
 \boxed{\displaystyle\liminf_{\substack{s\to\infty\\s\text{ 为奇数}}}
 \frac{N_s(\log s)^{1/3}}{s^{2/3}}\ \ge\ \frac{3964143}{100000000}=0.03964143.}
$$
上一个合数分母下界的常数为 $0.002948$。这里使用更密的分母集合，控制其平均大小，同时利用根约束矩阵最大子式的两段素数公因子减少系数高度。前四节给出 $0.0312$，第五节保留素数估计中的对数权重以取得上面的常数。 [合数分母与轨道秩亏](odd-zeta-count-dense-composite.md) · [两段公因子原型](odd-zeta-count-height-gcd.md)

## 1. 分母密度与平均大小

固定 $\delta=49/100$，取 $a\le B^\delta$、$(a,30)=1$。在与 30 互素的这些整数上，以 $1/a$ 为权，权重总和为 $(4/15)\delta\log B+O(1)$，由容斥得到。若 $q$ 为素数，以 $a=qm$ 换元可知 $\mathbb E\sum_{q\mid a}1/q\le\sum_{q\ge7}1/q^2<13/250$。上界由枚举到 2000 后用 $1/2000$ 作整数尾界复算。因此满足 $\sum_{q\mid a}1/q\le39/200$ 的 $a$ 保留至少 $11/15$ 的调和权重。

对这些 $a$ 选素数 $p$ 于 $(3B/(20a),B/a]$，令 $b=pa$。对大 $B$，$p>B^{1/2}$，不同配对给出不同的 $b$，且 $\varphi(b)\ge (4/5)b$。每个符合条件的 $a$ 至少给出 $21B/(25a\log B)$ 个素数 $p$。这可由素数定理得到，本轮也用工作台的显式估计直接给出：对 $x\ge10^{11}$，将模 12 的四个互素类估计分别在 $\lfloor x\rfloor$ 与 $\lfloor3x/20\rfloor$ 相减，并求和。主项至少为 $.85x-1$，两端的误差合计至多 $1.15x/(210\cdot22)$。扣除真素数幂的贡献至多 $\sqrt{x}\log x$，得到
$$
 \#\{p\text{ 为素数}:\ 3x/20<p\le x\}\ge .849x/\log x .
$$
原定理要求端点至少为 $8\cdot10^9$，这里均满足。取 $x=B/a$ 时 $x\ge B^{.51}$，故对 $B\ge10^{22}$ 可用该显式估计。 [工作台的模 12 Lean 定理](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/fd33419e03def610484010776c3d8edcdedfb029/lean/Conjectures/Cuts/Task6cbdaf9711f03fb9f6b25767.lean#L17105)

这样得到的分母总数至少为
$$
 \left(\tfrac{21}{25}\tfrac{49}{100}\tfrac4{15}\tfrac{11}{15}+o(1)\right)B>.08B.
$$
由普通素数定理和分部求和，每个 $a$ 所得 $b$ 的平均值是 $(.575+o(1))B$，误差对 $a\le B^\delta$ 一致。全体的平均值也一样。按大小排列这些 $b$，取连续的 $K=\lfloor.08B\rfloor$ 个，使均值与全体均值相差至多 $B/K$。首尾窗口的均值夹住全体均值，每滑动一项改变至多 $B/K$，所以一定能选到。于是已选均值在 $[.57B,.58B]$。各 $b$ 与 30 互素，任意两个的比小于 $20/3<7$，所以两者互不整除，每个 $b$ 都有私有本原轨道。

## 2. 补足消元指标，并控制共享轨道的损失

取 $r_0=\lfloor3K/4\rfloor$、$u=K-r_0$。反设 $N_s\le r_0$，补充其他奇数指标，使消元约束恰有 $r_0$ 个。用各原分母的全非整数网格得到系数 $b^i-1$，仍有任意 $r_0$ 列独立的性质。设 $m_0$ 个原分子恒为零。对其余 $A_0=K-m_0$ 个活跃坐标，令 $u_a=A_0-r_0=u-m_0$、$k$ 为分子张成秩。沿用稠密分母证明的记号，$v$ 是失活共享轨道指示向量空间的维数，$\ell$ 是它与消元行空间的交维数，$h=v-\ell\le u_a-k$。

各分块的加权前缀论证给出 $h+1+v_{\max}\ge v(u_a+1)/A_0$，当交为零时同样成立。写 $\alpha_0=r_0/K\le3/4$，由于 $u_a/A_0=1-\alpha_0-\alpha_0m_0/A_0$ 和 $v\le A_0$，可得 $v\le4h+3m_0+O(B^\delta)$，其中 $v_{\max}=O(B^\delta)$。私有本原轨道保证任一被选活跃枢轴 $b$ 对应的失活分数只能来自其真因子，权重至多 $b-\varphi(b)\le B/5$。计入无活跃倍数的 $m_0B$ 和小分母的 $O(B^{2\delta})$，得到
$$
 Z-Z_a\le B(1.6m_0+.8h)+O(B^{1+\delta})
 \le 1.6B(u-k)+O(B^{1+\delta}).\tag{1}
$$
其中 $Z$ 是所有约分分母的本原格点数，$Z_a$ 为合并后非零分子的格点数。平均大小给出 $.456KB\le Z\le .58KB$。下界只计私有轨道，上界用 $\sum_{d\mid b}\varphi(d)=b$。[稠密分母的原分组证明](odd-zeta-count-dense-composite.md)

取 $\tau=7/4$、$A=1+2\tau=9/2$，令 $n$ 为 4 的正倍数。置 $\eta=(11/10)s/B^2$、根方程数 $F=(A/2)n Z$ 和分子次数界 $D=2\lceil(1+\eta)F/u\rceil$。取 $B\asymp (s^2/\log s)^{1/3}$，则 $\eta\to0$，且 $D\ge (1.824+o_s(1))A n B$，可以吸收 (1)。约去移位余子式的共同零点后，存在次数小于 $d$ 的非零测试，其中
$$
 d\le A\eta n Z+O(nB^{1+\delta})+O_s(1),\qquad
 \limsup_{n\to\infty}\frac{d}{sn}\le .22968+o_s(1). \tag{2}
$$
这是因为各活跃轨道连续置零长度为 $An$，公共因子次数为 $(An-k)Z_a$。合并分数头部的整数化以及私有轨道两端留数的非零性，继续按原证明处理。

## 3. 根约束的整数矩阵

未知数个数 $M=u(D/2+1)$。取整数化后的根方程的任一独立行系，其行数为 $R\le F$，矩阵记为 $C$。记 $G$ 为其最大子式的最大公因子。由 Bombieri–Vaaler 的 Siegel 引理，可取非零整数解，最大坐标 $L_n$ 满足
$$
 \log L_n\le\frac{\frac12\log\det(CC^{\mathsf T})-\log G}{M-R} . \tag{3}
$$
也可用格的标准推导：行格的饱和指标为 $G$，原始正交核格的余体积等于饱和行格的余体积，再用 Minkowski 定理，给 (3) 右边增加 $O(\log M)$，在这里不改变极限。 [Bombieri–Vaaler 原文](https://doi.org/10.1007/BF01393823)

对一个约分分母为 $d$ 的约束，用 $d^D\prod_{q\mid d,\,q\,\mathrm{prime}}q^{\lfloor D/(q-1)\rfloor}$ 清分母。因为 $\sum_{q\mid d}\log q/(q-1)=o(\log B)$ 一致成立，每行系数对数至多 $D(\log B+o(\log B))+O(D+n)+O_s(1)$。前一估计可把 $q$ 按是否大于 $(\log B)^2$ 分开，对小项用全部整数的调和加权和，对大项用 $\sum_{q\mid d}\log q\le\log B$。于是 Hadamard 给出 $\frac12\log\det(CC^{\mathsf T})\le(1+o_s(1))DR\log B+o_s(n^2)$。

**来自分母的素数。** 对每个私有分母 $b$，设所选独立行中属于该组的行数为 $R_b$。在素数 $q\mid b$ 处，写根为 $x=m/b$。由于测试为偶多项式，清分母的行可以按幂 $x^{D-2j}$ 展开，第 $j$ 层含有 $q^{2jv_q(b)}$。该组每一层的系数行向量只依赖 $b,j$，不依赖节点 $m$。多线性展开时，同组中有两行取同一层就为零，所以 $R_b$ 个节点至少贡献 $v_q(b)R_b(R_b-1)$ 的赋值。如果同一个素数整除多个私有分母，对这些组同时展开，指数逐组相加。因而这段公因子的对数至少为
$$
 \sum_b R_b(R_b-1)\log b . \tag{4}
$$

**大于 $n$ 的辅助素数。** 对 $n<p\le Bn$ 的素数，所有行的分母乘数和 Taylor 基的系数分母都是 $p$ 单位。按 $x^2\bmod p$ 分组。固定余数 $y$ 和 Taylor 层 $j$，行的系数向量落在 $u$ 维空间内，因为每个格点的约束线性组合都来自消元零空间的 $u$ 个多项式。因此若该类有 $R_y$ 行，至少出现 $\sum_{j=0}^{R_y-1}\lfloor j/u\rfloor$ 层 $p$。至多有 $(p+1)/2$ 个平方类，Cauchy–Schwarz 给出
$$
 v_p(G)\ge\frac{R^2}{u(p+1)}-\frac R2 .
$$
对该段求和，先固定 $s$ 用素数定理令 $n\to\infty$，得到 $(R^2/u)\log B-O(RBn)+o_s(n^2)$ 的对数公因子。这段素数与 (4) 不交。 [平方类分组及原素数分母上的精确核验](odd-zeta-count-height-gcd.md)

若 $R<(1-\sqrt\eta)F$，仅 Hadamard 与 $M-R\ge\sqrt\eta F$ 就给 $\limsup_n\log L_n/n=O(B\log B/\sqrt\eta)=o(s)$。其余情形中，$R=(1-o_s(1))F$；原私有行数至少为 $(4/5)F$，独立行仍保留至少 $(4/5-o_s(1))F$ 个私有行。因为 $b> .15B$，由 Cauchy–Schwarz，(4) 至少为 $(.64-o_s(1))F^2\log B/K-o_s(n^2)$。将两段扣除代入 (3)，使用 $D=2(1+\eta)F/u+O_s(1)$、$M-R\ge\eta F$，得
$$
 \limsup_{n\to\infty}\frac{\log L_n}{n}
 \le\left(\frac A2\frac{.58}{.25}(1-.64\cdot.25)+o_s(1)\right)
 \frac{B\log B}{\eta}
 =\bigl(4.3848+o_s(1)\bigr)\frac{B\log B}{\eta} .
$$
这里先固定 $s$ 令 $n\to\infty$，再令 $s\to\infty$。

## 4. 代入并得出矛盾

取 $B=\lfloor.52(s^2/\log s)^{1/3}\rfloor$。由上一节及 $\log B/\log s\to2/3$，有 $\limsup_n \log L_n/n\le(.37365937+o_s(1))s<.374s$。由 (2) 及 $D/n=O(B)=o(s)$ 有 $(D+d)/n\le.231s$ 对充分大的 $s,n$ 成立。对由周期性留数论证选出的非零测试，归一化实指数除以 $sn$ 至多
$$
 1+.374-.769 I(7/4)+o_s(1)<0,
$$
其中 $I(7/4)>9/5$。与非零整数矛盾。所以 $N_s>r_0$，给出常数 $(3/4)\cdot.08\cdot.52=.0312$。

## 5. 保留分母供应中的对数权重

对 $a\le B^\delta$、$(a,30)=1$ 改用权重 $1/(a\log(B/a))$。由第一节的调和和与分部求和，总权趋向 $(4/15)\log(1/(1-\delta))$。固定任一素数 $q\ge7$，令 $a=qm$。被 $q$ 整除的权重趋向总权的 $1/q$，因为上端变为 $B^\delta/q$，对数分母变为 $\log(B/q)-\log m$，这两处变化都不影响分部求和的主项。对所有 $q\le B^\delta$，除去 $1/q$ 后的剩余权重有统一的常数上界，这是由 $\log(B/qm)\ge(1-\delta)\log B$ 和调和和界得到的。因此用 $1/q^2$ 作支配，$\mathbb E\sum_{q\mid a}1/q$ 仍趋向 $\sum_{q\ge7,\,q\,\mathrm{prime}}q^{-2}<13/250$。保留条件 $\sum_{q\mid a}1/q\le39/200$ 后，权重至少占 $11/15$。将第一节的工作台显式素数估计用于 $x=B/a$，得到可选分母数至少为
$$
 \left(.849\cdot\frac4{15}\cdot\frac{11}{15}\log\frac{100}{51}+o(1)\right)B>.111B .
$$
各固定 $a$ 的区间仍相同，故全体均值仍为 $(.575+o(1))B$。取 $K=\lfloor .111B\rfloor$ 个平均值在 $[.574B,.576B]$ 的分母，取 $r_0=\lfloor.71K\rfloor$，$u=K-r_0$。这时重算第二节的前缀不等式，得到
$$
 Z-Z_a\le B\left[\left(1+\frac{.2\cdot.71}{.29}\right)m_0+
                      \frac{.2}{.29}h\right]+O(B^{1+\delta}).
$$
两项系数都小于 $.8\cdot.574/.29$，所以仍可由 $D\ge An Z/u$ 吸收。取 $\eta=.775\,s/B^2$，$B=\lfloor.503(s^2/\log s)^{1/3}\rfloor$。由 $Z\le .576 K B$，有 $\limsup_n d/(sn)\le .2229768+o_s(1)$，并有 $D/n=o(s)$。第三节的两项公因子照样适用，给出
$$
 \limsup_n \frac{\log L_n}{sn}
 \le \frac{2}{3}\frac{(A/2)(.576)(1/.29-.64)(.503)^3}{.775}+o_s(1)<.3986 .
$$
取 $(D+d)/(sn)\le .2231$，用 $I(7/4)>1.802$ 得 $1+.3986-.7769 I(7/4)<0$。这与整数性矛盾，故 $N_s>r_0$；主常数为 $.71\cdot.111\cdot.503=.03964143$。 [精确数值与子式核验](../checks/odd-zeta-count-dense-height-check.py)

在这套参数估计中，实次数与系数高度的预算分别含有 $\eta B^2$ 和 $B\log B/\eta$。调节 $\eta$ 会在两项间重新分配代价；两项之和的最小量级为 $\sqrt{B^3\log B}$。要去掉当前的对数，需要进一步降低其中一项的估计，或另作构造。 [稠密分母原证明](odd-zeta-count-dense-composite.md)
