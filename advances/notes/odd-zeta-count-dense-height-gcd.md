# 稠密合数分母的方程格公因子

令 $N_s=\#\{i=3,5,\ldots,s:\zeta(i)\notin\mathbb Q\}$。合并[稠密合数分母](odd-zeta-count-dense-composite.md)和[方程格公因子](odd-zeta-count-height-gcd.md)，并重新计算合数分母的密度，可得
$$
\boxed{\displaystyle\liminf_{\substack{s\to\infty\\s\text{ 为奇数}}}
  \frac{N_s(\log s)^{1/3}}{s^{2/3}}\ \ge\ \frac{300963}{20000000}=0.01504815.}
\tag{1}
$$
这个改进保留同一增长阶。高度估计仍含一个 $\log B$ 因子，最后一节说明这项估计中该因子的来源。 [稠密分母原证明](odd-zeta-count-dense-composite.md) · [素数分母的方程格方法](odd-zeta-count-height-gcd.md)

## 1. 分母的密度与平均值

固定 $\delta=49/100$、$\lambda=3/5$，令 $X=B^\delta$ 和 $Q=\prod_{q<17,\ q\text{ 为素数}}q$。取
$$
 b=ap,\quad a\le X,\quad(a,Q)=1,\quad \sum_{q\mid a,\ q\text{ 为素数}}q^{-1}\le 3/40,
 \quad \lambda B/a<p\le B/a,\quad p\text{ 为素数}.
$$
每个 $b$ 的这样分解唯一，因为 $p>\lambda B^{1-\delta}>B^{1/2}$，且 $a<B^{1/2}$。对充分大的 $B$，有 $\varphi(b)\ge (23/25)b$，因为 $\varphi(a)/a\ge37/40$ 及 $p\to\infty$。

素数定理对 $B/a\ge B^{1-\delta}$ 一致成立。用于计算分母数的权重是
$$
 w_B(a)=\frac1{a\log(B/a)}.
$$
由固定模 $Q$ 下的周期计数及分部求和，
$$
 W_B=\sum_{\substack{a\le X\\(a,Q)=1}}w_B(a)
 =\frac{\varphi(Q)}{Q}\log\frac{1}{1-\delta}+o(1).
$$
在以 $w_B(a)/W_B$ 为权的分布中，任一固定素数 $q\ge17$ 整除 $a$ 的概率趋于 $1/q$。代入 $a=qm$ 即可验证。固定 $q$ 时，权重之比除去 $1/q$ 的因子后一致趋于一，少取的最高区间 $(X/q,X]$ 的权重趋于零。对任意 $q$ 也有概率上界 $1/[q(1-\delta)]$，因为 $\log(B/(qm))\ge(1-\delta)\log B$ 且 $\log(B/m)\le\log B$。故用支配收敛，对不小于 17 的素数倒数和的期望有
$$
 \limsup_{B\to\infty} \mathbb E\!\sum_{q\mid a,\ q\text{ 为素数}}\frac1q
 \le \sum_{q\ge17,\ q\text{ 为素数}}\frac1{q^2}<\frac{18}{1000}.
$$
最后一个不等式可用素数枚举至 1000，再补 $1/1000$ 的上界验证。因此，满足所需倒数和条件的 $a$ 保留了至少 $19/25$ 的总权。由素数定理将 $a$ 的权重换成分母数量，下界系数为
$$
 (1-\lambda)\frac{19}{25}\frac{\varphi(Q)}{Q}\log(100/51)
 =\frac25\frac{19}{25}\frac{192}{1001}\log(100/51)>\frac{39}{1000}.
$$
此外，对每个 $a$，对应的 $b=ap$ 的平均值都是 $((1+\lambda)/2+o(1))B$，一致误差亦由素数定理与分部求和得到。因此全部合格 $b$ 的均值为 $(4/5+o(1))B$。

反设 $r=N_s\le\rho B$，其中 $\rho=39/2000$，从该族选最小的 $2r$ 个分母。比较子群和全族的均值。记 $\mathcal D$ 为它们的约分分母集合，排除 1，并定义
$$
 Z=\sum_{d\in\mathcal D}\varphi(d),\quad S=\sum_{b\in\mathcal B}\varphi(b),\quad
 \kappa=\frac{23}{25}.
$$
由于不同 $b$ 均在 $(3B/5,B]$，它们互不整除，故 $S\le Z$。又有
$$
 Z\le\sum_{b\in\mathcal B}(b-1)\le (8/5+o(1))rB,\qquad S\ge \kappa Z. \tag{2}
$$

## 2. 公共零点和矩数

取 $\tau=7/4$，令 $A=1+2\tau=9/2$，并沿 $4\mid n$ 的正整数取极限。选
$$
 \eta=E s/B^2,\qquad E=8/5,\qquad
 F_d=(A/2)n\varphi(d),\quad F=(A/2)n Z,\quad
 D=2\lceil(1+\eta)F/r\rceil,\quad M=r(D/2+1).
$$
沿用稠密证明的同一消元矩阵及合并分子。矩阵满行秩，零空间维数 $u=r$，且 $M-F\ge\eta F$。

设 $k$ 是实际非零分子的张成维数。稠密证明的失活估计，可将其中的 $\varphi(b)\ge.9b$ 换为 $\varphi(b)\ge\kappa b$。具体地，大素数块的失活权重至多 $(1-\kappa)Bv$，其余部分不变。若有 $m_0$ 个失活列，新增失活关系模消元行空间的维数为 $h$，则 $k\le r-m_0-h$、$v\le 2h+m_0+O(B^\delta)$。故
$$
 Z-Z_a\le B[(2-\kappa)m_0+2(1-\kappa)h]+O(B^{1+\delta})
 \le (2-\kappa)B(r-k)+O(B^{1+\delta}).
$$
由 $\lambda=3/5$、$\kappa=23/25$，有 $Z/r\ge 2\lambda\kappa B=1.104 B$ 且 $2-\kappa=1.08$。所以 $D\ge (2-\kappa)A nB$ 足以吸收失活损失。公共因子现在有次数 $(An-k)Z_a$，余子式约分后给出一个非零测试，次数 $j<d$，并有
$$
 d\le rD-An Z+O(nB^{1+\delta})+O_s(1)
 \le A\eta nZ+O(nB^{1+\delta})+O_s(1). \tag{3}
$$
这里整数化、私有轨道非零性及公共零点论证都沿用稠密证明，截断 $\tau n$ 替代 $3n/2$。因 $\delta<1/2$，下面的尺度 $B\asymp(s^2/\log s)^{1/3}$ 使 $B^{1+\delta}=o(s)$。

## 3. 对合数分母重复使用方程格公因子

设 $\mathsf A$ 是从清分母后的方程矩阵中选取的一组线性独立行，$R$ 为行数，$R_d\le F_d$ 为该组中分母 $d$ 的行数。令 $g$ 为其最大子式公因子。用整数解格余体积和 Minkowski 定理，与素数分母情形一样，系数高度上界为
$$
 \log L_n\le \frac{\log\sqrt{\det(\mathsf A\mathsf A^{\mathsf T})}-\log g}{M-R}+O(\log M).
$$
对分母 $d$ 的根方程，乘 $d^D\prod_{q\mid d}q^{\lfloor D/(q-1)\rfloor}$ 即整数化。其对数不超过 $D(\log B+o(\log B))$，关于 $d\le B$ 一致。因为
$\sum_{q\mid d}\log q/(q-1)=o(\log B)$ 可按固定阈值分小素数与大素数证明：小素数贡献有界，大素数 $q\ge T$ 贡献不超过 $\log B/(T-1)$。因此由 Hadamard 不等式，行格未约分的对数余体积上界为
$$
 (1+o(1))D R\log B+O((D+n)R)+O_s(R+R\log M).
$$
每个 $O_s(\cdot)$ 项仍按先 $n\to\infty$ 后 $s\to\infty$ 的顺序使用。

对 $p\mid d$，写 $e=v_p(d)$，在 $x=m/d$ 处对该清分母行作偶幂展开。由于偶 Taylor 基各多项式系数的 $p$ 进分母深度至多 $\lfloor D/(p-1)\rfloor$，这一行是
$$
 \sum_{j=0}^{D/2} p^{e(D-2j)}m^{2j}\,c_{d,p,j},\qquad c_{d,p,j}\in\mathbb Z_p^M.
$$
同组的 $c_{d,p,j}$ 与 $m$ 无关，即使这些线性方程使用合并分子亦如此。展开最大子式，取到同一 $j$ 的两行相依，故该行组提供 $p^{e R_d(R_d-1)}$。不同 $d$ 的行组不交，即使它们有相同的素因子也可对同一个子式的每一展开项分别累加。再对各素数求和，得到
$$
 \log g_{\rm den}\ge\sum_{d\in\mathcal D}R_d(R_d-1)\log d. \tag{4}
$$

对 $n<p\le Bn$ 的辅助素数，每行清分母因子是单位，偶 Taylor 基关于 $Y=x^2$ 的全部系数也 $p$-整。将行按 $Y\bmod p$ 划分；一组内第 $j$ 个 Taylor 层贡献 $p^j$，且维数至多 $r$。合并分子对应的消元坐标向量仍只有 $r$ 个分量，所以与素数分母证明一样，
$$
 v_p(g)\ge R^2/[r(p+1)]-R/2.
$$
由素数定理，这些素数提供 $(R^2/r)(\log B+o_s(1))-O(RBn)$ 的对数公因子，且与 (4) 不重叠。

若 $R\le(1-\sqrt\eta)F$，仅用 $M-R\ge\sqrt\eta F$ 即得 $\log L_n/n=O(B\log B/\sqrt\eta)$，这为 $o(s)$ 。若 $R>(1-\sqrt\eta)F$，则 $\sum_d(F_d-R_d)\le\sqrt\eta F$。在 (4) 中仅保留原分母 $b$ 的私有轨道。因这些 $b\asymp B$ 且 $\max F_b=O(nB)$，以 $F_b$ 代替 $R_b$ 只损失 $o(FnB\log B)$。由 (2) 和 Cauchy–Schwarz，
$$
 \frac{\sum_b F_b^2}{Fn}\ge \frac{A S^2}{4rZ}
 \ge\frac{A\kappa^2}{4}\frac Zr .
$$
辅助素数的公因子除以 $Fn\log B$ 给 $(A/2)Z/r+o(B)$。也用 $D/n=A Z/r+o(B)$，即可在两种情形中统一得到
$$
 \frac{\log L_n}{n}
 \le \bigl(A(1/2-\kappa^2/4)(8/5)+o(1)\bigr)\frac{B\log B}{\eta}
 =(2.07648+o(1))\frac{B\log B}{\eta}. \tag{5}
$$

## 4. 实估计与常数

取 $B=\lfloor\beta(s^2/\log s)^{1/3}\rfloor$、$\beta=7717/10000$。由 (3)，
$(D+d)/(sn)\le (A(8/5)\rho E+o(1))=702/3125+o(1)$。由 (5)，高度指数除以 $sn$ 至多为 $0.8652\beta^3+o(1)$。原实估计与整数化给出的总指数上界除以 $sn$ 因而为
$$
 1+\frac{2163}{2500}\beta^3-\left(1-\frac{702}{3125}\right)I(7/4)+o(1).
$$
用 $I(7/4)>901287/500000$ 可得严格负余量
$$
 \left(1-\frac{702}{3125}\right)\frac{901287}{500000}
 -1-\frac{2163}{2500}\left(\frac{7717}{10000}\right)^3
 =\frac{73654231481}{2500000000000000}>0.
$$
这使原构造给出的非零整数绝对值小于一，排除 $r\le\rho B$ 并得 (1)。

## 5. 剩余的对数费用

在用于高度估计的两个公因子中，辅助素数一项约抵消根方程行格对数上界的一半。即使取一个理想化、无重叠的模型，令 $K$ 个分母都同量级且每组恰有 $F/K$ 行，分母素数一项也只有约 $(F^2/K)\log B$，辅助素数一项约 $(F^2/u)\log B$。度数 $D\sim2F/u$ 时，两项与该估计的行格对数费用之间仍差 $F^2(1/u-1/K)\log B$。若 $u=K-r$，且 $r/K$ 固定为正数，这项费用保留了 $\log B$。这只是对上述估计的预算核对，不能排除真实的子式公因子还有额外整除，也不能排除改变消元条件后出现新的高度界。

配套复算使用有理数验证了分母密度、指数余量与数值常数，同时检查了重复素因子的合数根方程和辅助素数公因子。 [核验脚本](../checks/odd-zeta-count-dense-height-gcd-check.py)
