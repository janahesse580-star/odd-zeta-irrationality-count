# 增长素数下真根标量插值的平衡约分

设 $p$ 为奇素数，$T=p^k$，$\mathcal D\subseteq[2,B]$ 为一组 $p$ 单位分母。真实带符号根集为

$$
S=\{j/d:d\in\mathcal D,\ -dT\le j<dT,\ (j,d)=1\}.
$$

记 $F=\sum_{d\in\mathcal D}\varphi(d)$、$\Delta=\sum_{d\in\mathcal D}2^{\omega(d)}$，并令 $a$ 满足不同根的距离赋值均至多 $k+a$。可取 $a=\lfloor\log_p(2B^2)\rfloor$；单一分母时可将 $B^2$ 换成 $d$。特别地，若 $p^2>B$，则一般 $a\le4$，单一分母 $a\le2$。

令全局有符号次数上界为 $LT-1$，其中 $L$ 是正整数。对从整值多项式格到 $S$ 上全部根值的标量映射，其像的整饱和缺口被

$$
p^{\lceil 2a(\min(1,L/(2F))\Delta+1)\rceil}
$$

杀掉。若 $L\ge2F$，可去掉括号中的 $+1$。同样上界适用于偶多项式及每对反号根中的一个真实平方观察。对于任意单轴 $d\le B$，在 $p^2>B$ 时指数为 $O_\epsilon(B^\epsilon)$，与 $T$ 无关。若把总欧拉权重 $F=O(B)$ 的多个真根轨道一起插值，指数是 $O_\epsilon(B^{1/2+\epsilon})$。

## 真根的余数人口与选择

对任一 $p^h$ 余数类，给定分母 $d$ 的根数由 Möbius 反演得到。对每个 $e\mid d$，长度 $2dT$ 的分子区间内同时指定模 $e$ 和模 $p^h$ 的余数，计数与 $2dT/(ep^h)$ 的差绝对值至多一。若 $h\le k$ 则严格相等，因为 $e p^h$ 整除区间长度。总根数为 $N=2TF$。各 $p^h$ 类的根数在 $h\le k$ 全等于 $N/p^h$；较深各类的数对平均偏差至多 $\Delta$。不同根的约分差分子绝对值至多 $2TB^2$；单一分母上用差分子 $j-j'$，上界为 $2Td$。

取 $s=\min(L,2F)$、$t=s/(2F)$。从每个模 $T$ 的类选 $s$ 根。对更深的余数树，可确保每个结点的选择数均是原根数乘以 $t$ 后向上或向下取整。因为在任一结点，所有孩子的下取整之和不超过父结点的下取整，上取整之和不小于父结点的上取整。按需要把若干非整数孩子由下取整改为上取整即可。递归到根彼此分开的深度就得到真实根子集 $S'$。它的深层人口对平均的偏差至多 $t\Delta+1$；$t=1$ 时正好用全根集。

## 精确 Lagrange 整值指数与总长度

对 $x_i\in S'$，取 Lagrange 多项式 $C_i(x)=\prod_{j\ne i}(x-x_j)/(x_i-x_j)$。针对 $h\le k$，分母的计数为每类共同人口减一，分子在任何 $x\in\mathbb Z_p$ 处至少有同样计数。其后的每一层至多损失任两人口之差 $2(t\Delta+1)$；超过 $k+a$ 后分母已经没有碰撞。故乘上所述 $p$ 幂以后，所有 $C_i$ 都整值。若 $LT=|S'|$，在 $S'$ 上的评价是满有理秩的方阵。全节点上的评价饱和模投影至 $S'$ 注入，原像的投影是该方阵像。因此全节点的整饱和缺口嵌入其有限余商。若 $L\ge2F$，直接用全部节点和次数 $2TF-1$ 的 cardinal，即得所需全像界。对于偶部，平均 $x\mapsto-x$ 的两个解即可，因 $p$ 为奇素数，平均保持整值和次数界。

还有一个总长度界。记 $N'=sT$、$\eta=t\Delta+1$，在 $t=1$ 时取 $\eta=\Delta$。在 $S'$ 上以 $\binom{x}{j}$ 为基的标量方阵行列式等于 Vandermonde 除以 $\prod_{0\le j<N'}j!$。其赋值是各余数深度的配对碰撞数减去最均匀分布的配对数。浅层的差为零。对深层 $h$，设类数为 $q=p^h$、人口为 $m_i$、平均为 $\overline m=N'/q$。则该差至多

$$
\frac12\sum_i(m_i-\overline m)^2\le\frac12\min(q\eta^2,N'\eta).
$$

第一上界直接用 $|m_i-\overline m|\le\eta$。第二上界用 $\sum_i m_i^2\le(\overline m+\eta)N'$。超过 $k+a$ 两种分布均无碰撞。由此，饱和缺口长度至多上述有限各层之和。偶部由于是整直和因子，长度也不超过此界。最后，$2^{\omega(d)}=d^{o(1)}$ 及 $\varphi(d)=d^{1-o(1)}$，所以 $F=O(B)$ 时 $\mathcal D$ 里只有 $O_\epsilon(B^{1/2+\epsilon})$ 个不同分母，并得到开头所述尺度。

## 从标量观察到联合紧致尾部

令 $W$ 为未加消元约束的输入格，$C:W\to\mathcal E$ 为消元映射，$\mathcal E$ 取其完整像。令 $A:W\to Y$ 为紧致根观察，$M=C(\ker A)$，$L_Y=A(\ker C)$，$S_A=A(W)$。由同一个输入格得到严格序列

$$
0\longrightarrow\mathcal E/M\longrightarrow S_A^{\rm sat}/L_Y\longrightarrow S_A^{\rm sat}/S_A\longrightarrow0.
$$

首个同构把 $A(w)$ 模 $L_Y$ 映到 $C(w)$ 模 $M$。最后一项是上面逐轴标量插值的饱和缺口。若其最大指数至多 $E$，则中间项的有限 Smith 层数在深度 $j>E$ 位于 $\mathcal E/M$ 的深度 $j$ 与深度 $j-E$ 的有限层数之间。因为 $p^E(S_A^{\rm sat}/L_Y)\subseteq\mathcal E/M$，对有限挠子模应用此包含即可。整格之外的自由方向可单独按秩记录。对所有分母 $\le B$ 的单轴逐个取界，$E=O_\epsilon(B^\epsilon)$，无需随窗宽增长。饱和缺口的总长度为 $O(TB^2\log B)$，因为 $\sum_{d\le B}2^{\omega(d)}\le\sum_{d\le B}\tau(d)\le B(1+\log B)$。这将增长深度的精度偏移限制在标量插值的小阶量，剩余量是消元关系格 $M$ 的联合 Smith 尾部。

两有限挠子模之间的商嵌入 $S_A^{\rm sat}/S_A$，所以任一深度以上的层差总和都不超过该标量缺口的长度。若 $p^2>2B$，每个单轴只需计算 $q=pT$ 这一深层，用 $q\eta^2/2$ 一侧再相加，得到更小的 $O(pTB(1+\log B)^3)$。这里 $4^{\omega(d)}\le\tau_4(d)$，而数四元因子组即给 $\sum_{d\le B}\tau_4(d)\le B(1+\log B)^3$。特别地 $p\le B^{1-\epsilon}$ 时，此误差是 $o(TB^2)$。

## 单轴过渡区外的整饱和

设 $p^2>2d$，仍对整块物理截止 $LT-1$。在模 $pT$ 的任一列中，同分母的根在下一位互异。若 $L\ge p\lceil2\varphi(d)/p+2^{\omega(d)}\rceil$，取 $m=\lceil2\varphi(d)/p+2^{\omega(d)}\rceil$。在模 $p$ 下次数 $pTm-1$ 可以独立指定各 $pT$ 盘上的次数 $<m$ 的多项式，因整数值 Newton 基生成式的对角 Pascal 块是单位。每盘的根数至多 $m$ 且其下一位互异，所以普通局部插值实现全部根值。由 Nakayama，引入这个足够的较低次数后整个轴已经满射。反向地，若 $\lceil L/p\rceil\le2\varphi(d)/p-2^{\omega(d)}$，用次数 $pT\lceil L/p\rceil-1$ 的上包络，局部价值在至少 $\lceil L/p\rceil$ 个互异下一位上求值，模 $p$ 单射。全局原次数是这个自由 Newton 格的整直和子格，其求值也模 $p$ 单射，因此其像饱和。两结论均传给偶部。

故单轴标量缺口只能来自 $|L-2\varphi(d)|=O(p(2^{\omega(d)}+1))$ 的过渡区。对 $B^{1/2+\epsilon}\le p\le B^{1-\epsilon}$，此类 $d$ 均匀地只有 $o(B)$ 个。证明：用一个固定有限素数集的截断欧拉比率替换 $\varphi(d)/d$，替换误差的平均值至多 $\sum_{p\text{ 未截断}}p^{-2}$。任取 $\delta>0$，选截断使此平均小于 $\delta^2$，于是差大于 $\delta$ 的分母至多 $\delta B$ 个。其余分母按有限整除型分组，各型内的截断权是正的固定倍数乘 $d$。将目标窗宽除以该倍数，再乘对应 CRT 密度即可计数。所有密度除以其倍数的总和至多 $\mathrm e$，因为这正是有限逆欧拉积的期望。固定截断后取 $B\to\infty$，再令 $\delta\downarrow0$，即得一致的 $o(B)$。因每个轴最多有 $O(TB)$ 个 Smith 因子，这部分仅能产生 $o(TB^2)$ 个正有限指数。

对取 $D/T\ge (Z_*/\gamma-o(1))B$ 的标准截断计数构造，还有一个精确结论。每个保留分母满足 $\varphi(d)\le cB$，证书的正斜率给 $Z_*/\gamma>c$。用物理次数 $2D$ 内最大的整块截止，因而得到 $L-2\max_d\varphi(d)\gg B$。当 $B^{1/2+\epsilon}\le p\le B^{1-\epsilon}$ 时，所有单轴评价同时在上述整满射区。于是 $S_A=Y$，正合列化为 $Y/L_Y\simeq\mathcal E/M$，这个素数带上对任何深度均无需加标量精度偏移。

运行 `python -B advances/checks/odd-zeta-count-round48-balanced-cardinals.py`，可在六个单轨道与多轨道实例中核对真根选择、必要的整值指数与实际 Vandermonde 长度。
