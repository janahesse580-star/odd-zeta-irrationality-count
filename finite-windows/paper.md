# 奇数 ζ 值无理性的有限区间下界

<b>摘要</b>　设 N(A,B) 为闭区间 [A,B] 内使 ζ(j) 无理的奇整数 j 的个数。本文研究固定端点及依赖左端点的显式下界。固定跨度阶乘探针把消元问题化为带整除因子的非零整数估计。短窗的计数由平方类秩与进位估计给出，宽窗的计数用除数封闭的分母池和有限欧拉矩控制。对任意奇整数 A≥5，B≥1171(A−2) 保证至少 50 项，B≥(4049/10)(A−2) 保证至少 22 项。在固定前缀 [3,245]、[3,277]、[3,287] 分别得到 15、16、17 项。附录保留同端点下界的逐项比较。

<b>Abstract.</b> We give explicit lower bounds for the number of irrational odd zeta values in finite intervals. For every odd A≥5, B≥1171(A−2) guarantees 50 values, and 10B≥4049(A−2) guarantees 22. The proofs use shifted fixed-span factorial probes, exact valuation estimates, and explicit finite divisor pools.

## 1　定义与主要结论

任意实闭区间先取其中首尾两个不小于 3 的奇整数为 A,B。区间无这样的奇整数时，定义计数为零。在其余情形置 r=A−2、X=B/r。文中对数为自然对数。对不同奇指标 j，函数值 ζ(j) 严格递减，故按指标计数等于按互异函数值计数。

<b>定理 1（统一门槛）。</b> 对任意奇整数 5≤A≤B，若 B≥1171(A−2) 则 N(A,B)≥50，若 10B≥4049(A−2) 则 N(A,B)≥22。左端为 A=3 时，分别有 N(3,1221)≥50 和 N(3,413)≥22。

<b>定理 2（固定窗）。</b> 下表列出若干显式闭区间中的无理值个数下界。对前三行，左端从 3 移至 5 或 7 时，右端相同的下界分别扣除 1 或 2。

<table><thead><tr><th>实际奇端点</th><th>此前证书给出的下界</th><th>加强的下界</th><th>证明输入</th></tr></thead><tbody>
<tr><td>[3, 245]</td><td>14</td><td>15</td><td>平方类秩与进位尾</td></tr>
<tr><td>[3, 277]</td><td>15</td><td>16</td><td>同上</td></tr>
<tr><td>[3, 287]</td><td>16</td><td>17</td><td>同上</td></tr>
<tr><td>[3, 536001]</td><td>3680</td><td>3718</td><td>有限分母池</td></tr>
<tr><td>[3, 219781173]</td><td>198321</td><td>200005</td><td>素数对数权的尾界</td></tr>
<tr><td>[3, 760940494160000003]</td><td>369970701139</td><td>371003990800</td><td>同上</td></tr>
</tbody></table>

附录中的旧值与新值是两份证书在同一对端点给出的下界。固定计数的前缀右端、可用的充分倍率和同端点计数是三种不同数据。Davidson 给出的短窗口可作为额外的已知输入。一个窗口中至少一项无理，只有在独立证明定位到单个指标时才可写成该值的无理性。[[1]](https://arxiv.org/abs/2612.06858)

OpenAI 的 2026 年 12 月 11 日稿件宣称 π 与全部奇数 ζ 值在代数数域上代数独立。该定理蕴含所讨论区间的每个奇指标都对应无理值。本文给出此前有限区间研究积累的显式证书、整数估计及独立的证明方法。 [[4]](https://github.com/openai/math/blob/main/preprints/Algebraic-independence-of-odd-zeta-values-December-11-2026/README.md)

## 2　从消元到非零整数

### 2.1　网格、消元与整数性

固定奇端点，写 ℓ=A−3、S=B−ℓ。令 𝒟⊂{2,3,…} 为有限分母集，记 K=|𝒟|。若至多 K−u 项无理，取一个含全部无理指标的集合 I，其基数为 K−u。以下参数均满足该基数不超过区间内的奇指标数。对每个 b∈𝒟 取偶多项式 P<sub>b</sub>，逐系数施加

> ∑<sub>b∈𝒟</sub> (b<sup>i</sup>−1)P<sub>b</sub> = 0　(<i>i</i>∈<i>I</i>).

任取 |I| 个不同的分母，若相应子式为零，则存在非零线性组合 ∑<sub>i∈I</sub>c<sub>i</sub>(x<sup>i</sup>−1) 在这些分母及 x=1 处为零。实多项式仅有至多 |I|+1 个非零单项式，按笛卡儿符号法则，它至多有 |I| 个正根，故矛盾。消元核的维数为 u。把重叠相位按最简分母 d 合并后，其分子为 P<sub>d</sub><sup>♯</sup>=∑<sub>b∈𝒟, d∣b</sub>P<sub>b</sub>。若原分子组非零，则在最大的非零分母处合并分子仍非零。

在辅助整数 n 下，以 x=t+n/2 为中心。用偶二项式基展开消元核的分子，要求 P<sub>d</sub><sup>♯</sup> 在每个落入根带的相位点上有 r 重零。令 U<sub>n</sub>(t)=n!/(t)<sub>n+1</sub>，原核为 U<sub>n</sub><sup>S</sup>。在整数极点作部分分式，再取 ℓ 阶除阶乘导数。反射消去偶指标，留数和消去导数前的一阶项。对 b 的全部非整数相位求和产生 (b<sup>i</sup>−1)ζ(i)，所以所有无理项均由消元式消去。

设 d<sub>m</sub>=lcm(1,…,m)。阶乘归一化使极阶为 i 的主部系数乘 d<sub>m</sub><sup>S−i</sup> 后为整数，其中 m 是这侧极点的整数跨度。取导数引起的极阶增加与目标指数 B 一致。有理头项在某个素数处出现超出该跨度的分母时，利用合并分子的重零，把这一个极点的主部改写为别的极点主部之负和。其余极点距的素数赋值受整数跨度控制。因 A,B 在取 n→∞ 以前固定，剩余有理 ζ 值只引入一个与 n 无关的公分母 C<sub>0</sub>。乘 C<sub>0</sub>d<sub>m</sub><sup>B</sup> 后，探针值均为整数。

<b>包含整数相位的分母池。</b> 宽窗和使用完整网格的证书允许分母 1。对分母 b，改用 {1/b,…,b/b}，从 t&gt;τn 开始求和。乘法公式的权变为 b<sup>i</sup>。对任意 |I| 列的消元子式，非零线性组合最多有 |I| 个单项式，因此至多有 |I|−1 个正根，仍得秩 |I|。整数相位计入约分分母 d=1，其权 ϕ(1)=1。各侧反射探针分别作部分分式，每侧极点跨度至多 n+1。反移的异常头项不能落在同侧别的极点，因为相异极点之距的赋值至多为 v<sub>p</sub>(d<sub>n+1</sub>)。反移点在根带内，合并分子的 r 重零给出同侧主部替换。故整数相位也满足整数化与外部尾的非零性论证。该版本详见 <code>finite-slide-integer-pools-proof.md</code>。

### 2.2　固定跨度探针的非零性

令合并后的左右外部相位矩定义带导数的 Cauchy 变换 F(z)，右、左相位分别带符号 +1,−1。沿同一相位轨道，F/U<sub>n</sub><sup>S</sup> 在远端的最高极部系数是 ±P<sub>d</sub><sup>♯</sup>(x)。选择张成各分子的基 S<sub>1</sub>,…,S<sub>k</sub>。移位矩阵的相邻 k×k 子式非零，因为换成次数各异的基后，首项由次数的 Vandermonde 行列式给出。

阶乘核的商 U<sub>n</sub>(t+1)/U<sub>n</sub>(t) 为一次多项式之比。将每一相位求和移位后，两侧无限尾分别消去，只剩有限个边界主部。由移位矩阵的余子式消去同一轨道的无限尾，得到

> ∑<sub>j=0</sub><sup>k</sup>C<sub>j</sub>(z)F(z+j)=C(z),　 deg C<sub>j</sub>≤d.

若右端恒为零，把归一化的 F 用前 k 次移位反解为 ∑<sub>i</sub>h<sub>i</sub>(z)S<sub>i</sub>(z)。齐次式与末端子式的非零性将该表示延至下一次移位，故各 h<sub>i</sub> 具有周期 1。在一条合并分子非零的相位轨道上，绕过移位子式的有限个零点后，最高极部的系数沿整条轨道是同一个多项式函数。其在无限多的右端点等于 P<sub>d</sub><sup>♯</sup>(x)，在无限多的左端点等于 −P<sub>d</sub><sup>♯</sup>(x)。两组多项式恒等式迫使该分子为零，矛盾。因此 C≢0。

固定跨度的探针按最新极点及其极阶三角排列。若 H=⌊ξn⌋ 个位置的全部探针为零，则 F 在正负位置各有 S 重零。上面的差分式使 C 至少有 2S(H−k) 个计重零点。另一方面 F 沿虚轴无穷远为 O(1/|z|)，所以上式给出 deg C≤d。只要归一化后的检验满足 2(X−1)ξ&gt;d<sub>0</sub> 且 limsup d/(rn)≤d<sub>0</sub>，当 n 充分大时至少有一个探针非零。

### 2.3　根方程整除与实侧余量

从根方程选取最大独立行集。Bombieri–Vaaler 的整数核向量界由行高与最大子式的共同除数之比控制。分母素数给出阶乘列整除，其他素数按照平方剩余类及 Hasse 导数阶次分层。对某一层，若选取的行数超过该层的独立方向容量，则超出的行必须提取素数因子。各阶的超额正部可累加。若在按相位积分以后，第 j 层的归一化容量为 A<sub>j</sub>，可用

> F(ρ) = ∑<sub>j≥1</sub>(ρ−A<sub>j</sub>)<sub>+</sub>

下估归一化赋值。该函数对秩 ρ 凸，因而任一已核对的下切线对所有可能的秩有效。采用实际平方类容量时，满容量处的函数值和左斜率可以交换层与相位的有限求和精确获得。中素数的进位改进和大素数的容量改进应用于不相交的素数范围。

一个基础的实侧判据使用 I(t)=(1+t)log(1+t)−t log t。若 D/(rn)→D<sub>0</sub> 为分子次数尺度，L<sub>n</sub> 为整数系数上界，τ−ξ≥1 且 D<sub>0</sub>+2&lt;X，则把根带外的阶乘乘积在 t=τn 处上估，得到充分条件

> limsup log(L<sub>n</sub>)/(rn) &lt; (X−1)I(τ−ξ)−X−(D<sub>0</sub>+1)I(τ).

经过清分母的所有探针绝对值趋于零，与非零整数探针矛盾。改进的短窗采用固定轮廓及端点修正，宽窗采用针对分母池的有向实侧估计。数值部分分别检查跨度、全秩区间的整除与高度估计、实侧正余量。余量以有理上下界计算。完成这三项检验才由上述反证得到 N(A,B)≥K−u+1。

## 3　统一门槛及固定窗的有限桥

对 A≥5，令 r=A−2。给定倍率 x，取 B<sub>0</sub>(r)=2⌈(xr−1)/2⌉+1。这是满足 B≥xr 的最小奇数。对 r≥20001，分别取根池参数 (K,u)=(79,30) 和 (36,15)。两条有向证书在首个奇尺度给出的余量下界为 283369/100000 和 4819/5000。后续奇尺度用同一上下界的参数单调性覆盖。证书所用的头部容量、分带与参数由附录中的算术文件指定。

对 r&lt;20001，使用不长于 B<sub>0</sub>(r) 的前缀 [3,b<sub>*</sub>]。若该前缀至少有 M 项，删去从 3 到 A−2 的奇指标，至多丢失 (r−1)/2 项。逐行在最小的 r 核对 b<sub>*</sub>≤B<sub>0</sub>(r)，在最大的 r 核对 M−(r−1)/2。

<table><thead><tr><th>目标</th><th>奇 r 的范围</th><th>b<sub>*</sub></th><th>M</th><th>最小保留量</th></tr></thead><tbody>
<tr><td>50</td><td>3 至 43</td><td>2221</td><td>71</td><td>50</td></tr>
<tr><td>50</td><td>45 至 601</td><td>20001</td><td>350</td><td>50</td></tr>
<tr><td>50</td><td>603 至 7641</td><td>589437</td><td>3870</td><td>50</td></tr>
<tr><td>50</td><td>7643 至 19999</td><td>3110397</td><td>11855</td><td>1856</td></tr>
<tr><td>22</td><td>3 至 57</td><td>1201</td><td>50</td><td>22</td></tr>
<tr><td>22</td><td>59 至 657</td><td>20001</td><td>350</td><td>22</td></tr>
<tr><td>22</td><td>659 至 1457</td><td>55501</td><td>750</td><td>22</td></tr>
<tr><td>22</td><td>1459 至 7697</td><td>589437</td><td>3870</td><td>22</td></tr>
<tr><td>22</td><td>7699 至 19999</td><td>3110397</td><td>11855</td><td>1856</td></tr>
</tbody></table>

固定短窗的中素数尾取 n/p=K+s+mD，其中 0&lt;s&lt;1、D 为进位周期。若 f 为完整根格容量，则锚带容量 c<sub>K</sub>(s) 与 fs 的加权平均给出第 m 个周期的真实容量。它因此不小于两者的较小值。坐标 1/(K+s) 变换至第 m 带的雅可比不小于 K²/(K+mD)²。对首 24 带直接计算，之后对这个凸递减函数作梯形估计，得到尾和下界

> K²/[D(K+24D)] + K²/[2(K+24D)²].

固定候选的层正部对容量单调，故该下界可统一用于每一秩层。对右端 245、277、287 的偶清分母阶分别为 246、278、288，对应有向余量至少为 9.45823、32.60091、5.87963。平移左端的结论由容量扣减得到。

## 4　分母池的宽窗估计

对 P<sub>0</sub>={2,3,5,7,11} 定义 ψ(d)=d∏<sub>p∣d, p∈P<sub>0</sub></sub>(1−1/p)，取 𝒟<sub>γ</sub>(T)={d≤T : ψ(d)≤γT}。该池对取因子封闭。按除数的 P<sub>0</sub> 光滑部分与互素部分分组，能在完整组中用有理行空间判定合并分子何时可能失活。分组之间无公共列，按同一价格计算的独立节省可以相加。较小尺度另用有限层池 ⋃<sub>i</sub>{d≤ρ<sub>i</sub>T, ϕ(d)≤γ<sub>i</sub>T}，直接计算欧拉权及入池的整数断点。

设 Z<sub>j</sub>(T)=∑<sub>d∈𝒟<sub>γ</sub>(T)</sub>ϕ(d)<sup>j</sup>，M<sub>j,p</sub>(T) 为同一和中只取 p∣d 的部分。对 p∉P<sub>0</sub>，令 a=(p−1)<sup>j</sup>、b=p<sup>j</sup>−(p−1)<sup>j</sup>。以 d=pm 换元，并按 p∣m 分类，得

> M<sub>j,p</sub>(T)=a Z<sub>j</sub>(T/p)+b M<sub>j,p</sub>(T/p).

递推 k 次后，余项介于 0 与 b<sup>k</sup>(T/p<sup>k</sup>)<sup>j+1</sup>。这给出可核对的素数条件矩。对于第一矩，把池按模 2310 的整除型分开，域内以 ϕ(d)≤ψ(d) 代替欧拉权。对有密度 ρ、计数误差振幅 ω、截断长度 βS 的整除型，分部求和给出 ∑d≤ρβ²S²/2+ωβS。将各型按其线性代理权相加可得 Z<sub>1</sub>(S)≤P<sub>γ</sub>S²+E<sub>γ</sub>S。代入上式的 j=1 递推，得到

> M<sub>1,p</sub>(T)/T² ≤ P<sub>γ</sub>/(p+1)+E<sub>γ</sub>/T.

因此超出截点 H 的素数对数费用的首项可用 P<sub>γ</sub>∑<sub>p&gt;H</sub>log(p)/(p²−1)，另加显式有限尺度误差。该素数尾用 −ζ′(2)/ζ(2) 的正级数有理包围，再减去截点前的下界。分子在 N=1024 截断后以中点凸性估积分上界，分母余项至少为 1/(N+1)。全程的方向分别是对费用向上、对储备向下。

固定池、参数及适用尺度后，令 q<sub>T</sub>=⌈√(Tℓ<sub>up</sub>(T))⌉，其中 ℓ<sub>up</sub> 是证书的显式对数上界。整除、失活秩与实侧检验共同给出

> B≥(A−2)(cTq<sub>T</sub>+2)　⇒　N(A,B)≥|𝒟<sub>γ</sub>(T)|−⌊αT⌋+1.

阶梯分母池有同形结论。宽窗见证的 |𝒟<sub>γ</sub>(T)| 可逐模 2310 余类精确计数。非前缀的一个例子取 A=10<sup>40</sup>+1、B=863969187760000002(A−2)+1，以下界从 403227368830 增至 403752886000。两个值用同一实际闭区间计算。

## 5　区间证书的闭包

<b>命题 3（容量闭包的最优性）。</b> 给定有限条 N(a,b)≥m 的证书。在含端点与所需相邻点的有向图中加入 a−2→b、权 m 的边，相邻奇点正向权为 0、反向权为 −1。从 A−2 到 B 的最大路径权重，恰是这些证书和奇指标容量所蕴含的最强下界。

<b>证明。</b> 设 P(t)=N(3,t)，约定 P(1)=0。每条边 v→w 对应 P(w)−P(v)≥weight(v,w)。沿路径求和得下界。因真实前缀计数满足不等式，任何有向圈的权重均非正，最长路权重有限。令 D(v) 为源点 A−2 到 v 的最长路权重。对每条边，D(w)≥D(v)+weight(v,w)。故 D(t)−D(1) 的相邻增量为 0 或 1，且满足全部证书。把各增量解释为假想奇指标上无理值的指示量，得到在目标区间中恰达到该下界的可行分配。若图略去中间奇点，反向边的绝对权等于略去区段的容量，以相应数目的 1 补齐即可。□

统一倍率也可将互不相交的子区间依次拼接。给定每个保证 j 项的单调终点函数 f<sub>j</sub>，从左界 r 出发保证至少 k 项的最早拼接终点满足 E<sub>r</sub>(0)=r 及 E<sub>r</sub>(k)=min<sub>j</sub> f<sub>j</sub>(E<sub>r</sub>((k−j)<sub>+</sub>))。由最后一块分拆得到下界，再选取达到最小值的最后一块得到等号。它与容量闭包共同用于同端点对照。

## 6　证明文件与文献

固定跨度的基础证明见 <code>finite-github-fixed-span-proof.md</code>。统一、固定、分母池及宽窗四类主要证书分别使用 <code>finite-round40-uniform-proof.md</code>、<code>finite-round40-fixed-proof.md</code>、<code>finite-round40-pool-proof.md</code>、<code>finite-round40-wide-proof.md</code>。含参数及重算入口的累计证书包为 <code>finite-zeta-window-round40-certificates.zip</code>。复算时应启用 Python 断言。附录中较早数据保留各自的证书标识。比较基准使用历史冻结版，同端点提升是相对于该指定基准的提升。

1. Morley Davidson, <i>The irrationality of ζ(5) and finite windows of odd zeta values</i>, arXiv:2612.06858, 2026. [预印本](https://arxiv.org/abs/2612.06858)

1. Stéphane Fischler, Li Lai, Johannes Sprang, Wadim Zudilin, <i>Many more odd zeta values are irrational</i>, arXiv:2611.16156, 2026. [预印本](https://arxiv.org/abs/2611.16156)

1. <i>Full-grid bounds for irrational odd zeta values</i>, version 2.1, 2026. [Zenodo 收录](https://doi.org/10.5281/zenodo.24908067)

1. OpenAI, <i>Algebraic independence of odd zeta values</i>, December 11, 2026 edition. [预印本](https://github.com/openai/math/blob/main/preprints/Algebraic-independence-of-odd-zeta-values-December-11-2026/README.md)

## 附录 A　起始计数、统一门槛与固定窗口

前缀表使用左端 3。移动区间的倍率为 X=B/(A−2)，同一目标出现两种端点条件时，满足任一已证条件即可。表中的编号用于定位对应证书版本。
<table><thead><tr><th>前缀右端 B</th><th>首稿（Lean）</th><th>子式整除</th><th>32 层行高</th><th>连续分母</th><th>原判据最大值</th><th>后续有限证书</th></tr></thead><tbody><tr><td>1001</td><td>4</td><td>4</td><td>5</td><td>—</td><td>—</td><td>15</td></tr>
<tr><td>10001</td><td>12</td><td>14</td><td>16</td><td>18</td><td>18</td><td>90</td></tr>
<tr><td>100001</td><td>43</td><td>55</td><td>61</td><td>88</td><td>88</td><td>480</td></tr>
<tr><td>1000001</td><td>166</td><td>219</td><td>241</td><td>418</td><td>419</td><td>2050</td></tr>
<tr><td>10000001</td><td>654</td><td>—</td><td>—</td><td>1920</td><td>1926</td><td>9600</td></tr></tbody></table>
原判据最大值一列是对当时那一套不等式的优化值。不同列证明的都是无理值个数下界。初期同一判据另给出从 99 起 13 项的证书右端 57525，以及从 401 起 42 项的证书右端 437455。移动区间的全分格方法继而证明，对于每个 ε&gt;0，存在仅依赖于 ε 的 X<sub>0</sub>，使得 X≥X<sub>0</sub> 时，N(A,B)≥(0.2465−ε)X<sup>2/3</sup>/(log X)<sup>1/3</sup>。早期稠密合数池给出的同阶系数为 0.03964143。

### E01　odd zeta interval research

首轮的固定窗还给出 N(4501,1000001)≥5。相位数为 Σ<sub>d=2</sub><sup>K+1</sup>ϕ(d)=(3/π²)K²+O(K log K)，故消元路线可由全分格获得比稠密合数池更强的统一系数。
<table><thead><tr><th>保证无理值至少</th><th>1</th><th>2</th><th>3</th><th>4</th><th>5</th></tr></thead><tbody><tr><td>X=B/(A-2) 至少</td><td>10</td><td>27</td><td>63</td><td>104</td><td>156</td></tr></tbody></table><table><thead><tr><th>保证无理值至少</th><th>6</th><th>9</th><th>13</th><th>18</th><th>20</th></tr></thead><tbody><tr><td>X=B/(A-2) 至少</td><td>237</td><td>566</td><td>1209</td><td>2488</td><td>3038</td></tr></tbody></table><table><thead><tr><th>上端点 B</th><th>1,001</th><th>10,001</th><th>100,001</th><th>1,000,001</th><th>10,000,001</th></tr></thead><tbody><tr><td>附件各判据给出的最高表列下界</td><td>5</td><td>18</td><td>88</td><td>419</td><td>1,926</td></tr>
<tr><td>本轮有理证书下界</td><td>6</td><td>32</td><td>158</td><td>736</td><td>3,327</td></tr></tbody></table><table><thead><tr><th>固定目标</th><th>附件右端点</th><th>本轮验证的更短区间</th><th>沿用旧右端点的本轮下界</th></tr></thead><tbody><tr><td>从 99 起至少 13 个</td><td>57,525</td><td>[99, 24,271]</td><td>62</td></tr>
<tr><td>从 401 起至少 42 个</td><td>437,451 至 437,455，已验证最后一个</td><td>[401, 183,993]</td><td>[401, 437,455] 内至少 227</td></tr></tbody></table>
### E02　interval update

另有 N(11,199)≥2、N(99,57525)≥208、N(401,437455)≥871。对任意端点令 t=bitlength(B)−bitlength(r)+1，显式保底是 ⌊√(15B/[r(195+7t)])⌋。
<table><thead><tr><th>X 至少</th><th>22</th><th>53</th><th>91</th><th>135</th><th>505</th></tr></thead><tbody><tr><td>N(A,B) 至少</td><td>2</td><td>3</td><td>4</td><td>5</td><td>9</td></tr></tbody></table><table><thead><tr><th>X 至少</th><th>750</th><th>1,000</th><th>10,000</th><th>100,000</th><th>1,000,000</th></tr></thead><tbody><tr><td>N(A,B) 至少</td><td>13</td><td>15</td><td>90</td><td>480</td><td>2,050</td></tr></tbody></table><table><thead><tr><th>X 至少</th><th>10,000,000</th></tr></thead><tbody><tr><td>N(A,B) 至少</td><td>9,600</td></tr></tbody></table><table><thead><tr><th>区间目标</th><th>上一轮证书右端点</th><th>本轮证书右端点</th></tr></thead><tbody><tr><td>从 11 起至少 5 项</td><td>1,405</td><td>505</td></tr>
<tr><td>从 99 起至少 13 项</td><td>24,271</td><td>6,001</td></tr>
<tr><td>从 401 起至少 42 项</td><td>183,993</td><td>39,001</td></tr></tbody></table><table><thead><tr><th>从 3 起计数的右端点</th><th>1,001</th><th>10,001</th><th>100,001</th><th>1,000,001</th><th>10,000,001</th></tr></thead><tbody><tr><td>附件表列下界</td><td>5</td><td>18</td><td>88</td><td>419</td><td>1,926</td></tr>
<tr><td>上一轮下界</td><td>6</td><td>32</td><td>158</td><td>736</td><td>3,327</td></tr>
<tr><td>本轮下界</td><td>15</td><td>90</td><td>480</td><td>2,050</td><td>9,600</td></tr></tbody></table>
### E03　next

对任意正奇 j，区间 [9j+2,33j−2]、[29j+2,103j−2]、[41j+2,153j−2] 各至少一项。按最小合格奇倍数相接可得 N(29031,366369)≥2。对 K≥250，令 t=bitlength(K)、q=⌈√(7Kt/10)⌉。条件 10B≥r(75Kq+294Kt+2200K+8050q+50) 给出 K−⌊K/10⌋+1 项。这一公式在 [10³⁰+1,10⁴²+1] 给出 9113564 项，在 [3,10²⁴+1] 给出 718089530717334 项。
<table><thead><tr><th>比值 X 至少为</th><th>16</th><th>36</th><th>65</th><th>110</th><th>450</th><th>500</th><th>600</th><th>650</th><th>700</th></tr></thead><tbody><tr><td>保证 N(A,B) 至少为</td><td>2</td><td>3</td><td>4</td><td>5</td><td>9</td><td>10</td><td>11</td><td>12</td><td>13</td></tr></tbody></table><table><thead><tr><th>比值 X 至少为</th><th>800</th><th>1000</th><th>2000</th><th>5000</th><th>10000</th><th>100000</th></tr></thead><tbody><tr><td>保证 N(A,B) 至少为</td><td>14</td><td>17</td><td>27</td><td>57</td><td>95</td><td>500</td></tr></tbody></table><table><thead><tr><th>X 至少为</th><th>10^8</th><th>10^9</th><th>10^10</th></tr></thead><tbody><tr><td>上式直接给出的项数</td><td>20,639</td><td>97,396</td><td>448,035</td></tr></tbody></table><table><thead><tr><th>有限窗口</th><th>下界</th><th>证书</th></tr></thead><tbody><tr><td>[11,29]</td><td>1</td><td>Pearson 算术和轮廓，间隙至少 5.114</td></tr>
<tr><td>[15,45]</td><td>1</td><td>Pearson 算术和轮廓，间隙至少 15.674</td></tr>
<tr><td>[19,59]</td><td>1</td><td>Pearson 算术和轮廓，间隙至少 15.272</td></tr>
<tr><td>[31,101]</td><td>1</td><td>Pearson 算术和轮廓，间隙至少 26.119</td></tr>
<tr><td>[11,101]</td><td>2</td><td>前两个互不相交的窗口</td></tr>
<tr><td>[43,151]</td><td>1</td><td>41j+2 端点族的 j=1</td></tr>
<tr><td>[11,451]</td><td>5</td><td>直接门槛与已证前缀</td></tr>
<tr><td>[11,501]</td><td>6</td><td>直接门槛与已证前缀</td></tr>
<tr><td>[99,5451]</td><td>13</td><td>前缀至少 61 项，扣除左侧最多 48 项</td></tr>
<tr><td>[401,35501]</td><td>42</td><td>前缀至少 241 项，扣除左侧最多 199 项</td></tr></tbody></table>
### E04　advances

[11,27]、[29,91] 各至少一项，合得 N(11,91)≥2。[23,75] 至少一项，和 [7,21] 配合给出 N(7,75)≥2。另有 N(7,71)≥3、N(11,161)≥3、N(11,225)≥4。对正奇 j，N(9j+2,31j−2)≥1。
<table><thead><tr><th>至少有几项</th><th>上一份证书的统一 X 门槛</th><th>本次统一 X 门槛</th></tr></thead><tbody><tr><td>2</td><td>16</td><td>11</td></tr>
<tr><td>3</td><td>36</td><td>26</td></tr>
<tr><td>4</td><td>65</td><td>45</td></tr>
<tr><td>5</td><td>110</td><td>70</td></tr>
<tr><td>6</td><td>208</td><td>105</td></tr>
<tr><td>7</td><td>296</td><td>160</td></tr>
<tr><td>8</td><td>397</td><td>225</td></tr>
<tr><td>9</td><td>505</td><td>310</td></tr>
<tr><td>10</td><td>500</td><td>400</td></tr>
<tr><td>11</td><td>600</td><td>485</td></tr>
<tr><td>12</td><td>650</td><td>575</td></tr></tbody></table><table><thead><tr><th>X 至少为</th><th>旧保证</th><th>新保证</th><th>有理证明间隙下界</th></tr></thead><tbody><tr><td>10^4</td><td>95</td><td>115</td><td>379.35022</td></tr>
<tr><td>10^5</td><td>500</td><td>570</td><td>3070.19860</td></tr>
<tr><td>10^6</td><td>2050</td><td>2575</td><td>4603.39550</td></tr>
<tr><td>10^7</td><td>9600</td><td>11000</td><td>130070.92090</td></tr>
<tr><td>10^8</td><td>20639</td><td>42500</td><td>4158671.50381</td></tr>
<tr><td>10^9</td><td>97396</td><td>160000</td><td>大于 64000000</td></tr></tbody></table>
### E05　slit

X≥855 保证 15 项，X≥1500、2600、5000 分别保证 28、40、70 项。对整数 K≥10⁶，令 q<sub>K</sub>=⌈√((7/10)K·bitlength(K))⌉。若 5B≥r(4Kq<sub>K</sub>+10K+10)，则 N≥K−⌊9K/50⌋+1。[10³⁰+1,10⁴²+1] 的闭式下界提高到 36171153。
<table><thead><tr><th>至少有几项</th><th>上次统一 X 门槛</th><th>本次门槛</th></tr></thead><tbody><tr><td>2</td><td>11</td><td>10</td></tr>
<tr><td>3</td><td>26</td><td>24</td></tr>
<tr><td>13</td><td>700</td><td>636</td></tr>
<tr><td>14</td><td>800</td><td>740</td></tr></tbody></table><table><thead><tr><th>X 至少为</th><th>上次下界</th><th>本次下界</th><th>有向余量下界</th></tr></thead><tbody><tr><td>10^8</td><td>42,500</td><td>90,000</td><td>25,340,696.59867</td></tr>
<tr><td>10^9</td><td>160,000</td><td>410,000</td><td>42,796,455.38996</td></tr>
<tr><td>10^10</td><td>448,035</td><td>1,850,000</td><td>239,328,912.77931</td></tr></tbody></table>
### E06　paired

下表的整数条件使用 q<sub>K</sub>=⌈√((7/10)K·bitlength(K))⌉，结论为 N≥K−⌊3K/10⌋+1。[10³⁰+1,10⁴²+1] 可取 K=62007351，得到 43405147 项。
<table><thead><tr><th>适用范围</th><th>充分条件</th></tr></thead><tbody><tr><td>K\ge10^4</td><td>5B≥(A-2)(3Kq_K+10K+10)</td></tr>
<tr><td>K\ge10^6</td><td>25B≥(A-2)(12Kq_K+50K+50)</td></tr></tbody></table><table><thead><tr><th>最小比值 X</th><th>上一版下界</th><th>本版统一下界</th></tr></thead><tbody><tr><td>160</td><td>7</td><td>8</td></tr>
<tr><td>225</td><td>8</td><td>11</td></tr>
<tr><td>310</td><td>9</td><td>15</td></tr>
<tr><td>500</td><td>11</td><td>20</td></tr>
<tr><td>750</td><td>14</td><td>28</td></tr>
<tr><td>1,000</td><td>17</td><td>35</td></tr>
<tr><td>1,500</td><td>28</td><td>48</td></tr>
<tr><td>2,000</td><td>28</td><td>60</td></tr>
<tr><td>5,000</td><td>70</td><td>130</td></tr>
<tr><td>10,000</td><td>115</td><td>205</td></tr>
<tr><td>20,000</td><td>115</td><td>300</td></tr>
<tr><td>30,000</td><td>115</td><td>400</td></tr>
<tr><td>50,000</td><td>131</td><td>600</td></tr>
<tr><td>10^5</td><td>570</td><td>900</td></tr>
<tr><td>10^6</td><td>2,575</td><td>4,500</td></tr>
<tr><td>2\cdot10^6</td><td>2,575</td><td>7,240</td></tr>
<tr><td>5\cdot10^6</td><td>2,576</td><td>13,070</td></tr>
<tr><td>10^7</td><td>11,000</td><td>22,000</td></tr>
<tr><td>2\cdot10^7</td><td>11,000</td><td>32,304</td></tr>
<tr><td>5\cdot10^7</td><td>12,960</td><td>58,355</td></tr>
<tr><td>10^8</td><td>90,000</td><td>100,000</td></tr>
<tr><td>5\cdot10^8</td><td>90,001</td><td>261,312</td></tr>
<tr><td>10^9</td><td>410,000</td><td>455,000</td></tr>
<tr><td>10^10</td><td>1,850,000</td><td>2,129,214</td></tr>
<tr><td>10^11</td><td>8,003,124</td><td>9,603,039</td></tr>
<tr><td>10^12</td><td>36,171,153</td><td>43,405,147</td></tr></tbody></table>
### E08　spectral tail

N(29,87)≥1，与 [11,27] 合得 N(11,87)≥2。对正奇 j，N(27j+2,91j−2)≥1。于是 B≥(91/27)r+180 保证一项。
<table><thead><tr><th>X 至少为</th><th>上一版下界</th><th>本版下界</th></tr></thead><tbody><tr><td>42</td><td>3</td><td>4</td></tr>
<tr><td>65</td><td>4</td><td>5</td></tr>
<tr><td>99</td><td>5</td><td>6</td></tr>
<tr><td>500</td><td>20</td><td>23</td></tr>
<tr><td>750</td><td>28</td><td>31</td></tr>
<tr><td>1,000</td><td>35</td><td>40</td></tr>
<tr><td>1,500</td><td>48</td><td>54</td></tr>
<tr><td>2,000</td><td>60</td><td>65</td></tr>
<tr><td>3,000</td><td>60</td><td>92</td></tr>
<tr><td>5,000</td><td>130</td><td>135</td></tr>
<tr><td>10,000</td><td>205</td><td>225</td></tr>
<tr><td>20,000</td><td>300</td><td>340</td></tr>
<tr><td>30,000</td><td>400</td><td>445</td></tr>
<tr><td>50,000</td><td>600</td><td>650</td></tr>
<tr><td>100,000</td><td>900</td><td>1,000</td></tr></tbody></table>
### E09　green density

10B≥39r 保证一项。[39,135] 和 [103,395] 补齐短端点。对正奇 j，[27j+2,89j−2] 及 [11j+2,37j−2] 各至少一项，充分条件分别为 27B≥89r+4574 和 11B≥37r+718。连续分母表的门槛 B≥r(λKq<sub>K</sub>+2K+2) 给出 K−⌊3K/10⌋+1 项。
<table><thead><tr><th>X 至少为</th><th>上一版下界</th><th>本版下界</th></tr></thead><tbody><tr><td>97</td><td>5</td><td>6</td></tr>
<tr><td>137</td><td>6</td><td>7</td></tr>
<tr><td>160</td><td>8</td><td>9</td></tr>
<tr><td>220</td><td>8</td><td>12</td></tr>
<tr><td>750</td><td>31</td><td>32</td></tr>
<tr><td>1,000</td><td>40</td><td>41</td></tr>
<tr><td>1,500</td><td>54</td><td>55</td></tr>
<tr><td>2,000</td><td>65</td><td>68</td></tr>
<tr><td>3,000</td><td>92</td><td>95</td></tr>
<tr><td>10,000</td><td>225</td><td>231</td></tr>
<tr><td>50,000</td><td>650</td><td>685</td></tr>
<tr><td>100,000</td><td>1,000</td><td>1,100</td></tr>
<tr><td>250,000</td><td>1,000</td><td>1,873</td></tr>
<tr><td>500,000</td><td>1,001</td><td>3,033</td></tr>
<tr><td>750,000</td><td>1,001</td><td>3,980</td></tr>
<tr><td>1,000,000</td><td>4,500</td><td>4,827</td></tr>
<tr><td>1,500,000</td><td>4,500</td><td>6,175</td></tr></tbody></table><table><thead><tr><th>K 的取值</th><th>λ</th></tr></thead><tbody><tr><td>512–1,023</td><td>.73</td></tr>
<tr><td>1,024–2,047</td><td>.66</td></tr>
<tr><td>2,048–4,095</td><td>.61</td></tr>
<tr><td>4,096–9,999</td><td>.57</td></tr></tbody></table><table><thead><tr><th>X 至少为</th><th>奇左端点 A 至少为</th></tr></thead><tbody><tr><td>7/2</td><td>435</td></tr>
<tr><td>17/5</td><td>1,493</td></tr>
<tr><td>10/3</td><td>4,515</td></tr></tbody></table>
### E10　local charts

N(9,63)≥2，N(11,81)≥2，N(13,97)≥2。另有 N(29,85)≥1，可与 [11,27] 合得 N(11,85)≥2。
<table><thead><tr><th>要保证的无理值个数</th><th>上一版充分条件</th><th>本版充分条件</th></tr></thead><tbody><tr><td>1</td><td>X\ge39/10</td><td>5B\ge18r</td></tr>
<tr><td>2</td><td>X\ge10</td><td>6B\ge53r</td></tr>
<tr><td>3</td><td>X\ge24</td><td>2B\ge43r</td></tr>
<tr><td>4</td><td>X\ge42</td><td>B\ge39r</td></tr>
<tr><td>5</td><td>X\ge65</td><td>B\ge60r</td></tr>
<tr><td>6</td><td>X\ge97</td><td>B\ge90r</td></tr>
<tr><td>7</td><td>X\ge137</td><td>B\ge130r</td></tr>
<tr><td>12</td><td>X\ge220</td><td>B\ge207r</td></tr></tbody></table>
### E11　short thresholds

N(7,17)≥1，N(23,73)≥1，N(11,77)≥2。统一小窗分别用奇 r≥31、11、5 的有向证书及有限短端点接续。
<table><thead><tr><th>保证的无理奇 ζ 值个数</th><th>上一版的 X 门槛</th><th>这次的显式条件</th></tr></thead><tbody><tr><td>1</td><td>18/5</td><td>20B\ge69r</td></tr>
<tr><td>2</td><td>53/6</td><td>5B\ge43r</td></tr>
<tr><td>3</td><td>43/2</td><td>B\ge21r</td></tr></tbody></table><table><thead><tr><th>X 至少为</th><th>上一版在此比值的下界</th><th>这次的下界</th></tr></thead><tbody><tr><td>131</td><td>7</td><td>8</td></tr>
<tr><td>149</td><td>7</td><td>9</td></tr>
<tr><td>171</td><td>9</td><td>10</td></tr></tbody></table>
### E12　priced tail

表列固定窗口各至少有两个无理奇 ζ 值。有限桥的 B<sub>min</sub> 列是相应 r 段可采用的最低合格奇右端。
<table><thead><tr><th>保证的无理奇 ζ 值个数</th><th>上一版 X 充分下界</th><th>新的充分条件</th></tr></thead><tbody><tr><td>2</td><td>43/5</td><td>10B\ge83r</td></tr>
<tr><td>3</td><td>21</td><td>4B\ge79r</td></tr>
<tr><td>5</td><td>60</td><td>2B\ge117r</td></tr>
<tr><td>11</td><td>尚未在 X=181 保证</td><td>B\ge181r</td></tr>
<tr><td>12</td><td>207</td><td>B\ge200r</td></tr></tbody></table><table><thead><tr><th>r</th><th>B_\min</th><th>两项所用的已有或固定证书</th></tr></thead><tbody><tr><td>1</td><td>9</td><td>\zeta(3) 与 \zeta(5)</td></tr>
<tr><td>3</td><td>25</td><td>\zeta(5) 与 [7,21]</td></tr>
<tr><td>5</td><td>43</td><td>N(3,39)\ge4，扣除位置 3、5</td></tr>
<tr><td>7</td><td>59</td><td>N(3,59)\ge5，扣除位置 3、5、7</td></tr>
<tr><td>9</td><td>75</td><td>[11,75] 至少两项</td></tr>
<tr><td>11</td><td>93</td><td>[13,91] 至少两项</td></tr>
<tr><td>13</td><td>109</td><td>[15,107] 至少两项</td></tr>
<tr><td>15</td><td>125</td><td>[17,125] 至少两项</td></tr></tbody></table><table><thead><tr><th>固定窗</th><th>精确余量至少为</th></tr></thead><tbody><tr><td>[11,75]</td><td>0.02435</td></tr>
<tr><td>[13,91]</td><td>0.03350</td></tr>
<tr><td>[15,107]</td><td>0.00401</td></tr>
<tr><td>[17,125]</td><td>0.02248</td></tr>
<tr><td>[21,157]</td><td>0.00828</td></tr>
<tr><td>[27,207]</td><td>0.01050</td></tr></tbody></table>
### E13　correlated endpoints

5B≥41r 保证两项。[11,73]、[23,173]、[29,223] 及 [17,123]、[25,189]、[27,205]、[31,239]、[33,255]、[35,271]、[37,287]、[39,305] 各至少两项。
<table><thead><tr><th>保证的无理值个数</th><th>上一版 X 门槛</th><th>新门槛</th></tr></thead><tbody><tr><td>2</td><td>83/10</td><td>41/5</td></tr>
<tr><td>3</td><td>79/4</td><td>19</td></tr>
<tr><td>4</td><td>39</td><td>34</td></tr>
<tr><td>5</td><td>117/2</td><td>52</td></tr>
<tr><td>6</td><td>90</td><td>78</td></tr>
<tr><td>7</td><td>130</td><td>111</td></tr>
<tr><td>8</td><td>131</td><td>126</td></tr>
<tr><td>9</td><td>149</td><td>143</td></tr>
<tr><td>10</td><td>171</td><td>168</td></tr>
<tr><td>11</td><td>181</td><td>178</td></tr>
<tr><td>12</td><td>200</td><td>197</td></tr></tbody></table>
### E14　energy

20B≥163r 保证两项。N(7,33)≥2、N(3,75)≥6、N(3,107)≥7，[13,89] 至少两项。
<table><thead><tr><th>N(A,B) 的下界</th><th>先前的充分条件 X≥</th><th>新的充分条件 X≥</th></tr></thead><tbody><tr><td>2</td><td>41/5</td><td>163/20</td></tr>
<tr><td>4</td><td>34</td><td>65/2</td></tr>
<tr><td>5</td><td>52</td><td>99/2</td></tr>
<tr><td>6</td><td>78</td><td>75</td></tr>
<tr><td>7</td><td>111</td><td>107</td></tr>
<tr><td>8</td><td>126</td><td>125</td></tr>
<tr><td>10</td><td>168</td><td>164</td></tr>
<tr><td>13</td><td>224</td><td>220</td></tr>
<tr><td>16</td><td>296</td><td>289</td></tr>
<tr><td>20</td><td>403</td><td>392</td></tr></tbody></table><table><thead><tr><th>区间</th><th>N(A,B) 的下界</th><th>有向余量下界</th></tr></thead><tbody><tr><td>[3,33]</td><td>4</td><td>0.41449</td></tr>
<tr><td>[3,51]</td><td>5</td><td>1.03209</td></tr>
<tr><td>[3,77]</td><td>6</td><td>0.12513</td></tr>
<tr><td>[13,89]</td><td>2</td><td>0.00512</td></tr></tbody></table>
### E15　phase energy

30B≥241r 保证两项。次数配对的平方余项表列出的倍率均以 B/r 衡量。
<table><thead><tr><th>N(A,B) 至少为</th><th>上一轮充分门槛 X</th><th>本轮充分门槛 X</th></tr></thead><tbody><tr><td>1</td><td>69/20</td><td>17/5</td></tr>
<tr><td>2</td><td>163/20</td><td>241/30</td></tr>
<tr><td>3</td><td>19</td><td>94/5</td></tr>
<tr><td>4</td><td>65/2</td><td>31</td></tr>
<tr><td>5</td><td>99/2</td><td>93/2</td></tr>
<tr><td>6</td><td>75</td><td>141/2</td></tr>
<tr><td>7</td><td>107</td><td>199/2</td></tr></tbody></table><table><thead><tr><th>固定窗</th><th>N(A,B) 下界</th><th>有向余量至少为</th></tr></thead><tbody><tr><td>[3,31]</td><td>4</td><td>0.34554</td></tr>
<tr><td>[3,47]</td><td>5</td><td>0.48152</td></tr>
<tr><td>[3,49]</td><td>5</td><td>1.85715</td></tr>
<tr><td>[15,105]</td><td>2</td><td>0.00467</td></tr></tbody></table><table><thead><tr><th>N(A,B) 至少为</th><th>X 门槛</th><th>N(A,B) 至少为</th><th>X 门槛</th></tr></thead><tbody><tr><td>8</td><td>124</td><td>19</td><td>354</td></tr>
<tr><td>13</td><td>218</td><td>20</td><td>384</td></tr>
<tr><td>14</td><td>238</td><td>21</td><td>406</td></tr>
<tr><td>15</td><td>259</td><td>22</td><td>431</td></tr>
<tr><td>16</td><td>285</td><td>23</td><td>455</td></tr>
<tr><td>17</td><td>304</td><td>24</td><td>474</td></tr>
<tr><td>18</td><td>330</td><td>25</td><td>505</td></tr>
<tr><td></td><td></td><td>27</td><td>554</td></tr></tbody></table>
### E16　pool energy

N(203,3719) 的旧下界 2 提高到 3。N(11,69)≥2。
<table><thead><tr><th>保证的无理值数</th><th>上一轮 X</th><th>本轮 X</th><th>有理证书的最小余量下界</th></tr></thead><tbody><tr><td>2</td><td>241/30</td><td>321/40</td><td>0.00142</td></tr>
<tr><td>3</td><td>94/5</td><td>37/2</td><td>0.01109</td></tr>
<tr><td>4</td><td>31</td><td>61/2</td><td>0.01874</td></tr>
<tr><td>5</td><td>93/2</td><td>91/2</td><td>0.37320</td></tr>
<tr><td>6</td><td>141/2</td><td>70</td><td>0.33649</td></tr>
<tr><td>8</td><td>124</td><td>123</td><td>0.11808</td></tr>
<tr><td>9</td><td>143</td><td>141</td><td>0.30563</td></tr>
<tr><td>10</td><td>164</td><td>162</td><td>6.55460</td></tr>
<tr><td>11</td><td>178</td><td>176</td><td>0.59066</td></tr>
<tr><td>12</td><td>197</td><td>194</td><td>0.25099</td></tr>
<tr><td>26</td><td>上一轮表中未单列</td><td>526</td><td>4.95903</td></tr>
<tr><td>28</td><td>上一轮表中未单列</td><td>578</td><td>3.96764</td></tr>
<tr><td>29</td><td>上一轮表中未单列</td><td>609</td><td>5.00848</td></tr>
<tr><td>30</td><td>上一轮表中未单列</td><td>638</td><td>17.94346</td></tr></tbody></table>
### E17　extended thresholds

X≥1599/200 保证两项。若 103≤A≤319，可用 X≥799/100。N(53,409)、N(103,807)、N(203,1607) 均至少两项。
<table><thead><tr><th>保证的项数</th><th>上一版门槛 X</th><th>新门槛 X</th><th>有向余量下界</th></tr></thead><tbody><tr><td>2</td><td>321/40</td><td>1599/200</td><td>0.00312</td></tr>
<tr><td>5</td><td>91/2</td><td>45</td><td>0.15634</td></tr>
<tr><td>6</td><td>70</td><td>137/2</td><td>0.18378</td></tr>
<tr><td>7</td><td>199/2</td><td>96</td><td>0.22899</td></tr></tbody></table><table><thead><tr><th>保证的项数</th><th>31</th><th>32</th><th>33</th><th>34</th><th>35</th><th>36</th></tr></thead><tbody><tr><td>门槛 X</td><td>663</td><td>697</td><td>725</td><td>754</td><td>785</td><td>816</td></tr>
<tr><td>有向余量下界</td><td>4.39607</td><td>12.16383</td><td>21.35438</td><td>30.98839</td><td>37.66255</td><td>30.55920</td></tr></tbody></table>
### E19　layered tail

B≥8r−1 也给出两项。[13,87]、[15,103]、[17,119]、[19,135] 各至少两项。N(3,987) 的下界由 36 提到 42。
<table><thead><tr><th>保证至少有</th><th>上一版的统一门槛</th><th>新的统一门槛 X</th></tr></thead><tbody><tr><td>2</td><td>1599/200=7.995</td><td>63/8=7.875</td></tr>
<tr><td>4</td><td>61/2=30.5</td><td>121/4=30.25</td></tr>
<tr><td>6</td><td>137/2=68.5</td><td>68</td></tr>
<tr><td>36</td><td>816</td><td>795</td></tr>
<tr><td>37</td><td></td><td>826</td></tr>
<tr><td>38</td><td></td><td>866</td></tr>
<tr><td>39</td><td></td><td>895</td></tr>
<tr><td>40</td><td></td><td>925</td></tr>
<tr><td>41</td><td></td><td>956</td></tr>
<tr><td>42</td><td></td><td>987</td></tr>
<tr><td>43</td><td></td><td>1000</td></tr>
<tr><td>45</td><td></td><td>1085</td></tr>
<tr><td>50</td><td></td><td>1250</td></tr></tbody></table>
### E20　calibrated tilt

[3,1181]、[3,1401]、[3,1551] 的下界由 45、50、55 增至 48、55、60。若 3≤A≤43，用 B≥47r/6；若 3≤A≤61，用 B≥157r/20，均保证两项。
<table><thead><tr><th>右端点条件</th><th>N(A,B) 至少为</th><th>有向余量下界</th></tr></thead><tbody><tr><td>B\ge1180r</td><td>48</td><td>15.22006</td></tr>
<tr><td>B\ge1400r</td><td>55</td><td>34.75069</td></tr>
<tr><td>B\ge1550r</td><td>60</td><td>11.84333</td></tr></tbody></table>
### E21　grouped strips

[11,67]、[13,83]、[15,97]、[17,113] 均至少两项。B≥8r−3 保证两项。N(101,309) 从 0 到 1，N(1000003,370000371) 从 19 到 20。
<table><thead><tr><th>有限窗条件</th><th>N(A,B) 下界</th><th>对应证书</th></tr></thead><tbody><tr><td>B+1\ge25(A-2)/8</td><td>1</td><td>整数单相位带与偶清分母端点</td></tr>
<tr><td>B+1\ge38(A-2)/5</td><td>2</td><td>半整数删孔与有限端点核验</td></tr>
<tr><td>B\ge370(A-2)</td><td>20</td><td>联合轮廓与尾部校准</td></tr>
<tr><td>B\ge1750(A-2)</td><td>65</td><td>新高计数证书</td></tr>
<tr><td>B\ge1930(A-2)</td><td>70</td><td>新高计数证书</td></tr></tbody></table>
### R07　ranked heads
<table><thead><tr><th>下界</th><th>本轮条件</th><th>上一版统一条件</th><th>证明</th></tr></thead><tbody><tr><td>2</td><td>B+1≥(183/25)r</td><td>B+1≥(38/5)r</td><td>有限 Hasse 块与大素数根重数</td></tr>
<tr><td>3</td><td>B+1\ge18r</td><td>B≥(37/2)r</td><td>分母三的完整相位</td></tr>
<tr><td>4</td><td>B+1≥(121/4)r</td><td>B≥(121/4)r</td><td>偶数清分母端点的短前缀证书</td></tr>
<tr><td>7</td><td>B+1\ge96r</td><td>B\ge96r</td><td>偶清分母七相位界</td></tr></tbody></table><table><thead><tr><th>固定区间</th><th>本轮下界</th><th>上轮证明的对应右端</th></tr></thead><tbody><tr><td>[3,29]</td><td>4</td><td>31</td></tr>
<tr><td>[3,43]</td><td>5</td><td>45</td></tr>
<tr><td>[3,67]</td><td>6</td><td>69</td></tr>
<tr><td>[11,65]</td><td>2</td><td>67</td></tr>
<tr><td>[13,81]</td><td>2</td><td>83</td></tr></tbody></table>
证书包 <code>finite-zeta-window-ranked-heads-certificates.zip</code>。

### R08　wide hole

N(3,93)≥7，较旧证书的右端 95 提前两格。左端取 5、7、9、11 时，同一右端分别至少 6、5、4、3 项。
<table><thead><tr><th>下界</th><th>本轮条件</th><th>前轮条件</th></tr></thead><tbody><tr><td>2</td><td>B\ge7r</td><td>B+1≥(183/25)r</td></tr>
<tr><td>3</td><td>B+1≥(35/2)r</td><td>B+1\ge18r</td></tr>
<tr><td>4</td><td>B+1\ge30r</td><td>B+1≥(121/4)r</td></tr>
<tr><td>6</td><td>B+1\ge68r</td><td>B\ge68r</td></tr></tbody></table>
证书包 <code>finite-zeta-window-wide-hole-certificates.zip</code>。

### R09　subseven

N(3,121)≥8、N(5,121)≥7、N(7,121)≥6。
<table><thead><tr><th>本轮新界</th><th>前一版</th></tr></thead><tbody><tr><td>B+1≥(139/20)r 保证至少两项</td><td>B\ge7r</td></tr>
<tr><td>B+1≥(87/5)r 保证至少三项</td><td>B+1≥(35/2)r</td></tr>
<tr><td>N(3,121)\ge8</td><td>N(3,123)\ge8</td></tr></tbody></table>
证书包 <code>finite-zeta-window-subseven-certificates.zip</code>。

### R10　covariance prefix

固定前缀扣去左端外的容量后，[5,139]、[7,157]、[9,173]、[11,193]、[13,215] 各至少八项。
<table><thead><tr><th>保证个数</th><th>本轮的充分条件</th><th>上一版的充分条件</th></tr></thead><tbody><tr><td>2</td><td>B+1≥(277/40)r=6.925r</td><td>B+1\ge6.95r</td></tr>
<tr><td>3</td><td>B+1≥(347/20)r=17.35r</td><td>B+1\ge17.4r</td></tr>
<tr><td>4</td><td>B+1≥(59/2)r=29.5r</td><td>B+1\ge30r</td></tr></tbody></table><table><thead><tr><th>固定前缀</th><th>已证至少</th><th>上一版证书给出同样下界的首个奇右端</th><th>有向余量</th></tr></thead><tbody><tr><td>[3,139]</td><td>9</td><td>141</td><td>96931/10^5</td></tr>
<tr><td>[3,157]</td><td>10</td><td>163</td><td>127853/10^5</td></tr>
<tr><td>[3,173]</td><td>11</td><td>177</td><td>6898/10^5</td></tr>
<tr><td>[3,193]</td><td>12</td><td>195</td><td>127273/10^5</td></tr>
<tr><td>[3,215]</td><td>13</td><td>219</td><td>309106/10^5</td></tr></tbody></table>
证书包 <code>finite-zeta-window-covariance-prefix-certificates.zip</code>。

### R11　wide ladder
<table><thead><tr><th>保证的无理奇 ζ 值个数</th><th>本轮的充分条件</th><th>上一版的充分条件</th></tr></thead><tbody><tr><td>4</td><td>B+1≥(146/5)r=29.2r</td><td>B+1\ge29.5r</td></tr>
<tr><td>5</td><td>B+1\ge44r</td><td>B\ge45r</td></tr></tbody></table>
证书包 <code>finite-zeta-window-wide-ladder-certificates.zip</code>。

### R12　phases

[5,65]、[7,65]、[9,65] 至少 5、4、3 项。[13,213] 和 [15,235] 各至少八项。
<table><thead><tr><th>保证个数</th><th>本轮充分条件</th><th>上一版充分条件</th></tr></thead><tbody><tr><td>6</td><td>B+1≥(133/2)r=66.5r</td><td>B+1\ge68r</td></tr>
<tr><td>7</td><td>B+1≥(379/4)r=94.75r</td><td>B+1\ge96r</td></tr></tbody></table><table><thead><tr><th>保证个数</th><th>本轮证得的前缀</th><th>上一版达到该下界的前缀</th><th>有向余量下界</th></tr></thead><tbody><tr><td>6</td><td>[3,65]</td><td>[3,67]</td><td>4353/10^5</td></tr>
<tr><td>13</td><td>[3,213]</td><td>[3,215]</td><td>147019/10^5</td></tr>
<tr><td>14</td><td>[3,235]</td><td>[3,239]</td><td>496976/10^5</td></tr></tbody></table>
证书包 <code>finite-zeta-window-phases-certificates.zip</code>。

### R13　root entropy

N(3,257)≥15，旧证书右端为 259。N(17,257) 的同端点下界由 7 提到 8。对任意左端，B≥123r 的 8 项结论另有根行估值证书。

证书包 <code>finite-zeta-window-root-entropy-certificates.zip</code>。

### R14　signed phase

B+1≥(527/8)r 及 B+1≥93r 分别保证 6 项和 7 项。N(3,117)≥8，N(3,283)≥16。
<table><thead><tr><th>至少 q 项</th><th>上一版 x</th><th>本轮 x</th><th>r=1 所用前缀右端</th><th>r\ge3 的有向余量下界</th></tr></thead><tbody><tr><td>8</td><td>123</td><td>121</td><td>117</td><td>2.04393</td></tr>
<tr><td>9</td><td>141</td><td>138</td><td>139</td><td>0.42464</td></tr>
<tr><td>10</td><td>162</td><td>157</td><td>157</td><td>3.54816</td></tr>
<tr><td>11</td><td>176</td><td>175</td><td>173</td><td>2.43053</td></tr>
<tr><td>12</td><td>194</td><td>193</td><td>193</td><td>1.64431</td></tr>
<tr><td>13</td><td>218</td><td>215</td><td>213</td><td>5.82454</td></tr>
<tr><td>14</td><td>238</td><td>235</td><td>235</td><td>0.25838</td></tr>
<tr><td>15</td><td>259</td><td>256</td><td>257</td><td>3.45380</td></tr>
<tr><td>16</td><td>285</td><td>282</td><td>283</td><td>10.51675</td></tr></tbody></table>
证书包 <code>finite-zeta-window-signed-phase-certificates.zip</code>。

### R15　factorial columns

B+2≥(171/4)r 保证 5 项，另有 B+1≥(343/8)r 的证明。N(3,41)、N(3,115)、N(3,137)、N(3,249)、N(3,293)、N(3,317) 分别至少 5、8、9、15、17、18 项。
<table><thead><tr><th>保证 q 项</th><th>旧 x</th><th>新 x</th><th>有向余量</th></tr></thead><tbody><tr><td>8</td><td>121</td><td>118</td><td>1.95203</td></tr>
<tr><td>9</td><td>138</td><td>136</td><td>3.11456</td></tr>
<tr><td>15</td><td>256</td><td>249</td><td>3.63634</td></tr>
<tr><td>17</td><td>304</td><td>294</td><td>4.84874</td></tr>
<tr><td>18</td><td>330</td><td>319</td><td>7.63697</td></tr>
<tr><td>26</td><td>526</td><td>510</td><td>5.40034</td></tr>
<tr><td>36</td><td>795</td><td>770</td><td>12.81307</td></tr>
<tr><td>43</td><td>1000</td><td>970</td><td>31.53609</td></tr>
<tr><td>45</td><td>1085</td><td>1050</td><td>31.03889</td></tr>
<tr><td>50</td><td>1250</td><td>1200</td><td>17.68974</td></tr></tbody></table>
证书包 <code>finite-zeta-window-factorial-columns-certificates.zip</code>。

### R16　dense factorial

连续分母表按 B≥r(cKq<sub>K</sub>+2K+2) 使用，表内 u 给出计数 K−u+1。适用起点从 512 降到 100。
<table><thead><tr><th>至少 q 项</th><th>旧 x</th><th>新 x</th><th>有向余量</th></tr></thead><tbody><tr><td>19</td><td>354</td><td>345</td><td>9.71456</td></tr>
<tr><td>20</td><td>370</td><td>358</td><td>3.86543</td></tr>
<tr><td>21</td><td>406</td><td>390</td><td>9.22008</td></tr>
<tr><td>22</td><td>431</td><td>412</td><td>3.32622</td></tr>
<tr><td>28</td><td>578</td><td>560</td><td>2.90243</td></tr>
<tr><td>65</td><td>1750</td><td>1670</td><td>13.12723</td></tr>
<tr><td>70</td><td>1930</td><td>1855</td><td>42.58321</td></tr></tbody></table><table><thead><tr><th>K 范围</th><th>系数 c</th></tr></thead><tbody><tr><td>100 至 127</td><td>28/25</td></tr>
<tr><td>128 至 179</td><td>99/100</td></tr>
<tr><td>180 至 255</td><td>9/10</td></tr>
<tr><td>256 至 511</td><td>4/5</td></tr>
<tr><td>512 至 1023</td><td>7/10</td></tr>
<tr><td>1024 至 2047</td><td>31/50</td></tr>
<tr><td>2048 至 4095</td><td>29/50</td></tr>
<tr><td>4096 至 9999</td><td>27/50</td></tr>
<tr><td>K\ge10^4</td><td>57/100</td></tr>
<tr><td>K\ge10^6</td><td>19/40</td></tr></tbody></table>
证书包 <code>finite-zeta-window-dense-factorial-certificates.zip</code>。

### R17　medium primes

统一倍率表对奇 A≥3 成立，旧值的测试左端为 1000000003。连续分母表使用 B≥r(cKq<sub>K</sub>+2K+2)。
<table><thead><tr><th>保证项数 q</th><th>门槛 x</th><th>同窗旧版下界</th><th>有向余量</th></tr></thead><tbody><tr><td>9</td><td>134</td><td>8</td><td>1.89660</td></tr>
<tr><td>10</td><td>155</td><td>9</td><td>9.96916</td></tr>
<tr><td>18</td><td>315</td><td>17</td><td>7.22910</td></tr>
<tr><td>71</td><td>2220</td><td>70</td><td>19.75086</td></tr>
<tr><td>100</td><td>3550</td><td>95</td><td>199.87094</td></tr>
<tr><td>150</td><td>6230</td><td>139</td><td>792.84095</td></tr>
<tr><td>250</td><td>12500</td><td>231</td><td>193.89830</td></tr>
<tr><td>350</td><td>20000</td><td>340</td><td>444.29961</td></tr>
<tr><td>550</td><td>38000</td><td>509</td><td>857.61115</td></tr></tbody></table><table><thead><tr><th>K 的适用条件</th><th>上一轮 c</th><th>本轮 c</th><th>有向归一化余量</th></tr></thead><tbody><tr><td>K\ge10000</td><td>0.570</td><td>0.560</td><td>0.45971</td></tr>
<tr><td>K\ge1000000</td><td>0.475</td><td>0.468</td><td>0.78720</td></tr></tbody></table>
证书包 <code>finite-zeta-window-medium-primes-certificates.zip</code>。

### R18　round18

两条两项条件的适用范围可取并集。连续分母表取 u=⌊3K/10⌋，B≥r(cKq<sub>K</sub>+2K+2) 保证 K−u+1 项。
<table><thead><tr><th>保证项数</th><th>本轮充分条件</th><th>第 17 轮对应直接判据</th></tr></thead><tbody><tr><td>2</td><td>B+1≥(173/25)r=6.92r</td><td>B+1≥(277/40)r=6.925r</td></tr>
<tr><td>2</td><td>B+2≥(277/40)r</td><td>B+1≥(277/40)r</td></tr>
<tr><td>3</td><td>B+2≥(347/20)r</td><td>B+1≥(347/20)r</td></tr>
<tr><td>8</td><td>B\ge115r</td><td>B\ge118r</td></tr></tbody></table><table><thead><tr><th>至少项数</th><th>门槛 x</th><th>同窗旧版下界</th></tr></thead><tbody><tr><td>250</td><td>11,500</td><td>231</td></tr>
<tr><td>550</td><td>34,800</td><td>479</td></tr>
<tr><td>750</td><td>55,500</td><td>685</td></tr>
<tr><td>1,000</td><td>86,000</td><td>928</td></tr>
<tr><td>1,500</td><td>155,000</td><td>1,376</td></tr>
<tr><td>2,000</td><td>247,000</td><td>1,919</td></tr>
<tr><td>10,000</td><td>2,800,000</td><td>9,497</td></tr></tbody></table><table><thead><tr><th>K 下界</th><th>旧系数 c</th><th>新系数 c</th></tr></thead><tbody><tr><td>10^4</td><td>.560</td><td>.545</td></tr>
<tr><td>10^6</td><td>.468</td><td>.453</td></tr>
<tr><td>10^7</td><td>.468</td><td>.445</td></tr></tbody></table>
证书包 <code>finite-zeta-window-round18-certificates.zip</code>。

### R19　round19

N(9,19)≥1。B+1≥6.91r 保证两项。B≥41 且 B+64≥42.7r 保证五项，B≥65 且 B+16≥(527/8)r 保证六项，B≥93 且 B+112≥93r 保证七项。连续分母门槛沿用 r(cKq<sub>K</sub>+2K+2)，K≥80000 时另可用 c=0.49。
<table><thead><tr><th>有限 K 范围</th><th>第 18 轮对应系数</th><th>本轮 c</th></tr></thead><tbody><tr><td>100–127</td><td>1.12</td><td>1.00</td></tr>
<tr><td>128–179</td><td>.99</td><td>.88</td></tr>
<tr><td>180–255</td><td>.90</td><td>.83</td></tr>
<tr><td>256–511</td><td>.80</td><td>.74</td></tr>
<tr><td>512–1,023</td><td>.70</td><td>.64</td></tr>
<tr><td>1,024–2,047</td><td>.62</td><td>.60</td></tr>
<tr><td>2,048–4,095</td><td>.58</td><td>.54</td></tr>
<tr><td>4,096–9,999</td><td>.54</td><td>.51</td></tr>
<tr><td>10,000–19,999</td><td>.545</td><td>.49</td></tr>
<tr><td>20,000–39,999</td><td>.545</td><td>.48</td></tr>
<tr><td>40,000–79,999</td><td>.545</td><td>.47</td></tr></tbody></table>
证书包 <code>finite-zeta-window-round19-certificates.zip</code>。

### R20　round20
<table><thead><tr><th>至少无理项数</th><th>本轮适用条件</th><th>第 19 轮的统一条件</th><th>同一有限区间的下界变化</th></tr></thead><tbody><tr><td>2</td><td>B+2\ge6.91r</td><td>B+1\ge6.91r</td><td>[47,309] 一项 → 两项</td></tr>
<tr><td>3</td><td>B+1\ge17.32r</td><td>B+2\ge17.35r</td><td>[2003,34657] 两项 → 三项</td></tr>
<tr><td>4</td><td>B\ge29 且 B+24\ge29.19r</td><td>B+1\ge29.2r</td><td>[100003,2919007] 三项 → 四项</td></tr></tbody></table><table><thead><tr><th>T 的明示下界</th><th>c</th><th>有向余量下界</th></tr></thead><tbody><tr><td>10^7</td><td>16059/50000=.32118</td><td>627/10^5</td></tr>
<tr><td>10^8</td><td>31293/100000=.31293</td><td>2552/10^5</td></tr></tbody></table>
证书包 <code>finite-zeta-window-round20-certificates.zip</code>。

### R21　round21
<table><thead><tr><th>项数</th><th>本轮条件</th><th>第 20 轮统一条件</th><th>同窗比较</th></tr></thead><tbody><tr><td>2</td><td>B+1\ge6.90r，同时保留 B+2\ge6.91r</td><td>B+2\ge6.91r</td><td>[113,765]、[100003,690007] 均从 1 到 2</td></tr>
<tr><td>3</td><td>B+2\ge17.32r</td><td>B+1\ge17.32r</td><td>[2007,34725] 从 2 到 3</td></tr>
<tr><td>7</td><td>B\ge93 且 B+164\ge92.99r</td><td>B\ge93 且 B+112\ge93r</td><td>[100003,9298929] 从 6 到 7</td></tr>
<tr><td>8</td><td>B\ge114.75r，或 B\ge113 且 B+208\ge114.89r</td><td>B\ge115r，另有固定前缀</td><td>[100003,11475115] 从 7 到 8</td></tr></tbody></table><table><thead><tr><th>T_0</th><th>c</th><th>有向标量余量下界</th></tr></thead><tbody><tr><td>100,000</td><td>.359</td><td>.238311</td></tr>
<tr><td>200,000</td><td>.341</td><td>.702303</td></tr>
<tr><td>350,000</td><td>.332</td><td>.363324</td></tr>
<tr><td>800,000</td><td>.323</td><td>.544925</td></tr>
<tr><td>2,000,000</td><td>.320</td><td>.445653</td></tr>
<tr><td>5,000,000</td><td>.312</td><td>.277014</td></tr>
<tr><td>10,000,000</td><td>.30884</td><td>.010039</td></tr>
<tr><td>100,000,000</td><td>.30631</td><td>.021970</td></tr></tbody></table>
证书包 <code>finite-zeta-window-round21-certificates.zip</code>。

### R22　round22
<table><thead><tr><th>已证下界</th><th>本轮的充分条件</th><th>同一有限窗中的改进</th></tr></thead><tbody><tr><td>5</td><td>B\ge41 且 B+64\ge42.65r</td><td>[100003,4264979] 从 4 到 5</td></tr>
<tr><td>6</td><td>B\ge65 且 B+32\ge65.80r</td><td>[100003,6580035] 从 5 到 6</td></tr>
<tr><td>2</td><td>奇 r\ge343 且 B+2\ge6.90r</td><td>[345,2365] 从 1 到 2</td></tr>
<tr><td>2</td><td>固定窗 [89,599]、[111,751]</td><td>两窗各自从 1 到 2</td></tr></tbody></table><table><thead><tr><th>T 范围</th><th>c</th><th>T 范围</th><th>c</th></tr></thead><tbody><tr><td>1000–1499</td><td>.489</td><td>1500–2499</td><td>.456</td></tr>
<tr><td>2500–3999</td><td>.434</td><td>4000–6999</td><td>.415</td></tr>
<tr><td>7000–9999</td><td>.385</td><td>10000–14999</td><td>.374</td></tr>
<tr><td>15000–24999</td><td>.364</td><td>25000–39999</td><td>.355</td></tr>
<tr><td>40000–59999</td><td>.349</td><td>60000–99999</td><td>.342</td></tr>
<tr><td>100000–149999</td><td>.337</td><td>2000–2020</td><td>.431</td></tr>
<tr><td>10000–10100</td><td>.369</td><td></td><td></td></tr></tbody></table>
证书包 <code>finite-zeta-window-round22-certificates.zip</code>。

### R23　round23

B≥133r 保证 9 项。截断 γ=0.7、α=0.337 的有限尺度表使用 B≥r(cTq<sub>T</sub>+2)。下方较大尺度表的 γ=19/50，右端式为 B≥r(cTq<sub>T</sub>+2T+2)。
<table><thead><tr><th>整数尺度 T</th><th>c</th><th>整数尺度 T</th><th>c</th></tr></thead><tbody><tr><td>700–999</td><td>.516</td><td>1000–1499</td><td>.478</td></tr>
<tr><td>1500–1999</td><td>.452</td><td>2000–2999</td><td>.432</td></tr>
<tr><td>3000–3999</td><td>.412</td><td>4000–5999</td><td>.400</td></tr>
<tr><td>6000–9999</td><td>.384</td><td>10000–14999</td><td>.373</td></tr>
<tr><td>15000–24999</td><td>.363</td><td>25000–39999</td><td>.355</td></tr>
<tr><td>40000–59999</td><td>.348</td><td>60000–99999</td><td>.342</td></tr>
<tr><td>700–707</td><td>.501</td><td>1000–1010</td><td>.468</td></tr>
<tr><td>2000–2020</td><td>.423</td><td>10000–10100</td><td>.367</td></tr></tbody></table><table><thead><tr><th>整数尺度下界</th><th>α</th><th>c</th><th>有向标量余量下界</th></tr></thead><tbody><tr><td>10^6</td><td>.255</td><td>.18915</td><td>.000809</td></tr>
<tr><td>2\cdot10^6</td><td>.2575</td><td>.18496</td><td>.012143</td></tr>
<tr><td>5\cdot10^6</td><td>.26</td><td>.18131</td><td>.008074</td></tr>
<tr><td>10^7</td><td>.2612</td><td>.17964</td><td>.026562</td></tr>
<tr><td>10^8</td><td>.2619</td><td>.17746</td><td>.032333</td></tr></tbody></table>
证书包 <code>finite-zeta-window-round23-certificates.zip</code>。

### R24　round24

10(B+2)≥69r 保证两项。13 个实际整数尺度上有 104 条门槛及计数均严格递增的分母池证书。其余六档覆盖 T≥100000 的首个尺度起，第一档需要 B≥25325977r。
<table><thead><tr><th>下界</th><th>上轮统一倍率</th><th>本轮条件</th><th>有向余量</th></tr></thead><tbody><tr><td>10</td><td>155</td><td>B\ge151r</td><td>269395/10^5</td></tr>
<tr><td>11</td><td>175</td><td>B\ge167r</td><td>272801/10^5</td></tr>
<tr><td>17</td><td>294</td><td>B\ge288r，且 B\ge291</td><td>17375/10^5</td></tr></tbody></table>
证书包 <code>finite-zeta-window-round24-certificates.zip</code>。

### R25　round25

若 A≥5003 且 10(B+8)≥69r，至少两项。中尺度采用 B≥r(cTq<sub>T</sub>+2)。随后两档较大尺度取 γ=3/8，右端式改为 B≥r(cTq<sub>T</sub>+2T+2)。
<table><thead><tr><th>项数</th><th>原倍率</th><th>新倍率 x</th><th>A=3 的已证右端</th></tr></thead><tbody><tr><td>12</td><td>193</td><td>187</td><td>193</td></tr>
<tr><td>13</td><td>215</td><td>207</td><td>213</td></tr>
<tr><td>14</td><td>235</td><td>227</td><td>235</td></tr>
<tr><td>16</td><td>282</td><td>275</td><td>283</td></tr>
<tr><td>18</td><td>315</td><td>311</td><td>315</td></tr></tbody></table><table><thead><tr><th>整数尺度</th><th>截断 γ</th><th>α</th><th>c</th></tr></thead><tbody><tr><td>1400–1999</td><td>.52</td><td>.27</td><td>.414</td></tr>
<tr><td>2000–2999</td><td>.48</td><td>.25</td><td>.382</td></tr>
<tr><td>3000–4999</td><td>.48</td><td>.25</td><td>.365</td></tr>
<tr><td>5000–7999</td><td>.48</td><td>.25</td><td>.352</td></tr>
<tr><td>8000–11999</td><td>.48</td><td>.25</td><td>.338</td></tr>
<tr><td>12000–19999</td><td>.48</td><td>.25</td><td>.325</td></tr>
<tr><td>20000–39999</td><td>.48</td><td>.25</td><td>.319</td></tr>
<tr><td>40000–64999</td><td>.48</td><td>.25</td><td>.303</td></tr>
<tr><td>65000–99999</td><td>.48</td><td>.25</td><td>.299</td></tr></tbody></table><table><thead><tr><th>整数尺度下界</th><th>α</th><th>c</th><th>首尺度 B/r 门槛</th><th>标量余量下界</th></tr></thead><tbody><tr><td>10^6</td><td>.2603</td><td>.17997</td><td>671,128,462</td><td>.006463</td></tr>
<tr><td>10^7</td><td>.2640</td><td>.17330</td><td>22,034,299,002</td><td>.008857</td></tr></tbody></table>
证书包 <code>finite-zeta-window-round25-certificates.zip</code>。

### R26　round26

中尺度使用 γ=2/5、右端 B≥r(cTq<sub>T</sub>+2)。五档较宽尺度取 γ=3/8，门槛为 B≥r(cTq<sub>T</sub>+2T+2)。
<table><thead><tr><th>条件</th><th>保证的下界</th><th>本轮变化</th></tr></thead><tbody><tr><td>A\ge2745，10(B+8)\ge69r</td><td>2</td><td>左端起点由 5003 降至 2745</td></tr>
<tr><td>A\ge5003，10(B+12)\ge69r</td><td>2</td><td>同一左端的最小右端再提前 4 个整数单位</td></tr></tbody></table><table><thead><tr><th>项数</th><th>原倍率</th><th>奇 A\ge5 的新条件</th><th>A=3 的已证右端</th><th>有向余量</th></tr></thead><tbody><tr><td>15</td><td>249</td><td>B\ge245r</td><td>249</td><td>308866/10^5</td></tr>
<tr><td>19</td><td>345</td><td>B\ge339r</td><td>345</td><td>757821/10^5</td></tr></tbody></table><table><thead><tr><th>整数尺度 T</th><th>α</th><th>c</th><th>严格核验分块数</th></tr></thead><tbody><tr><td>100,000–149,999</td><td>.255</td><td>.218</td><td>42</td></tr>
<tr><td>150,000–224,999</td><td>.26</td><td>.212</td><td>41</td></tr>
<tr><td>225,000–324,999</td><td>.255</td><td>.213</td><td>38</td></tr>
<tr><td>325,000–399,999</td><td>.26</td><td>.208</td><td>21</td></tr></tbody></table><table><thead><tr><th>T_0</th><th>α</th><th>c</th><th>首尺度 B/r 门槛</th></tr></thead><tbody><tr><td>1,000,000</td><td>.26220</td><td>.17877</td><td>666,666,862</td></tr>
<tr><td>3,000,000</td><td>.26320</td><td>.17538</td><td>3,531,664,142</td></tr>
<tr><td>10,000,000</td><td>.26510</td><td>.17252</td><td>21,935,215,602</td></tr>
<tr><td>100,000,000</td><td>.26695</td><td>.16976</td><td>729,590,816,002</td></tr>
<tr><td>1,000,000,000</td><td>.26745</td><td>.16861</td><td>24,275,938,650,002</td></tr></tbody></table>
证书包 <code>finite-zeta-window-round26-certificates.zip</code>。

### R27　round27

1250B≥8623r 保证两项。奇 A≥8565 时另可用 10(B+20)≥69r。中尺度 γ=0.38、α=0.254，附加项为 2；大尺度 γ=3/8，附加项为 2T+2。
<table><thead><tr><th>项数</th><th>原倍率</th><th>奇 A\ge5 的新条件</th><th>A=3 的已证右端</th><th>有向余量</th></tr></thead><tbody><tr><td>20</td><td>358</td><td>B\ge353r</td><td>359</td><td>412967/10^5</td></tr>
<tr><td>21</td><td>390</td><td>B\ge385r</td><td>391</td><td>891751/10^5</td></tr>
<tr><td>22</td><td>412</td><td>B\ge407r</td><td>413</td><td>292373/10^5</td></tr>
<tr><td>23</td><td>455</td><td>B\ge447r</td><td>455</td><td>4076553/10^5</td></tr></tbody></table><table><thead><tr><th>整数尺度 T</th><th>宽度系数 c</th><th>严格核验分块数</th></tr></thead><tbody><tr><td>400,000–524,999</td><td>.192</td><td>45</td></tr>
<tr><td>525,000–699,999</td><td>.191</td><td>47</td></tr>
<tr><td>700,000–849,999</td><td>.190</td><td>32</td></tr>
<tr><td>850,000–999,999</td><td>.188</td><td>27</td></tr></tbody></table><table><thead><tr><th>T_0</th><th>α</th><th>c</th><th>首尺度 B/r 门槛</th></tr></thead><tbody><tr><td>2,000,000</td><td>.26871</td><td>.17265</td><td>1,864,131,102</td></tr>
<tr><td>5,000,000</td><td>.27052</td><td>.16986</td><td>7,472,799,102</td></tr>
<tr><td>30,000,000</td><td>.27191</td><td>.16722</td><td>114,092,334,602</td></tr>
<tr><td>300,000,000</td><td>.27239</td><td>.16580</td><td>3,807,500,640,002</td></tr></tbody></table>
证书包 <code>finite-zeta-window-round27-certificates.zip</code>。

### R28　round28

20000(B+1)≥137959r 保证两项。r≥7401 时还可用 10(B+18)≥69r；在 7401≤r≤8291 中有 207 个奇左端的合格右端可再缩短。
<table><thead><tr><th>可用的有限整数尺度下端 T_0</th><th>维数参数 α</th><th>右端系数 c</th><th>首尺度 B/r 门槛</th></tr></thead><tbody><tr><td>3,000,000</td><td>.275</td><td>.16788</td><td>3,380,891,642</td></tr>
<tr><td>10,000,000</td><td>.277</td><td>.16500</td><td>20,979,950,002</td></tr>
<tr><td>100,000,000</td><td>.278</td><td>.16278</td><td>699,600,548,002</td></tr>
<tr><td>1,000,000,000</td><td>.279</td><td>.16129</td><td>23,222,114,850,002</td></tr></tbody></table><table><thead><tr><th>下界</th><th>统一倍率 X</th><th>A=3 的奇右端</th><th>有向余量下界</th><th>A=2,000,003 的同窗奇右端</th><th>第 27 轮完整下界</th></tr></thead><tbody><tr><td>24</td><td>461</td><td>475</td><td>18.30015</td><td>922,000,461</td><td>23</td></tr>
<tr><td>25</td><td>487</td><td>505</td><td>16.84434</td><td>974,000,487</td><td>24</td></tr>
<tr><td>26</td><td>509</td><td>511</td><td>12.19166</td><td>1,018,000,509</td><td>25</td></tr>
<tr><td>28</td><td>559</td><td>561</td><td>8.30819</td><td>1,118,000,559</td><td>27</td></tr></tbody></table>
证书包 <code>finite-zeta-window-round28-certificates.zip</code>。

### R29　round29

B+1≥6.8979r 保证两项，奇 r≥1119 可用 B+2≥6.8979r。B+1≥17.317r 保证三项。
<table><thead><tr><th>q</th><th>倍率 X</th><th>A=3 的奇右端</th><th>同窗 A=2,000,003 的右端</th><th>第 28 轮完整下界</th><th>本轮有向余量下界</th></tr></thead><tbody><tr><td>27</td><td>541</td><td>555</td><td>1,082,000,541</td><td>26</td><td>26.50553</td></tr>
<tr><td>29</td><td>595</td><td>609</td><td>1,190,000,595</td><td>28</td><td>26.45392</td></tr>
<tr><td>30</td><td>623</td><td>639</td><td>1,246,000,623</td><td>29</td><td>32.48554</td></tr>
<tr><td>33</td><td>711</td><td>725</td><td>1,422,000,711</td><td>32</td><td>43.39615</td></tr></tbody></table>
证书包 <code>finite-zeta-window-round29-certificates.zip</code>。

### R30　round30

B+1≥17.3159r 保证三项。同倍率的 B+2 与 B+3 分别从奇 r≥12107 与 r≥30787 起适用。15 档联立分母池采用 B≥r(cTq<sub>T</sub>+2)。
<table><thead><tr><th>q</th><th>X</th><th>B_0</th><th>固定 A=2,000,003 的同窗右端</th><th>第 29 轮完整下界</th><th>秩余量下界</th></tr></thead><tbody><tr><td>31</td><td>649</td><td>663</td><td>1,298,000,649</td><td>30</td><td>23.06333</td></tr>
<tr><td>32</td><td>681</td><td>697</td><td>1,362,000,681</td><td>31</td><td>33.85403</td></tr>
<tr><td>34</td><td>739</td><td>755</td><td>1,478,000,739</td><td>33</td><td>47.47650</td></tr>
<tr><td>35</td><td>757</td><td>785</td><td>1,514,000,757</td><td>34</td><td>20.19326</td></tr></tbody></table>
证书包 <code>finite-zeta-window-round30-certificates.zip</code>。

### R31　round31

奇 r≥3 且 B+32≥65.77r 保证六项。B≥114.56r 保证八项。若奇 r≥3，B+208≥114.70r 亦保证八项。
<table><thead><tr><th>保证项数</th><th>X</th><th>A=3 的已证奇右端</th><th>A=2,000,003 的同窗奇右端</th><th>第 30 轮完整下界</th></tr></thead><tbody><tr><td>37</td><td>810</td><td>827</td><td>1,620,000,811</td><td>36</td></tr>
<tr><td>38</td><td>849</td><td>867</td><td>1,698,000,849</td><td>37</td></tr>
<tr><td>40</td><td>915</td><td>925</td><td>1,830,000,915</td><td>39</td></tr></tbody></table>
证书包 <code>finite-zeta-window-round31-certificates.zip</code>。

### R32　round32

七段连续尺度及原六段行势证书覆盖 1400≤T≤99999，使用 B≥r(cTq<sub>T</sub>+2)，保证 |𝒟(T)|−⌊T/4⌋+1 项。
<table><thead><tr><th>目标计数</th><th>对实际奇右端 B 的新条件</th><th>同一有限窗</th><th>旧下界</th><th>新下界</th></tr></thead><tbody><tr><td>9</td><td>B\ge132.5r，A\ge3</td><td>[100003,13250133]</td><td>8</td><td>9</td></tr>
<tr><td>10</td><td>B\ge150r，A\ge3</td><td>[100003,15000151]</td><td>9</td><td>10</td></tr>
<tr><td>11</td><td>B\ge166r，A\ge3</td><td>[100003,16600167]</td><td>10</td><td>11</td></tr>
<tr><td>41</td><td>B\ge941r，A\ge5</td><td>[2000003,1882000941]</td><td>40</td><td>41</td></tr></tbody></table>
证书包 <code>finite-zeta-window-round32-certificates.zip</code>。

### R33　round33

统一门槛表适用于奇 A≥5。六段有限池各取实际 γ、α，并用 B≥r(cTq<sub>T</sub>+2)。
<table><thead><tr><th>q</th><th>新倍率 X</th><th>同一窗口的 A</th><th>同一窗口的 B</th><th>旧下界</th><th>本轮下界</th></tr></thead><tbody><tr><td>12</td><td>185.5</td><td>100,003</td><td>18,550,187</td><td>11</td><td>12</td></tr>
<tr><td>13</td><td>205.5</td><td>100,003</td><td>20,550,207</td><td>12</td><td>13</td></tr>
<tr><td>14</td><td>225.5</td><td>100,003</td><td>22,550,227</td><td>13</td><td>14</td></tr>
<tr><td>15</td><td>244</td><td>100,003</td><td>24,400,245</td><td>14</td><td>15</td></tr>
<tr><td>16</td><td>269</td><td>2,000,003</td><td>538,000,269</td><td>15</td><td>16</td></tr>
<tr><td>18</td><td>310.5</td><td>2,000,003</td><td>621,000,311</td><td>17</td><td>18</td></tr>
<tr><td>19</td><td>336</td><td>2,000,003</td><td>672,000,337</td><td>18</td><td>19</td></tr>
<tr><td>20</td><td>352</td><td>2,000,003</td><td>704,000,353</td><td>19</td><td>20</td></tr>
<tr><td>24</td><td>455</td><td>2,000,003</td><td>910,000,455</td><td>23</td><td>24</td></tr>
<tr><td>26</td><td>504</td><td>2,000,003</td><td>1,008,000,505</td><td>25</td><td>26</td></tr>
<tr><td>29</td><td>586</td><td>2,000,003</td><td>1,172,000,587</td><td>28</td><td>29</td></tr>
<tr><td>35</td><td>745</td><td>2,000,003</td><td>1,490,000,745</td><td>34</td><td>35</td></tr>
<tr><td>36</td><td>753</td><td>2,000,003</td><td>1,506,000,753</td><td>34</td><td>36</td></tr>
<tr><td>42</td><td>950</td><td>2,000,003</td><td>1,900,000,951</td><td>41</td><td>42</td></tr></tbody></table><table><thead><tr><th>整数尺度 T</th><th>γ</th><th>α</th><th>旧参考 c</th><th>新 c</th></tr></thead><tbody><tr><td>4,000–4,999</td><td>0.48</td><td>0.25</td><td>0.3434</td><td>0.3429</td></tr>
<tr><td>13,000–19,999</td><td>0.48</td><td>0.25</td><td>0.3134</td><td>0.3131</td></tr>
<tr><td>65,000–99,999</td><td>0.48</td><td>0.25</td><td>0.2926</td><td>0.2923</td></tr>
<tr><td>100,000–119,999</td><td>0.40</td><td>0.255</td><td>0.218</td><td>0.2135</td></tr>
<tr><td>150,000–169,999</td><td>0.40</td><td>0.26</td><td>0.212</td><td>0.2078</td></tr>
<tr><td>225,000–244,999</td><td>0.40</td><td>0.255</td><td>0.213</td><td>0.2099</td></tr></tbody></table>
证书包 <code>finite-zeta-window-round33-certificates.zip</code>。

### R34　round34

统一门槛表适用于奇 A≥5，表中同窗左端为 2000003。分母池表有两个不同的池在部分尺度重叠，分别检查对应的 γ、α 与 c。
<table><thead><tr><th>q</th><th>X</th><th>同窗右端 B</th><th>第 33 轮下界</th><th>本轮下界</th></tr></thead><tbody><tr><td>17</td><td>287.875</td><td>575,750,289</td><td>16</td><td>17</td></tr>
<tr><td>21</td><td>382</td><td>764,000,383</td><td>20</td><td>21</td></tr>
<tr><td>22</td><td>405</td><td>810,000,405</td><td>21</td><td>22</td></tr>
<tr><td>23</td><td>430</td><td>860,000,431</td><td>22</td><td>23</td></tr>
<tr><td>28</td><td>556</td><td>1,112,000,557</td><td>27</td><td>28</td></tr>
<tr><td>30</td><td>613</td><td>1,226,000,613</td><td>29</td><td>30</td></tr>
<tr><td>37</td><td>795</td><td>1,590,000,795</td><td>36</td><td>37</td></tr>
<tr><td>38</td><td>825</td><td>1,650,000,825</td><td>37</td><td>38</td></tr>
<tr><td>40</td><td>889</td><td>1,778,000,889</td><td>38</td><td>40</td></tr>
<tr><td>43</td><td>962</td><td>1,924,000,963</td><td>42</td><td>43</td></tr>
<tr><td>45</td><td>1021</td><td>2,042,001,021</td><td>43</td><td>45</td></tr>
<tr><td>50</td><td>1191</td><td>2,382,001,191</td><td>48</td><td>50</td></tr></tbody></table><table><thead><tr><th>整数尺度 T</th><th>池截断 γ</th><th>零预算 α</th><th>门槛系数 c</th></tr></thead><tbody><tr><td>1,400–1,999</td><td>0.52</td><td>0.27</td><td>0.4003</td></tr>
<tr><td>4,000–4,999</td><td>0.48</td><td>0.25</td><td>0.3420</td></tr>
<tr><td>5,000–5,999</td><td>0.375</td><td>0.255</td><td>0.2230</td></tr>
<tr><td>13,000–19,999</td><td>0.48</td><td>0.25</td><td>0.3121</td></tr>
<tr><td>34,000–39,999</td><td>0.35</td><td>0.24</td><td>0.1832</td></tr>
<tr><td>40,000–59,999</td><td>0.35</td><td>0.24</td><td>0.1825</td></tr>
<tr><td>60,000–105,999</td><td>0.35</td><td>0.24</td><td>0.1815</td></tr>
<tr><td>100,000–119,999</td><td>0.40</td><td>0.255</td><td>0.21235</td></tr>
<tr><td>225,000–244,999</td><td>0.40</td><td>0.255</td><td>0.2085</td></tr>
<tr><td>400,000–424,999</td><td>0.38</td><td>0.254</td><td>0.1889</td></tr></tbody></table>
证书包 <code>finite-zeta-window-round34-certificates.zip</code>。

### R35　round35

统一门槛表适用于奇 A≥5。明确处理 r≥20001，其前用有限桥。分母池按实际 ϕ(d) 截断。
<table><thead><tr><th>q</th><th>X</th><th>同窗 A</th><th>同窗 B</th><th>第 34 轮下界</th><th>本轮下界</th></tr></thead><tbody><tr><td>18</td><td>310</td><td>2,000,003</td><td>620,000,311</td><td>17</td><td>18</td></tr>
<tr><td>21</td><td>381</td><td>2,000,003</td><td>762,000,381</td><td>20</td><td>21</td></tr>
<tr><td>24</td><td>452</td><td>2,000,003</td><td>904,000,453</td><td>23</td><td>24</td></tr>
<tr><td>25</td><td>478</td><td>2,000,003</td><td>956,000,479</td><td>24</td><td>25</td></tr>
<tr><td>26</td><td>501</td><td>2,000,003</td><td>1,002,000,501</td><td>25</td><td>26</td></tr>
<tr><td>27</td><td>528</td><td>2,000,003</td><td>1,056,000,529</td><td>26</td><td>27</td></tr>
<tr><td>29</td><td>580</td><td>2,000,003</td><td>1,160,000,581</td><td>28</td><td>29</td></tr>
<tr><td>31</td><td>641</td><td>2,000,003</td><td>1,282,000,641</td><td>30</td><td>31</td></tr>
<tr><td>32</td><td>665</td><td>2,000,003</td><td>1,330,000,665</td><td>31</td><td>32</td></tr>
<tr><td>33</td><td>700</td><td>2,000,003</td><td>1,400,000,701</td><td>32</td><td>33</td></tr>
<tr><td>34</td><td>723</td><td>2,000,003</td><td>1,446,000,723</td><td>33</td><td>34</td></tr>
<tr><td>35</td><td>737</td><td>2,000,003</td><td>1,474,000,737</td><td>33</td><td>35</td></tr>
<tr><td>39</td><td>850</td><td>2,000,003</td><td>1,700,000,851</td><td>38</td><td>39</td></tr>
<tr><td>41</td><td>922</td><td>2,000,003</td><td>1,844,000,923</td><td>40</td><td>41</td></tr>
<tr><td>52</td><td>1280</td><td>2,000,003</td><td>2,560,001,281</td><td>50</td><td>52</td></tr>
<tr><td>53</td><td>1300</td><td>10,000,003</td><td>13,000,001,301</td><td>50</td><td>53</td></tr>
<tr><td>55</td><td>1365</td><td>10,000,003</td><td>13,650,001,365</td><td>50</td><td>55</td></tr>
<tr><td>60</td><td>1520</td><td>10,000,003</td><td>15,200,001,521</td><td>55</td><td>60</td></tr>
<tr><td>62</td><td>1630</td><td>10,000,003</td><td>16,300,001,631</td><td>60</td><td>62</td></tr>
<tr><td>64</td><td>1655</td><td>10,000,003</td><td>16,550,001,655</td><td>60</td><td>64</td></tr></tbody></table><table><thead><tr><th>整数尺度 T</th><th>γ</th><th>α</th><th>c</th></tr></thead><tbody><tr><td>350–499</td><td>0.54</td><td>0.285</td><td>0.531</td></tr>
<tr><td>650–799</td><td>0.48</td><td>0.270</td><td>0.4375</td></tr>
<tr><td>1,290–1,499</td><td>0.45</td><td>0.285</td><td>0.334</td></tr>
<tr><td>5,150–5,999</td><td>0.375</td><td>0.255</td><td>0.2312</td></tr>
<tr><td>28,500–33,999</td><td>0.35</td><td>0.240</td><td>0.1932</td></tr>
<tr><td>78,000–99,999</td><td>0.35</td><td>0.255</td><td>0.1766</td></tr></tbody></table>
证书包 <code>finite-zeta-window-round35-certificates.zip</code>。

### R36　round36

22 项等规则采用表列端点条件。中尺度引入分母乘积联合截断，宽窗按整除类型重算有向欧拉矩。
<table><thead><tr><th>保证个数</th><th>本轮充分条件</th><th>同端点复算</th></tr></thead><tbody><tr><td>19</td><td>B≥335(A−2)</td><td>[2,000,003, 670,000,335] 的下界 18→19</td></tr>
<tr><td>23</td><td>B≥429(A−2)</td><td>[2,000,003, 858,000,429] 的下界 22→23</td></tr>
<tr><td>65</td><td>B≥1667(A−2)</td><td>[10,000,003, 16,670,001,667] 的下界 64→65</td></tr></tbody></table>
证书包 <code>finite-zeta-window-round36-certificates.zip</code>。

### R37　round37

固定窗、分母池与宽窗严格提升分别为 9、16、9 条。另有两条统一门槛见下表。
<table><thead><tr><th>至少的个数</th><th>充分右端条件</th><th>同一个有限区间的提高</th></tr></thead><tbody><tr><td>28</td><td>B≥ 552(A-2)</td><td>[2,000,003, 1,104,000,553]，27→28</td></tr>
<tr><td>30</td><td>B≥ 605(A-2)</td><td>[2,000,003, 1,210,000,605]，29→30</td></tr></tbody></table>
证书包 <code>finite-zeta-window-round37-certificates.zip</code>。

### R38　round38

38 项的 810 倍率对奇 A≥5 有效，A=3 使用已证右端 867。可变欧拉截断以不同 γ 分别重算组内预算。
<table><thead><tr><th>B 的充分条件</th><th>同端点有限闭区间</th><th>原下界 → 新下界</th></tr></thead><tbody><tr><td>B≥810(A−2)</td><td>[2,000,003, 1,620,000,811]</td><td>37 → 38</td></tr></tbody></table>
证书包 <code>finite-zeta-window-round38-certificates.zip</code>。

### R39　round39

两条统一倍率适用于奇 A≥5。四个宽窗使用素数幂条件矩，13 个分母池窗口的下界提高。
<table><thead><tr><th>保证个数</th><th>B 的充分条件</th><th>同端点旧值 → 新值</th></tr></thead><tbody><tr><td>40</td><td>B≥874(A−2)</td><td>[1,000,000,000,000,000,001, 873,999,999,999,999,999,127]，39→40</td></tr>
<tr><td>43</td><td>B≥944(A−2)</td><td>[10,000,003, 9,440,000,945]，41→43</td></tr></tbody></table>
证书包 <code>finite-zeta-window-round39-certificates.zip</code>。

### R40　round40

统一倍率适用于奇 A≥5，A=3 的补充范围见定理 1。最新两轮的固定短窗提升也已与加入 Davidson 短窗后的基准比较。
<table><thead><tr><th>保证个数</th><th>B 的充分条件</th><th>同端点旧值 → 新值</th></tr></thead><tbody><tr><td>50</td><td>B≥1171(A−2)</td><td>[10,000,003, 11,710,001,171]，45→50</td></tr>
<tr><td>22</td><td>B≥4049/10(A−2)</td><td>[10,000,003, 4,049,000,405]，21→22</td></tr></tbody></table>
证书包 <code>finite-zeta-window-round40-certificates.zip</code>。

## 附录 B　历版同端点计数

每行给出一对实际奇端点。完整表示以较早的完整组合器为基准；直接表示比较同类直接公式；对照表示早期核验表的口径。同一窗口若在不同版本或不同口径得到严格提升，各行均保留。

### R07　区间及无理值下界
<table><thead><tr><th>左端 A</th><th>右端 B</th><th>旧下界</th><th>新下界</th><th>口径</th></tr></thead><tbody><tr><td>3</td><td>29</td><td>3</td><td>4</td><td>对照</td></tr>
<tr><td>3</td><td>43</td><td>4</td><td>5</td><td>对照</td></tr>
<tr><td>3</td><td>67</td><td>5</td><td>6</td><td>对照</td></tr>
<tr><td>9</td><td>67</td><td>2</td><td>3</td><td>对照</td></tr>
<tr><td>11</td><td>65</td><td>1</td><td>2</td><td>对照</td></tr>
<tr><td>13</td><td>81</td><td>1</td><td>2</td><td>对照</td></tr>
<tr><td>103</td><td>739</td><td>1</td><td>2</td><td>对照</td></tr>
<tr><td>203</td><td>3,617</td><td>2</td><td>3</td><td>对照</td></tr></tbody></table>
### R08　区间及无理值下界
<table><thead><tr><th>左端 A</th><th>右端 B</th><th>旧下界</th><th>新下界</th><th>口径</th></tr></thead><tbody><tr><td>3</td><td>93</td><td>6</td><td>7</td><td>对照</td></tr>
<tr><td>5</td><td>93</td><td>5</td><td>6</td><td>对照</td></tr>
<tr><td>7</td><td>93</td><td>4</td><td>5</td><td>对照</td></tr>
<tr><td>9</td><td>93</td><td>3</td><td>4</td><td>对照</td></tr>
<tr><td>11</td><td>63</td><td>1</td><td>2</td><td>对照</td></tr>
<tr><td>11</td><td>93</td><td>2</td><td>3</td><td>对照</td></tr>
<tr><td>13</td><td>77</td><td>1</td><td>2</td><td>对照</td></tr>
<tr><td>103</td><td>707</td><td>1</td><td>2</td><td>对照</td></tr>
<tr><td>203</td><td>3,517</td><td>2</td><td>3</td><td>对照</td></tr></tbody></table>
### R09　区间及无理值下界
<table><thead><tr><th>左端 A</th><th>右端 B</th><th>旧下界</th><th>新下界</th><th>口径</th></tr></thead><tbody><tr><td>3</td><td>121</td><td>7</td><td>8</td><td>对照</td></tr>
<tr><td>5</td><td>121</td><td>6</td><td>7</td><td>对照</td></tr>
<tr><td>7</td><td>121</td><td>5</td><td>6</td><td>对照</td></tr>
<tr><td>23</td><td>145</td><td>1</td><td>2</td><td>对照</td></tr>
<tr><td>103</td><td>701</td><td>1</td><td>2</td><td>对照</td></tr>
<tr><td>203</td><td>3,497</td><td>2</td><td>3</td><td>对照</td></tr></tbody></table>
### R10　区间及无理值下界
<table><thead><tr><th>左端 A</th><th>右端 B</th><th>旧下界</th><th>新下界</th><th>口径</th></tr></thead><tbody><tr><td>3</td><td>139</td><td>8</td><td>9</td><td>对照</td></tr>
<tr><td>3</td><td>157</td><td>9</td><td>10</td><td>对照</td></tr>
<tr><td>3</td><td>173</td><td>10</td><td>11</td><td>对照</td></tr>
<tr><td>3</td><td>193</td><td>11</td><td>12</td><td>对照</td></tr>
<tr><td>3</td><td>215</td><td>12</td><td>13</td><td>对照</td></tr>
<tr><td>5</td><td>139</td><td>7</td><td>8</td><td>对照</td></tr>
<tr><td>7</td><td>157</td><td>7</td><td>8</td><td>对照</td></tr>
<tr><td>9</td><td>173</td><td>7</td><td>8</td><td>对照</td></tr>
<tr><td>11</td><td>193</td><td>7</td><td>8</td><td>对照</td></tr>
<tr><td>13</td><td>215</td><td>7</td><td>8</td><td>对照</td></tr>
<tr><td>17</td><td>103</td><td>1</td><td>2</td><td>对照</td></tr>
<tr><td>19</td><td>117</td><td>1</td><td>2</td><td>对照</td></tr>
<tr><td>21</td><td>131</td><td>1</td><td>2</td><td>对照</td></tr>
<tr><td>103</td><td>699</td><td>1</td><td>2</td><td>对照</td></tr>
<tr><td>203</td><td>3,487</td><td>2</td><td>3</td><td>对照</td></tr></tbody></table>
### R11　区间及无理值下界
<table><thead><tr><th>左端 A</th><th>右端 B</th><th>旧下界</th><th>新下界</th><th>口径</th></tr></thead><tbody><tr><td>1,003</td><td>29,229</td><td>3</td><td>4</td><td>对照</td></tr>
<tr><td>100,003</td><td>4,400,043</td><td>4</td><td>5</td><td>对照</td></tr></tbody></table>
### R12　区间及无理值下界
<table><thead><tr><th>左端 A</th><th>右端 B</th><th>旧下界</th><th>新下界</th><th>口径</th></tr></thead><tbody><tr><td>3</td><td>65</td><td>5</td><td>6</td><td>对照</td></tr>
<tr><td>3</td><td>213</td><td>12</td><td>13</td><td>对照</td></tr>
<tr><td>3</td><td>235</td><td>13</td><td>14</td><td>对照</td></tr>
<tr><td>9</td><td>65</td><td>2</td><td>3</td><td>对照</td></tr>
<tr><td>100,003</td><td>6,650,067</td><td>5</td><td>6</td><td>对照</td></tr>
<tr><td>100,003</td><td>9,475,095</td><td>6</td><td>7</td><td>对照</td></tr></tbody></table>
### R13　区间及无理值下界
<table><thead><tr><th>左端 A</th><th>右端 B</th><th>旧下界</th><th>新下界</th><th>口径</th></tr></thead><tbody><tr><td>3</td><td>257</td><td>14</td><td>15</td><td>对照</td></tr>
<tr><td>17</td><td>257</td><td>7</td><td>8</td><td>对照</td></tr>
<tr><td>100,003</td><td>9,325,093</td><td>6</td><td>7</td><td>对照</td></tr></tbody></table>
### R14　区间及无理值下界
<table><thead><tr><th>左端 A</th><th>右端 B</th><th>旧下界</th><th>新下界</th><th>口径</th></tr></thead><tbody><tr><td>3</td><td>117</td><td>7</td><td>8</td><td>对照</td></tr>
<tr><td>3</td><td>119</td><td>7</td><td>8</td><td>对照</td></tr>
<tr><td>3</td><td>283</td><td>15</td><td>16</td><td>对照</td></tr>
<tr><td>5</td><td>117</td><td>6</td><td>7</td><td>对照</td></tr>
<tr><td>7</td><td>117</td><td>5</td><td>6</td><td>对照</td></tr>
<tr><td>9</td><td>117</td><td>4</td><td>5</td><td>对照</td></tr>
<tr><td>17</td><td>283</td><td>8</td><td>9</td><td>对照</td></tr>
<tr><td>100,003</td><td>6,587,565</td><td>5</td><td>6</td><td>对照</td></tr>
<tr><td>100,003</td><td>9,300,093</td><td>6</td><td>7</td><td>对照</td></tr>
<tr><td>100,003</td><td>12,100,121</td><td>7</td><td>8</td><td>对照</td></tr>
<tr><td>100,003</td><td>13,800,139</td><td>8</td><td>9</td><td>对照</td></tr>
<tr><td>100,003</td><td>15,700,157</td><td>9</td><td>10</td><td>对照</td></tr>
<tr><td>100,003</td><td>17,500,175</td><td>10</td><td>11</td><td>对照</td></tr>
<tr><td>100,003</td><td>19,300,193</td><td>11</td><td>12</td><td>对照</td></tr>
<tr><td>100,003</td><td>21,500,215</td><td>12</td><td>13</td><td>对照</td></tr>
<tr><td>100,003</td><td>23,500,235</td><td>13</td><td>14</td><td>对照</td></tr>
<tr><td>100,003</td><td>25,600,257</td><td>14</td><td>15</td><td>对照</td></tr>
<tr><td>100,003</td><td>28,200,283</td><td>15</td><td>16</td><td>对照</td></tr></tbody></table>
### R15　区间及无理值下界
<table><thead><tr><th>左端 A</th><th>右端 B</th><th>旧下界</th><th>新下界</th><th>口径</th></tr></thead><tbody><tr><td>3</td><td>41</td><td>4</td><td>5</td><td>对照</td></tr>
<tr><td>3</td><td>115</td><td>7</td><td>8</td><td>对照</td></tr>
<tr><td>3</td><td>137</td><td>8</td><td>9</td><td>对照</td></tr>
<tr><td>3</td><td>249</td><td>14</td><td>15</td><td>对照</td></tr>
<tr><td>3</td><td>293</td><td>16</td><td>17</td><td>对照</td></tr>
<tr><td>3</td><td>317</td><td>17</td><td>18</td><td>对照</td></tr>
<tr><td>3</td><td>511</td><td>25</td><td>26</td><td>对照</td></tr>
<tr><td>5</td><td>41</td><td>3</td><td>4</td><td>对照</td></tr>
<tr><td>5</td><td>115</td><td>6</td><td>7</td><td>对照</td></tr>
<tr><td>17</td><td>249</td><td>7</td><td>8</td><td>对照</td></tr>
<tr><td>17</td><td>293</td><td>9</td><td>10</td><td>对照</td></tr>
<tr><td>17</td><td>317</td><td>10</td><td>11</td><td>对照</td></tr>
<tr><td>100,003</td><td>4,275,041</td><td>4</td><td>5</td><td>对照</td></tr>
<tr><td>100,003</td><td>4,287,543</td><td>4</td><td>5</td><td>对照</td></tr>
<tr><td>1,000,000,003</td><td>118,000,000,119</td><td>7</td><td>8</td><td>对照</td></tr>
<tr><td>1,000,000,003</td><td>136,000,000,137</td><td>8</td><td>9</td><td>对照</td></tr>
<tr><td>1,000,000,003</td><td>249,000,000,249</td><td>14</td><td>15</td><td>对照</td></tr>
<tr><td>1,000,000,003</td><td>294,000,000,295</td><td>16</td><td>17</td><td>对照</td></tr>
<tr><td>1,000,000,003</td><td>319,000,000,319</td><td>17</td><td>18</td><td>对照</td></tr>
<tr><td>1,000,000,003</td><td>510,000,000,511</td><td>25</td><td>26</td><td>对照</td></tr>
<tr><td>1,000,000,003</td><td>770,000,000,771</td><td>34</td><td>36</td><td>对照</td></tr>
<tr><td>1,000,000,003</td><td>970,000,000,971</td><td>41</td><td>43</td><td>对照</td></tr>
<tr><td>1,000,000,003</td><td>1,050,000,001,051</td><td>43</td><td>45</td><td>对照</td></tr>
<tr><td>1,000,000,003</td><td>1,200,000,001,201</td><td>48</td><td>50</td><td>对照</td></tr></tbody></table>
### R16　区间及无理值下界
<table><thead><tr><th>左端 A</th><th>右端 B</th><th>旧下界</th><th>新下界</th><th>口径</th></tr></thead><tbody><tr><td>3</td><td>2,779</td><td>70</td><td>71</td><td>对照</td></tr>
<tr><td>3</td><td>164,009</td><td>1,376</td><td>1,453</td><td>对照</td></tr>
<tr><td>3</td><td>449,193</td><td>2,769</td><td>2,926</td><td>对照</td></tr>
<tr><td>3</td><td>2,100,001</td><td>7,486</td><td>7,734</td><td>对照</td></tr>
<tr><td>3</td><td>2,100,000,001</td><td>763,812</td><td>769,161</td><td>对照</td></tr>
<tr><td>17</td><td>437,291</td><td>2,717</td><td>2,862</td><td>对照</td></tr>
<tr><td>17</td><td>2,100,001</td><td>7,479</td><td>7,727</td><td>对照</td></tr>
<tr><td>1,000,000,003</td><td>345,000,000,345</td><td>18</td><td>19</td><td>对照</td></tr>
<tr><td>1,000,000,003</td><td>358,000,000,359</td><td>19</td><td>20</td><td>对照</td></tr>
<tr><td>1,000,000,003</td><td>390,000,000,391</td><td>20</td><td>21</td><td>对照</td></tr>
<tr><td>1,000,000,003</td><td>412,000,000,413</td><td>21</td><td>22</td><td>对照</td></tr>
<tr><td>1,000,000,003</td><td>560,000,000,561</td><td>27</td><td>28</td><td>对照</td></tr>
<tr><td>1,000,000,003</td><td>1,670,000,001,671</td><td>60</td><td>65</td><td>对照</td></tr>
<tr><td>1,000,000,003</td><td>1,855,000,001,855</td><td>65</td><td>70</td><td>对照</td></tr></tbody></table>
### R17　区间及无理值下界
<table><thead><tr><th>左端 A</th><th>右端 B</th><th>旧下界</th><th>新下界</th><th>口径</th></tr></thead><tbody><tr><td>3</td><td>113</td><td>7</td><td>8</td><td>对照</td></tr>
<tr><td>3</td><td>135</td><td>8</td><td>9</td><td>对照</td></tr>
<tr><td>3</td><td>155</td><td>9</td><td>10</td><td>对照</td></tr>
<tr><td>3</td><td>315</td><td>17</td><td>18</td><td>对照</td></tr>
<tr><td>3</td><td>2,100,000,001</td><td>769,161</td><td>776,836</td><td>对照</td></tr>
<tr><td>11</td><td>61</td><td>1</td><td>2</td><td>对照</td></tr>
<tr><td>13</td><td>75</td><td>1</td><td>2</td><td>对照</td></tr>
<tr><td>15</td><td>89</td><td>1</td><td>2</td><td>对照</td></tr>
<tr><td>1,000,000,003</td><td>134,000,000,135</td><td>8</td><td>9</td><td>对照</td></tr>
<tr><td>1,000,000,003</td><td>155,000,000,155</td><td>9</td><td>10</td><td>对照</td></tr>
<tr><td>1,000,000,003</td><td>315,000,000,315</td><td>17</td><td>18</td><td>对照</td></tr>
<tr><td>1,000,000,003</td><td>2,220,000,002,221</td><td>70</td><td>71</td><td>对照</td></tr>
<tr><td>1,000,000,003</td><td>3,550,000,003,551</td><td>95</td><td>100</td><td>对照</td></tr>
<tr><td>1,000,000,003</td><td>6,230,000,006,231</td><td>139</td><td>150</td><td>对照</td></tr>
<tr><td>1,000,000,003</td><td>12,500,000,012,501</td><td>231</td><td>250</td><td>对照</td></tr>
<tr><td>1,000,000,003</td><td>20,000,000,020,001</td><td>340</td><td>350</td><td>对照</td></tr>
<tr><td>1,000,000,003</td><td>38,000,000,038,001</td><td>509</td><td>550</td><td>对照</td></tr></tbody></table>
### R18　区间及无理值下界
<table><thead><tr><th>左端 A</th><th>右端 B</th><th>旧下界</th><th>新下界</th><th>口径</th></tr></thead><tbody><tr><td>3</td><td>2,100,000,001</td><td>776,836</td><td>793,853</td><td>对照</td></tr>
<tr><td>3</td><td>1,000,000,000,001</td><td>44,143,507</td><td>45,651,551</td><td>对照</td></tr>
<tr><td>29</td><td>185</td><td>1</td><td>2</td><td>对照</td></tr>
<tr><td>31</td><td>199</td><td>1</td><td>2</td><td>对照</td></tr>
<tr><td>33</td><td>213</td><td>1</td><td>2</td><td>对照</td></tr>
<tr><td>100,003</td><td>692,007</td><td>1</td><td>2</td><td>对照</td></tr>
<tr><td>100,003</td><td>692,505</td><td>1</td><td>2</td><td>对照</td></tr>
<tr><td>100,005</td><td>1,735,051</td><td>2</td><td>3</td><td>对照</td></tr>
<tr><td>1,000,000,000,000,000,003</td><td>115,000,000,000,000,000,115</td><td>7</td><td>8</td><td>对照</td></tr>
<tr><td>1,000,000,000,000,000,003</td><td>11,500,000,000,000,000,011,501</td><td>231</td><td>250</td><td>对照</td></tr>
<tr><td>1,000,000,000,000,000,003</td><td>34,800,000,000,000,000,034,801</td><td>479</td><td>550</td><td>对照</td></tr>
<tr><td>1,000,000,000,000,000,003</td><td>55,500,000,000,000,000,055,501</td><td>685</td><td>750</td><td>对照</td></tr>
<tr><td>1,000,000,000,000,000,003</td><td>86,000,000,000,000,000,086,001</td><td>928</td><td>1,000</td><td>对照</td></tr>
<tr><td>1,000,000,000,000,000,003</td><td>155,000,000,000,000,000,155,001</td><td>1,376</td><td>1,500</td><td>对照</td></tr>
<tr><td>1,000,000,000,000,000,003</td><td>247,000,000,000,000,000,247,001</td><td>1,919</td><td>2,000</td><td>对照</td></tr>
<tr><td>1,000,000,000,000,000,003</td><td>2,800,000,000,000,000,002,800,001</td><td>9,497</td><td>10,000</td><td>对照</td></tr></tbody></table>
### R19　区间及无理值下界
<table><thead><tr><th>左端 A</th><th>右端 B</th><th>旧下界</th><th>新下界</th><th>口径</th></tr></thead><tbody><tr><td>3</td><td>200,001</td><td>1,660</td><td>1,744</td><td>对照</td></tr>
<tr><td>3</td><td>1,000,001</td><td>5,003</td><td>5,201</td><td>对照</td></tr>
<tr><td>3</td><td>5,000,001</td><td>13,924</td><td>15,155</td><td>对照</td></tr>
<tr><td>3</td><td>20,000,001</td><td>34,411</td><td>37,983</td><td>对照</td></tr>
<tr><td>3</td><td>100,000,001</td><td>100,000</td><td>104,042</td><td>对照</td></tr>
<tr><td>9</td><td>19</td><td>0</td><td>1</td><td>对照</td></tr>
<tr><td>23</td><td>143</td><td>1</td><td>2</td><td>对照</td></tr>
<tr><td>25</td><td>157</td><td>1</td><td>2</td><td>对照</td></tr>
<tr><td>25</td><td>20,000,001</td><td>34,400</td><td>37,972</td><td>对照</td></tr>
<tr><td>27</td><td>171</td><td>1</td><td>2</td><td>对照</td></tr>
<tr><td>81</td><td>545</td><td>1</td><td>2</td><td>对照</td></tr>
<tr><td>103</td><td>697</td><td>1</td><td>2</td><td>对照</td></tr>
<tr><td>105</td><td>711</td><td>1</td><td>2</td><td>对照</td></tr>
<tr><td>107</td><td>725</td><td>1</td><td>2</td><td>对照</td></tr>
<tr><td>100,003</td><td>691,007</td><td>1</td><td>2</td><td>对照</td></tr>
<tr><td>100,003</td><td>4,269,979</td><td>4</td><td>5</td><td>对照</td></tr>
<tr><td>100,003</td><td>6,587,551</td><td>5</td><td>6</td><td>对照</td></tr>
<tr><td>100,003</td><td>9,299,981</td><td>6</td><td>7</td><td>对照</td></tr></tbody></table>
### R20　区间及无理值下界
<table><thead><tr><th>左端 A</th><th>右端 B</th><th>旧下界</th><th>新下界</th><th>口径</th></tr></thead><tbody><tr><td>3</td><td>1,000,000,000,001</td><td>45,651,551</td><td>46,621,711</td><td>完整</td></tr>
<tr><td>3</td><td>10,000,000,000,001</td><td>204,333,893</td><td>215,015,216</td><td>直接</td></tr>
<tr><td>7</td><td>1,000,000,000,001</td><td>45,651,549</td><td>46,621,709</td><td>完整</td></tr>
<tr><td>7</td><td>1,000,000,000,001</td><td>15,816,940</td><td>16,356,849</td><td>直接</td></tr>
<tr><td>25</td><td>1,000,000,000,001</td><td>45,651,540</td><td>46,621,700</td><td>完整</td></tr>
<tr><td>25</td><td>1,000,000,000,001</td><td>5,809,629</td><td>5,993,754</td><td>直接</td></tr>
<tr><td>47</td><td>309</td><td>1</td><td>2</td><td>完整</td></tr>
<tr><td>49</td><td>323</td><td>1</td><td>2</td><td>完整</td></tr>
<tr><td>51</td><td>337</td><td>1</td><td>2</td><td>完整</td></tr>
<tr><td>53</td><td>351</td><td>1</td><td>2</td><td>完整</td></tr>
<tr><td>55</td><td>365</td><td>1</td><td>2</td><td>完整</td></tr>
<tr><td>99</td><td>10,000,000,000,001</td><td>10,307,211</td><td>10,515,100</td><td>直接</td></tr>
<tr><td>2,003</td><td>34,657</td><td>2</td><td>3</td><td>完整</td></tr>
<tr><td>100,003</td><td>2,919,007</td><td>3</td><td>4</td><td>完整</td></tr>
<tr><td>1,000,000,000,000,000,000,000,000,000,001</td><td>1,000,000,000,000,000,000,000,000,000,000,000,000,000,001</td><td>45,651,551</td><td>46,621,711</td><td>直接</td></tr></tbody></table>
### R21　区间及无理值下界
<table><thead><tr><th>左端 A</th><th>右端 B</th><th>旧下界</th><th>新下界</th><th>口径</th></tr></thead><tbody><tr><td>3</td><td>40,000,001</td><td>57,538</td><td>58,866</td><td>完整</td></tr>
<tr><td>3</td><td>120,000,001</td><td>117,492</td><td>124,473</td><td>完整</td></tr>
<tr><td>3</td><td>1,000,000,001</td><td>466,842</td><td>512,737</td><td>完整</td></tr>
<tr><td>3</td><td>1,000,000,000,001</td><td>46,621,711</td><td>47,855,514</td><td>完整</td></tr>
<tr><td>3</td><td>10,000,000,000,001</td><td>215,015,216</td><td>218,102,477</td><td>完整</td></tr>
<tr><td>7</td><td>1,000,000,000,001</td><td>46,621,709</td><td>47,855,512</td><td>完整</td></tr>
<tr><td>25</td><td>2,760,000,023</td><td>117,492</td><td>124,473</td><td>直接</td></tr>
<tr><td>99</td><td>10,000,000,000,001</td><td>10,515,100</td><td>10,793,548</td><td>直接</td></tr>
<tr><td>113</td><td>765</td><td>1</td><td>2</td><td>完整</td></tr>
<tr><td>2,007</td><td>34,725</td><td>2</td><td>3</td><td>完整</td></tr>
<tr><td>100,003</td><td>690,007</td><td>1</td><td>2</td><td>完整</td></tr>
<tr><td>100,003</td><td>9,298,929</td><td>6</td><td>7</td><td>完整</td></tr>
<tr><td>100,003</td><td>11,475,115</td><td>7</td><td>8</td><td>完整</td></tr>
<tr><td>100,000,000,000,000,000,001</td><td>100,000,000,000,000,000,000,000,000,001</td><td>466,842</td><td>512,737</td><td>直接</td></tr>
<tr><td>1,000,000,000,000,000,000,000,000,000,001</td><td>1,000,000,000,000,000,000,000,000,000,000,000,000,000,001</td><td>46,621,711</td><td>47,855,514</td><td>直接</td></tr></tbody></table>
### R22　区间及无理值下界
<table><thead><tr><th>左端 A</th><th>右端 B</th><th>旧下界</th><th>新下界</th><th>口径</th></tr></thead><tbody><tr><td>3</td><td>111,753</td><td>1,131</td><td>1,166</td><td>完整</td></tr>
<tr><td>3</td><td>1,178,663</td><td>5,735</td><td>5,826</td><td>完整</td></tr>
<tr><td>3</td><td>10,000,001</td><td>23,563</td><td>24,234</td><td>完整</td></tr>
<tr><td>3</td><td>40,000,001</td><td>58,866</td><td>61,401</td><td>完整</td></tr>
<tr><td>7</td><td>1,000,000,000,001</td><td>47,855,512</td><td>48,802,186</td><td>完整</td></tr>
<tr><td>7</td><td>1,000,000,000,001</td><td>16,790,073</td><td>17,032,349</td><td>直接</td></tr>
<tr><td>7</td><td>10,000,000,000,001</td><td>76,385,140</td><td>77,323,462</td><td>直接</td></tr>
<tr><td>89</td><td>599</td><td>1</td><td>2</td><td>完整</td></tr>
<tr><td>99</td><td>10,000,000,000,001</td><td>10,793,548</td><td>11,040,397</td><td>直接</td></tr>
<tr><td>111</td><td>751</td><td>1</td><td>2</td><td>完整</td></tr>
<tr><td>345</td><td>2,365</td><td>1</td><td>2</td><td>完整</td></tr>
<tr><td>100,003</td><td>4,264,979</td><td>4</td><td>5</td><td>完整</td></tr>
<tr><td>100,003</td><td>6,580,035</td><td>5</td><td>6</td><td>完整</td></tr>
<tr><td>100,000,000,000,000,000,001</td><td>4,000,000,000,000,000,000,000,000,001</td><td>58,866</td><td>61,401</td><td>直接</td></tr>
<tr><td>1,000,000,000,000,000,000,000,000,000,001</td><td>1,000,000,000,000,000,000,000,000,000,000,000,000,000,001</td><td>47,855,514</td><td>48,802,188</td><td>直接</td></tr>
<tr><td>1,000,000,000,000,000,000,000,000,000,000,000,000,000,000,001</td><td>100,000,000,000,000,000,000,000,000,000,000,000,000,000,000,000,000,000,000,001</td><td>990,118,362</td><td>1,005,395,430</td><td>直接</td></tr></tbody></table>
### R23　区间及无理值下界
<table><thead><tr><th>左端 A</th><th>右端 B</th><th>旧下界</th><th>新下界</th><th>口径</th></tr></thead><tbody><tr><td>3</td><td>131</td><td>8</td><td>9</td><td>完整</td></tr>
<tr><td>3</td><td>149</td><td>9</td><td>10</td><td>完整</td></tr>
<tr><td>3</td><td>165</td><td>10</td><td>11</td><td>完整</td></tr>
<tr><td>3</td><td>291</td><td>16</td><td>17</td><td>完整</td></tr>
<tr><td>3</td><td>23,851</td><td>396</td><td>410</td><td>完整</td></tr>
<tr><td>3</td><td>39,315</td><td>552</td><td>584</td><td>完整</td></tr>
<tr><td>3</td><td>104,907</td><td>1,100</td><td>1,166</td><td>完整</td></tr>
<tr><td>3</td><td>1,115,683</td><td>5,592</td><td>5,826</td><td>完整</td></tr>
<tr><td>5</td><td>149</td><td>8</td><td>9</td><td>完整</td></tr>
<tr><td>5</td><td>165</td><td>9</td><td>10</td><td>完整</td></tr>
<tr><td>5</td><td>291</td><td>15</td><td>16</td><td>完整</td></tr>
<tr><td>7</td><td>165</td><td>8</td><td>9</td><td>完整</td></tr>
<tr><td>7</td><td>5,000,000,001</td><td>512,737</td><td>534,188</td><td>直接</td></tr>
<tr><td>7</td><td>10,000,000,001</td><td>800,991</td><td>847,038</td><td>直接</td></tr>
<tr><td>7</td><td>100,000,000,001</td><td>3,693,158</td><td>3,834,089</td><td>直接</td></tr>
<tr><td>7</td><td>1,000,000,000,001</td><td>48,802,186</td><td>50,025,126</td><td>完整</td></tr>
<tr><td>7</td><td>1,000,000,000,001</td><td>17,032,349</td><td>17,326,623</td><td>直接</td></tr>
<tr><td>7</td><td>10,000,000,000,001</td><td>77,323,462</td><td>78,709,477</td><td>直接</td></tr>
<tr><td>43</td><td>281</td><td>1</td><td>2</td><td>完整</td></tr>
<tr><td>45</td><td>295</td><td>1</td><td>2</td><td>完整</td></tr>
<tr><td>99</td><td>100,000,000,001</td><td>523,239</td><td>544,794</td><td>直接</td></tr>
<tr><td>99</td><td>10,000,000,000,001</td><td>11,040,397</td><td>11,231,553</td><td>直接</td></tr>
<tr><td>100,003</td><td>13,300,133</td><td>8</td><td>9</td><td>完整</td></tr>
<tr><td>100,000,000,000,000,000,001</td><td>10,490,699,999,999,999,999,895,093</td><td>1,081</td><td>1,166</td><td>直接</td></tr>
<tr><td>1,000,000,000,000,000,000,000,000,000,001</td><td>1,000,000,000,000,000,000,000,000,000,000,000,000,000,001</td><td>48,802,188</td><td>50,025,128</td><td>直接</td></tr>
<tr><td>1,000,000,000,000,000,000,000,000,000,000,000,000,000,000,001</td><td>100,000,000,000,000,000,000,000,000,000,000,000,000,000,000,000,000,000,000,001</td><td>1,005,395,430</td><td>1,025,152,839</td><td>直接</td></tr></tbody></table>
### R24　区间及无理值下界
<table><thead><tr><th>左端 A</th><th>右端 B</th><th>旧下界</th><th>新下界</th><th>口径</th></tr></thead><tbody><tr><td>3</td><td>10,883</td><td>231</td><td>234</td><td>完整</td></tr>
<tr><td>3</td><td>13,705</td><td>257</td><td>281</td><td>完整</td></tr>
<tr><td>3</td><td>15,795</td><td>279</td><td>315</td><td>完整</td></tr>
<tr><td>3</td><td>18,483</td><td>313</td><td>352</td><td>完整</td></tr>
<tr><td>3</td><td>19,943</td><td>328</td><td>372</td><td>完整</td></tr>
<tr><td>3</td><td>33,603</td><td>497</td><td>542</td><td>完整</td></tr>
<tr><td>3</td><td>51,831</td><td>689</td><td>735</td><td>完整</td></tr>
<tr><td>3</td><td>80,000,001</td><td>91,762</td><td>100,011</td><td>完整</td></tr>
<tr><td>3</td><td>200,000,001</td><td>171,875</td><td>184,157</td><td>完整</td></tr>
<tr><td>3</td><td>500,000,001</td><td>317,040</td><td>339,305</td><td>完整</td></tr>
<tr><td>3</td><td>700,000,001</td><td>396,813</td><td>424,515</td><td>完整</td></tr>
<tr><td>63</td><td>419</td><td>1</td><td>2</td><td>完整</td></tr>
<tr><td>65</td><td>433</td><td>1</td><td>2</td><td>完整</td></tr>
<tr><td>67</td><td>447</td><td>1</td><td>2</td><td>完整</td></tr>
<tr><td>87</td><td>585</td><td>1</td><td>2</td><td>完整</td></tr>
<tr><td>107</td><td>723</td><td>1</td><td>2</td><td>完整</td></tr>
<tr><td>127</td><td>861</td><td>1</td><td>2</td><td>完整</td></tr>
<tr><td>147</td><td>999</td><td>1</td><td>2</td><td>完整</td></tr>
<tr><td>167</td><td>1,137</td><td>1</td><td>2</td><td>完整</td></tr>
<tr><td>187</td><td>1,275</td><td>1</td><td>2</td><td>完整</td></tr>
<tr><td>207</td><td>1,413</td><td>1</td><td>2</td><td>完整</td></tr>
<tr><td>100,003</td><td>15,100,151</td><td>9</td><td>10</td><td>完整</td></tr>
<tr><td>100,003</td><td>16,700,167</td><td>10</td><td>11</td><td>完整</td></tr>
<tr><td>100,003</td><td>28,800,289</td><td>16</td><td>486</td><td>完整</td></tr>
<tr><td>1,000,003</td><td>288,000,289</td><td>16</td><td>17</td><td>完整</td></tr>
<tr><td>100,000,000,000,000,000,001</td><td>1,994,299,999,999,999,999,980,057</td><td>328</td><td>372</td><td>直接</td></tr>
<tr><td>100,000,000,000,000,000,001</td><td>10,000,000,099,999,999,999,899,999,999</td><td>106,498</td><td>115,660</td><td>直接</td></tr>
<tr><td>100,000,000,000,000,000,001</td><td>50,000,000,099,999,999,999,499,999,999</td><td>317,040</td><td>339,305</td><td>直接</td></tr>
<tr><td>10,000,000,000,000,000,000,000,001</td><td>799,999,999,999,999,999,999,999,920,000,001</td><td>91,762</td><td>100,011</td><td>直接</td></tr></tbody></table>
### R25　区间及无理值下界
<table><thead><tr><th>左端 A</th><th>右端 B</th><th>旧下界</th><th>新下界</th><th>口径</th></tr></thead><tbody><tr><td>3</td><td>94,739</td><td>1,046</td><td>1,089</td><td>完整</td></tr>
<tr><td>3</td><td>170,823</td><td>1,570</td><td>1,640</td><td>完整</td></tr>
<tr><td>3</td><td>364,323</td><td>2,681</td><td>2,727</td><td>完整</td></tr>
<tr><td>3</td><td>727,379</td><td>4,293</td><td>4,361</td><td>完整</td></tr>
<tr><td>3</td><td>1,314,303</td><td>6,395</td><td>6,542</td><td>完整</td></tr>
<tr><td>3</td><td>2,845,483</td><td>10,720</td><td>10,903</td><td>完整</td></tr>
<tr><td>3</td><td>7,902,243</td><td>21,048</td><td>21,810</td><td>完整</td></tr>
<tr><td>3</td><td>16,500,317</td><td>34,310</td><td>35,433</td><td>完整</td></tr>
<tr><td>3</td><td>32,142,181</td><td>54,226</td><td>54,516</td><td>完整</td></tr>
<tr><td>3</td><td>673,000,001</td><td>413,778</td><td>414,524</td><td>完整</td></tr>
<tr><td>3</td><td>22,050,000,001</td><td>4,085,940</td><td>4,101,994</td><td>完整</td></tr>
<tr><td>3</td><td>700,000,000,001</td><td>39,319,223</td><td>39,360,251</td><td>完整</td></tr>
<tr><td>5,003</td><td>34,499</td><td>1</td><td>2</td><td>完整</td></tr>
<tr><td>5,005</td><td>34,513</td><td>1</td><td>2</td><td>完整</td></tr>
<tr><td>5,011</td><td>34,555</td><td>1</td><td>2</td><td>完整</td></tr>
<tr><td>5,021</td><td>34,625</td><td>1</td><td>2</td><td>完整</td></tr>
<tr><td>1,000,003</td><td>187,000,187</td><td>11</td><td>12</td><td>完整</td></tr>
<tr><td>1,000,003</td><td>207,000,207</td><td>12</td><td>13</td><td>完整</td></tr>
<tr><td>1,000,003</td><td>227,000,227</td><td>13</td><td>14</td><td>完整</td></tr>
<tr><td>1,000,003</td><td>275,000,275</td><td>15</td><td>16</td><td>完整</td></tr>
<tr><td>1,000,003</td><td>311,000,311</td><td>17</td><td>18</td><td>完整</td></tr>
<tr><td>1,000,000,000,000,000,000,001</td><td>170,822,999,999,999,999,999,829,177</td><td>1,570</td><td>1,640</td><td>直接</td></tr>
<tr><td>1,000,000,000,000,000,000,001</td><td>16,500,316,999,999,999,999,983,499,683</td><td>34,310</td><td>35,433</td><td>直接</td></tr>
<tr><td>10,000,000,000,000,000,000,000,001</td><td>220,500,000,009,999,999,999,999,977,949,999,999</td><td>4,085,940</td><td>4,101,994</td><td>直接</td></tr></tbody></table>
### R26　区间及无理值下界
<table><thead><tr><th>左端 A</th><th>右端 B</th><th>旧下界</th><th>新下界</th><th>口径</th></tr></thead><tbody><tr><td>3</td><td>23,435,003</td><td>44,418</td><td>45,172</td><td>完整</td></tr>
<tr><td>3</td><td>42,548,403</td><td>65,058</td><td>67,012</td><td>完整</td></tr>
<tr><td>3</td><td>79,843,053</td><td>99,901</td><td>101,647</td><td>完整</td></tr>
<tr><td>3</td><td>137,430,803</td><td>144,249</td><td>145,192</td><td>完整</td></tr>
<tr><td>3</td><td>667,000,001</td><td>411,342</td><td>411,994</td><td>完整</td></tr>
<tr><td>3</td><td>4,000,000,001</td><td>1,330,119</td><td>1,337,392</td><td>完整</td></tr>
<tr><td>3</td><td>1,000,000,000,001</td><td>50,025,128</td><td>50,073,016</td><td>完整</td></tr>
<tr><td>3</td><td>50,000,000,000,001</td><td>650,007,132</td><td>652,836,123</td><td>完整</td></tr>
<tr><td>3,003</td><td>20,699</td><td>1</td><td>2</td><td>完整</td></tr>
<tr><td>3,503</td><td>24,149</td><td>1</td><td>2</td><td>完整</td></tr>
<tr><td>5,003</td><td>34,495</td><td>1</td><td>2</td><td>完整</td></tr>
<tr><td>6,003</td><td>41,395</td><td>1</td><td>2</td><td>完整</td></tr>
<tr><td>1,000,003</td><td>245,000,245</td><td>14</td><td>15</td><td>完整</td></tr>
<tr><td>1,000,003</td><td>339,000,339</td><td>18</td><td>19</td><td>完整</td></tr>
<tr><td>1,000,000,000,000,000,000,001</td><td>42,548,402,999,999,999,999,957,451,597</td><td>65,058</td><td>67,012</td><td>直接</td></tr>
<tr><td>10,000,000,000,000,000,000,000,001</td><td>9,999,999,999,999,999,999,999,999,000,000,000,001</td><td>50,025,128</td><td>50,073,016</td><td>直接</td></tr></tbody></table>
### R27　区间及无理值下界
<table><thead><tr><th>左端 A</th><th>右端 B</th><th>旧下界</th><th>新下界</th><th>口径</th></tr></thead><tbody><tr><td>3</td><td>174,720,003</td><td>169,575</td><td>170,630</td><td>完整</td></tr>
<tr><td>3</td><td>263,723,253</td><td>222,472</td><td>223,951</td><td>完整</td></tr>
<tr><td>3</td><td>408,975,003</td><td>297,556</td><td>298,605</td><td>完整</td></tr>
<tr><td>3</td><td>544,918,003</td><td>358,925</td><td>362,589</td><td>完整</td></tr>
<tr><td>3</td><td>2,200,000,001</td><td>901,382</td><td>902,994</td><td>完整</td></tr>
<tr><td>3</td><td>10,000,000,001</td><td>2,435,299</td><td>2,438,361</td><td>完整</td></tr>
<tr><td>3</td><td>200,000,000,001</td><td>17,345,175</td><td>17,406,217</td><td>完整</td></tr>
<tr><td>3</td><td>5,000,000,000,001</td><td>143,673,183</td><td>143,951,655</td><td>完整</td></tr>
<tr><td>9,003</td><td>62,087</td><td>1</td><td>2</td><td>完整</td></tr>
<tr><td>10,003</td><td>68,991</td><td>1</td><td>2</td><td>完整</td></tr>
<tr><td>20,003</td><td>137,975</td><td>1</td><td>2</td><td>完整</td></tr>
<tr><td>100,003</td><td>689,847</td><td>1</td><td>2</td><td>完整</td></tr>
<tr><td>1,000,003</td><td>353,000,353</td><td>19</td><td>20</td><td>完整</td></tr>
<tr><td>1,000,003</td><td>385,000,385</td><td>20</td><td>21</td><td>完整</td></tr>
<tr><td>1,000,003</td><td>407,000,407</td><td>21</td><td>22</td><td>完整</td></tr>
<tr><td>1,000,003</td><td>447,000,447</td><td>22</td><td>23</td><td>完整</td></tr>
<tr><td>1,000,000,000,000,000,000,001</td><td>174,720,002,999,999,999,999,825,279,997</td><td>169,575</td><td>170,630</td><td>直接</td></tr>
<tr><td>10,000,000,000,000,000,000,000,001</td><td>1,999,999,999,999,999,999,999,999,800,000,000,001</td><td>17,345,175</td><td>17,406,217</td><td>直接</td></tr></tbody></table>
### R28　区间及无理值下界
<table><thead><tr><th>左端 A</th><th>右端 B</th><th>旧下界</th><th>新下界</th><th>口径</th></tr></thead><tbody><tr><td>3</td><td>3,450,000,001</td><td>1,209,762</td><td>1,212,992</td><td>完整</td></tr>
<tr><td>3</td><td>21,300,000,001</td><td>3,998,731</td><td>4,009,482</td><td>完整</td></tr>
<tr><td>3</td><td>705,000,000,001</td><td>39,704,678</td><td>39,801,385</td><td>完整</td></tr>
<tr><td>3</td><td>23,500,000,000,001</td><td>397,499,266</td><td>398,102,164</td><td>完整</td></tr>
<tr><td>1,253</td><td>8,629</td><td>1</td><td>2</td><td>完整</td></tr>
<tr><td>2,503</td><td>17,251</td><td>1</td><td>2</td><td>完整</td></tr>
<tr><td>8,003</td><td>55,189</td><td>1</td><td>2</td><td>完整</td></tr>
<tr><td>100,003</td><td>689,801</td><td>1</td><td>2</td><td>完整</td></tr>
<tr><td>2,000,003</td><td>922,000,461</td><td>23</td><td>24</td><td>完整</td></tr>
<tr><td>2,000,003</td><td>974,000,487</td><td>24</td><td>25</td><td>完整</td></tr>
<tr><td>2,000,003</td><td>1,018,000,509</td><td>25</td><td>26</td><td>完整</td></tr>
<tr><td>2,000,003</td><td>1,118,000,559</td><td>27</td><td>28</td><td>完整</td></tr></tbody></table>
### R29　区间及无理值下界
<table><thead><tr><th>左端 A</th><th>右端 B</th><th>旧下界</th><th>新下界</th><th>口径</th></tr></thead><tbody><tr><td>3</td><td>3,450,000,001</td><td>1,212,992</td><td>1,215,682</td><td>完整</td></tr>
<tr><td>3</td><td>21,300,000,001</td><td>4,009,482</td><td>4,015,457</td><td>完整</td></tr>
<tr><td>3</td><td>705,000,000,001</td><td>39,801,385</td><td>39,844,420</td><td>完整</td></tr>
<tr><td>3</td><td>23,500,000,000,001</td><td>398,102,164</td><td>398,432,557</td><td>完整</td></tr>
<tr><td>453</td><td>3,109</td><td>1</td><td>2</td><td>完整</td></tr>
<tr><td>1,121</td><td>7,717</td><td>1</td><td>2</td><td>完整</td></tr>
<tr><td>6,003</td><td>103,919</td><td>2</td><td>3</td><td>完整</td></tr>
<tr><td>100,003</td><td>689,797</td><td>1</td><td>2</td><td>完整</td></tr>
<tr><td>2,000,003</td><td>1,082,000,541</td><td>26</td><td>27</td><td>完整</td></tr>
<tr><td>2,000,003</td><td>1,190,000,595</td><td>28</td><td>29</td><td>完整</td></tr>
<tr><td>2,000,003</td><td>1,246,000,623</td><td>29</td><td>30</td><td>完整</td></tr>
<tr><td>2,000,003</td><td>1,422,000,711</td><td>32</td><td>33</td><td>完整</td></tr>
<tr><td>10,000,000,000,000,000,000,000,001</td><td>34,499,999,999,999,999,999,999,996,550,000,001</td><td>1,212,992</td><td>1,215,682</td><td>完整</td></tr></tbody></table>
### R30　区间及无理值下界
<table><thead><tr><th>左端 A</th><th>右端 B</th><th>旧下界</th><th>新下界</th><th>口径</th></tr></thead><tbody><tr><td>3</td><td>1,025,730,367</td><td>546,754</td><td>548,536</td><td>完整</td></tr>
<tr><td>3</td><td>1,801,749,643</td><td>792,013</td><td>793,879</td><td>完整</td></tr>
<tr><td>3</td><td>1,834,718,083</td><td>802,013</td><td>803,840</td><td>完整</td></tr>
<tr><td>3</td><td>3,331,639,293</td><td>1,185,012</td><td>1,188,700</td><td>完整</td></tr>
<tr><td>3</td><td>20,221,580,903</td><td>3,870,038</td><td>3,877,788</td><td>完整</td></tr>
<tr><td>3</td><td>662,105,380,003</td><td>38,097,329</td><td>38,200,399</td><td>完整</td></tr>
<tr><td>3</td><td>663,981,734,003</td><td>38,168,762</td><td>38,200,399</td><td>完整</td></tr>
<tr><td>3</td><td>666,473,762,003</td><td>38,262,623</td><td>38,300,399</td><td>完整</td></tr>
<tr><td>3</td><td>671,500,784,003</td><td>38,452,609</td><td>38,500,399</td><td>完整</td></tr>
<tr><td>3</td><td>676,484,840,003</td><td>38,700,399</td><td>38,768,279</td><td>完整</td></tr>
<tr><td>3</td><td>705,000,000,001</td><td>39,844,420</td><td>39,855,860</td><td>完整</td></tr>
<tr><td>3</td><td>22,080,691,060,003</td><td>381,554,797</td><td>382,003,987</td><td>完整</td></tr>
<tr><td>3</td><td>22,113,584,350,003</td><td>381,928,162</td><td>382,003,987</td><td>完整</td></tr>
<tr><td>3</td><td>23,500,000,000,001</td><td>398,432,557</td><td>398,448,198</td><td>完整</td></tr>
<tr><td>100,003</td><td>1,731,605</td><td>2</td><td>3</td><td>完整</td></tr>
<tr><td>100,003</td><td>2,916,307</td><td>3</td><td>4</td><td>完整</td></tr>
<tr><td>2,000,003</td><td>1,298,000,649</td><td>30</td><td>31</td><td>完整</td></tr>
<tr><td>2,000,003</td><td>1,362,000,681</td><td>31</td><td>32</td><td>完整</td></tr>
<tr><td>2,000,003</td><td>1,478,000,739</td><td>33</td><td>34</td><td>完整</td></tr>
<tr><td>2,000,003</td><td>1,514,000,757</td><td>34</td><td>35</td><td>完整</td></tr>
<tr><td>10,000,000,000,000,000,000,000,001</td><td>18,347,180,819,999,999,999,999,998,165,281,919</td><td>802,013</td><td>803,840</td><td>完整</td></tr>
<tr><td>10,000,000,000,000,000,000,000,001</td><td>6,639,817,340,019,999,999,999,999,336,018,265,999</td><td>38,168,762</td><td>38,200,399</td><td>完整</td></tr></tbody></table>
### R31　区间及无理值下界
<table><thead><tr><th>左端 A</th><th>右端 B</th><th>旧下界</th><th>新下界</th><th>口径</th></tr></thead><tbody><tr><td>3</td><td>56,807</td><td>769</td><td>782</td><td>完整</td></tr>
<tr><td>3</td><td>91,911</td><td>1,039</td><td>1,089</td><td>完整</td></tr>
<tr><td>3</td><td>99,583</td><td>1,126</td><td>1,148</td><td>完整</td></tr>
<tr><td>3</td><td>164,547</td><td>1,551</td><td>1,640</td><td>完整</td></tr>
<tr><td>3</td><td>172,275</td><td>1,649</td><td>1,681</td><td>完整</td></tr>
<tr><td>3</td><td>258,963</td><td>2,140</td><td>2,180</td><td>完整</td></tr>
<tr><td>3</td><td>347,225</td><td>2,607</td><td>2,727</td><td>完整</td></tr>
<tr><td>3</td><td>460,875</td><td>3,167</td><td>3,275</td><td>完整</td></tr>
<tr><td>3</td><td>694,841</td><td>4,169</td><td>4,361</td><td>完整</td></tr>
<tr><td>3</td><td>833,909</td><td>4,770</td><td>4,906</td><td>完整</td></tr>
<tr><td>3</td><td>1,265,931</td><td>6,242</td><td>6,542</td><td>完整</td></tr>
<tr><td>3</td><td>1,432,537</td><td>6,926</td><td>7,091</td><td>完整</td></tr>
<tr><td>3</td><td>658,435,720,003</td><td>37,958,407</td><td>38,050,399</td><td>完整</td></tr>
<tr><td>3</td><td>659,680,400,003</td><td>38,005,770</td><td>38,100,399</td><td>完整</td></tr>
<tr><td>3</td><td>21,915,861,440,003</td><td>379,679,881</td><td>380,003,987</td><td>完整</td></tr>
<tr><td>100,003</td><td>6,577,035</td><td>5</td><td>6</td><td>完整</td></tr>
<tr><td>100,003</td><td>11,456,115</td><td>7</td><td>8</td><td>完整</td></tr>
<tr><td>2,000,003</td><td>1,620,000,811</td><td>36</td><td>37</td><td>完整</td></tr>
<tr><td>2,000,003</td><td>1,698,000,849</td><td>37</td><td>38</td><td>完整</td></tr>
<tr><td>2,000,003</td><td>1,830,000,915</td><td>39</td><td>40</td><td>完整</td></tr>
<tr><td>10,000,000,000,000,000,000,000,001</td><td>568,066,219,999,999,999,999,999,943,195</td><td>769</td><td>782</td><td>完整</td></tr>
<tr><td>10,000,000,000,000,000,000,000,001</td><td>919,107,999,999,999,999,999,999,908,091</td><td>1,039</td><td>1,089</td><td>完整</td></tr>
<tr><td>10,000,000,000,000,000,000,000,001</td><td>995,812,254,799,999,999,999,999,900,419</td><td>1,126</td><td>1,148</td><td>完整</td></tr>
<tr><td>10,000,000,000,000,000,000,000,001</td><td>1,645,468,999,999,999,999,999,999,835,455</td><td>1,551</td><td>1,640</td><td>完整</td></tr>
<tr><td>10,000,000,000,000,000,000,000,001</td><td>1,722,735,569,999,999,999,999,999,827,727</td><td>1,649</td><td>1,681</td><td>完整</td></tr>
<tr><td>10,000,000,000,000,000,000,000,001</td><td>2,589,627,636,199,999,999,999,999,741,039</td><td>2,140</td><td>2,180</td><td>完整</td></tr>
<tr><td>10,000,000,000,000,000,000,000,001</td><td>3,472,237,999,999,999,999,999,999,652,777</td><td>2,607</td><td>2,727</td><td>完整</td></tr>
<tr><td>10,000,000,000,000,000,000,000,001</td><td>4,608,746,950,799,999,999,999,999,539,127</td><td>3,167</td><td>3,275</td><td>完整</td></tr>
<tr><td>10,000,000,000,000,000,000,000,001</td><td>6,948,397,599,999,999,999,999,999,305,161</td><td>4,169</td><td>4,361</td><td>完整</td></tr>
<tr><td>10,000,000,000,000,000,000,000,001</td><td>8,339,083,734,399,999,999,999,999,166,093</td><td>4,770</td><td>4,906</td><td>完整</td></tr>
<tr><td>10,000,000,000,000,000,000,000,001</td><td>12,659,290,399,999,999,999,999,998,734,071</td><td>6,242</td><td>6,542</td><td>完整</td></tr>
<tr><td>10,000,000,000,000,000,000,000,001</td><td>14,325,369,065,299,999,999,999,998,567,465</td><td>6,926</td><td>7,091</td><td>完整</td></tr>
<tr><td>10,000,000,000,000,000,000,000,001</td><td>6,584,357,200,019,999,999,999,999,341,564,279,999</td><td>37,958,407</td><td>38,050,399</td><td>完整</td></tr></tbody></table>
### R32　区间及无理值下界
<table><thead><tr><th>左端 A</th><th>右端 B</th><th>旧下界</th><th>新下界</th><th>口径</th></tr></thead><tbody><tr><td>3</td><td>251,371</td><td>2,142</td><td>2,180</td><td>完整</td></tr>
<tr><td>3</td><td>454,935</td><td>3,242</td><td>3,275</td><td>完整</td></tr>
<tr><td>3</td><td>828,629</td><td>4,892</td><td>4,906</td><td>完整</td></tr>
<tr><td>3</td><td>1,430,047</td><td>7,077</td><td>7,091</td><td>完整</td></tr>
<tr><td>3</td><td>2,732,199</td><td>10,492</td><td>10,903</td><td>完整</td></tr>
<tr><td>3</td><td>2,795,391</td><td>10,658</td><td>11,080</td><td>完整</td></tr>
<tr><td>3</td><td>7,756,195</td><td>20,837</td><td>21,810</td><td>完整</td></tr>
<tr><td>3</td><td>7,988,107</td><td>21,945</td><td>22,238</td><td>完整</td></tr>
<tr><td>3</td><td>16,147,133</td><td>34,629</td><td>35,433</td><td>完整</td></tr>
<tr><td>3</td><td>16,411,769</td><td>34,995</td><td>35,809</td><td>完整</td></tr>
<tr><td>3</td><td>657,791,920,003</td><td>37,933,859</td><td>38,025,399</td><td>完整</td></tr>
<tr><td>3</td><td>21,894,268,040,003</td><td>379,435,065</td><td>379,753,987</td><td>完整</td></tr>
<tr><td>3</td><td>725,354,864,400,003</td><td>3,788,198,614</td><td>3,792,039,908</td><td>完整</td></tr>
<tr><td>2,000,003</td><td>1,882,000,941</td><td>40</td><td>41</td><td>完整</td></tr>
<tr><td>100,000,000,000,000,000,001</td><td>72,535,486,440,000,199,999,274,645,135,599,999</td><td>61,569,111,985,189,692,263,424</td><td>61,653,085,244,324,809,329,754</td><td>完整</td></tr>
<tr><td>10,000,000,000,000,000,000,000,001</td><td>8,286,283,999,999,999,999,999,999,171,373</td><td>4,892</td><td>4,906</td><td>完整</td></tr>
<tr><td>10,000,000,000,000,000,000,000,001</td><td>161,471,329,999,999,999,999,999,983,852,867</td><td>34,629</td><td>35,433</td><td>完整</td></tr>
<tr><td>1,000,000,000,000,000,000,000,000,000,000,000,001</td><td>725,354,864,400,001,999,999,999,999,999,999,999,274,645,135,599,999</td><td>3,788,198,614</td><td>3,792,039,908</td><td>完整</td></tr></tbody></table>
### R33　区间及无理值下界
<table><thead><tr><th>左端 A</th><th>右端 B</th><th>旧下界</th><th>新下界</th><th>口径</th></tr></thead><tbody><tr><td>3</td><td>251,005</td><td>2,140</td><td>2,180</td><td>完整</td></tr>
<tr><td>3</td><td>300,831</td><td>2,448</td><td>2,451</td><td>完整</td></tr>
<tr><td>3</td><td>1,428,679</td><td>7,072</td><td>7,091</td><td>完整</td></tr>
<tr><td>3</td><td>2,071,503</td><td>8,981</td><td>8,994</td><td>完整</td></tr>
<tr><td>3</td><td>16,130,579</td><td>35,031</td><td>35,433</td><td>完整</td></tr>
<tr><td>3</td><td>22,908,553</td><td>44,425</td><td>45,172</td><td>完整</td></tr>
<tr><td>3</td><td>23,318,683</td><td>44,942</td><td>44,975</td><td>完整</td></tr>
<tr><td>3</td><td>26,561,297</td><td>49,016</td><td>49,699</td><td>完整</td></tr>
<tr><td>3</td><td>30,359,451</td><td>53,464</td><td>54,216</td><td>完整</td></tr>
<tr><td>3</td><td>41,705,463</td><td>65,689</td><td>67,012</td><td>完整</td></tr>
<tr><td>3</td><td>46,048,195</td><td>70,523</td><td>71,480</td><td>完整</td></tr>
<tr><td>3</td><td>50,551,211</td><td>74,894</td><td>75,956</td><td>完整</td></tr>
<tr><td>3</td><td>78,681,017</td><td>99,852</td><td>101,647</td><td>完整</td></tr>
<tr><td>3</td><td>84,101,327</td><td>105,115</td><td>106,158</td><td>完整</td></tr>
<tr><td>3</td><td>89,685,709</td><td>109,636</td><td>110,676</td><td>完整</td></tr>
<tr><td>3</td><td>19,940,638,503</td><td>3,830,477</td><td>3,840,038</td><td>完整</td></tr>
<tr><td>3</td><td>105,864,638,703</td><td>11,454,028</td><td>11,475,121</td><td>完整</td></tr>
<tr><td>3</td><td>656,633,080,003</td><td>37,890,043</td><td>37,975,399</td><td>完整</td></tr>
<tr><td>3</td><td>21,750,312,040,003</td><td>377,791,692</td><td>378,003,987</td><td>完整</td></tr>
<tr><td>3</td><td>719,308,641,000,003</td><td>3,767,414,805</td><td>3,770,039,908</td><td>完整</td></tr>
<tr><td>101</td><td>19,940,638,503</td><td>3,830,428</td><td>3,839,989</td><td>完整</td></tr>
<tr><td>2,000,003</td><td>704,000,353</td><td>19</td><td>20</td><td>完整</td></tr>
<tr><td>2,000,003</td><td>910,000,455</td><td>23</td><td>24</td><td>完整</td></tr>
<tr><td>2,000,003</td><td>1,008,000,505</td><td>25</td><td>26</td><td>完整</td></tr>
<tr><td>2,000,003</td><td>1,172,000,587</td><td>28</td><td>29</td><td>完整</td></tr>
<tr><td>2,000,003</td><td>1,490,000,745</td><td>34</td><td>35</td><td>完整</td></tr>
<tr><td>2,000,003</td><td>1,506,000,753</td><td>34</td><td>36</td><td>完整</td></tr>
<tr><td>2,000,003</td><td>1,538,000,769</td><td>35</td><td>36</td><td>完整</td></tr>
<tr><td>2,000,003</td><td>1,900,000,951</td><td>41</td><td>42</td><td>完整</td></tr>
<tr><td>10,000,000,000,000,000,000,000,001</td><td>2,510,047,999,999,999,999,999,999,748,997</td><td>2,140</td><td>2,180</td><td>完整</td></tr>
<tr><td>10,000,000,000,000,000,000,000,001</td><td>14,286,772,999,999,999,999,999,998,571,323</td><td>7,072</td><td>7,091</td><td>完整</td></tr>
<tr><td>10,000,000,000,000,000,000,000,001</td><td>229,085,519,999,999,999,999,999,977,091,449</td><td>44,425</td><td>45,172</td><td>完整</td></tr>
<tr><td>10,000,000,000,000,000,000,000,001</td><td>303,594,490,024,999,999,999,999,969,640,551</td><td>53,464</td><td>54,216</td><td>完整</td></tr>
<tr><td>10,000,000,000,000,000,000,000,001</td><td>417,054,619,999,999,999,999,999,958,294,539</td><td>65,689</td><td>67,012</td><td>完整</td></tr>
<tr><td>10,000,000,000,000,000,000,000,001</td><td>505,512,106,381,999,999,999,999,949,448,791</td><td>74,894</td><td>75,956</td><td>完整</td></tr>
<tr><td>1,000,000,000,000,000,000,000,000,000,000,000,001</td><td>19,940,638,501,999,999,999,999,999,999,999,999,980,059,361,499</td><td>3,830,477</td><td>3,840,038</td><td>完整</td></tr>
<tr><td>1,000,000,000,000,000,000,000,000,000,000,000,001</td><td>656,633,080,001,999,999,999,999,999,999,999,999,343,366,919,999</td><td>37,890,043</td><td>37,975,399</td><td>完整</td></tr>
<tr><td>1,000,000,000,000,000,000,000,000,000,000,000,001</td><td>21,750,312,040,001,999,999,999,999,999,999,999,978,249,687,959,999</td><td>377,791,692</td><td>378,003,987</td><td>完整</td></tr>
<tr><td>1,000,000,000,000,000,000,000,000,000,000,000,001</td><td>719,308,641,000,001,999,999,999,999,999,999,999,280,691,358,999,999</td><td>3,767,414,805</td><td>3,770,039,908</td><td>完整</td></tr></tbody></table>
### R34　区间及无理值下界
<table><thead><tr><th>左端 A</th><th>右端 B</th><th>旧下界</th><th>新下界</th><th>口径</th></tr></thead><tbody><tr><td>3</td><td>56,605</td><td>769</td><td>782</td><td>完整</td></tr>
<tr><td>3</td><td>76,855</td><td>945</td><td>948</td><td>完整</td></tr>
<tr><td>3</td><td>230,807</td><td>2,035</td><td>2,097</td><td>完整</td></tr>
<tr><td>3</td><td>250,347</td><td>2,137</td><td>2,180</td><td>完整</td></tr>
<tr><td>3</td><td>267,331</td><td>2,274</td><td>2,304</td><td>完整</td></tr>
<tr><td>3</td><td>300,041</td><td>2,445</td><td>2,451</td><td>完整</td></tr>
<tr><td>3</td><td>306,353</td><td>2,485</td><td>2,512</td><td>完整</td></tr>
<tr><td>3</td><td>1,424,115</td><td>7,054</td><td>7,091</td><td>完整</td></tr>
<tr><td>3</td><td>2,064,887</td><td>8,980</td><td>8,994</td><td>完整</td></tr>
<tr><td>3</td><td>3,712,367</td><td>13,293</td><td>13,636</td><td>完整</td></tr>
<tr><td>3</td><td>4,229,611</td><td>14,469</td><td>14,836</td><td>完整</td></tr>
<tr><td>3</td><td>4,759,603</td><td>15,608</td><td>16,041</td><td>完整</td></tr>
<tr><td>3</td><td>4,777,739</td><td>15,660</td><td>16,042</td><td>完整</td></tr>
<tr><td>3</td><td>6,715,869</td><td>19,499</td><td>20,049</td><td>完整</td></tr>
<tr><td>3</td><td>8,853,573</td><td>23,765</td><td>24,060</td><td>完整</td></tr>
<tr><td>3</td><td>8,902,205</td><td>23,856</td><td>24,141</td><td>完整</td></tr>
<tr><td>3</td><td>14,612,391</td><td>32,863</td><td>33,283</td><td>完整</td></tr>
<tr><td>3</td><td>21,316,613</td><td>42,431</td><td>42,506</td><td>完整</td></tr>
<tr><td>3</td><td>22,785,157</td><td>44,312</td><td>45,172</td><td>完整</td></tr>
<tr><td>3</td><td>26,418,227</td><td>49,530</td><td>49,699</td><td>完整</td></tr>
<tr><td>3</td><td>30,195,921</td><td>54,010</td><td>54,216</td><td>完整</td></tr>
<tr><td>3</td><td>78,156,227</td><td>99,400</td><td>101,647</td><td>完整</td></tr>
<tr><td>3</td><td>83,540,385</td><td>105,699</td><td>106,158</td><td>完整</td></tr>
<tr><td>3</td><td>89,087,519</td><td>110,194</td><td>110,676</td><td>完整</td></tr>
<tr><td>3</td><td>171,672,323</td><td>167,652</td><td>170,630</td><td>完整</td></tr>
<tr><td>3</td><td>179,997,655</td><td>173,979</td><td>175,961</td><td>完整</td></tr>
<tr><td>3</td><td>188,422,587</td><td>179,285</td><td>181,289</td><td>完整</td></tr>
<tr><td>3</td><td>1,756,485,223</td><td>778,836</td><td>780,013</td><td>完整</td></tr>
<tr><td>3</td><td>6,932,421,903</td><td>1,918,058</td><td>1,920,022</td><td>完整</td></tr>
<tr><td>3</td><td>651,954,800,003</td><td>37,711,800</td><td>37,750,399</td><td>完整</td></tr>
<tr><td>2,000,003</td><td>575,750,289</td><td>16</td><td>17</td><td>完整</td></tr>
<tr><td>2,000,003</td><td>764,000,383</td><td>20</td><td>21</td><td>完整</td></tr>
<tr><td>2,000,003</td><td>810,000,405</td><td>21</td><td>22</td><td>完整</td></tr>
<tr><td>2,000,003</td><td>860,000,431</td><td>22</td><td>23</td><td>完整</td></tr>
<tr><td>2,000,003</td><td>1,112,000,557</td><td>27</td><td>28</td><td>完整</td></tr>
<tr><td>2,000,003</td><td>1,226,000,613</td><td>29</td><td>30</td><td>完整</td></tr>
<tr><td>2,000,003</td><td>1,590,000,795</td><td>36</td><td>37</td><td>完整</td></tr>
<tr><td>2,000,003</td><td>1,650,000,825</td><td>37</td><td>38</td><td>完整</td></tr>
<tr><td>2,000,003</td><td>1,778,000,889</td><td>38</td><td>40</td><td>完整</td></tr>
<tr><td>2,000,003</td><td>1,924,000,963</td><td>42</td><td>43</td><td>完整</td></tr>
<tr><td>2,000,003</td><td>2,042,001,021</td><td>43</td><td>45</td><td>完整</td></tr>
<tr><td>2,000,003</td><td>2,382,001,191</td><td>48</td><td>50</td><td>完整</td></tr>
<tr><td>1,000,000,000,000,000,000,000,001</td><td>3,712,366,799,999,999,999,999,996,287,635</td><td>13,293</td><td>13,636</td><td>完整</td></tr>
<tr><td>1,000,000,000,000,000,000,000,001</td><td>4,777,738,553,599,999,999,999,995,222,263</td><td>15,660</td><td>16,042</td><td>完整</td></tr>
<tr><td>1,000,000,000,000,000,000,000,001</td><td>171,672,321,999,999,999,999,999,828,327,679</td><td>167,652</td><td>170,630</td><td>完整</td></tr>
<tr><td>1,000,000,000,000,000,000,000,001</td><td>188,422,586,151,699,999,999,999,811,577,415</td><td>179,285</td><td>181,289</td><td>完整</td></tr>
<tr><td>1,000,000,000,000,000,000,000,000,000,000,000,001</td><td>651,954,800,001,999,999,999,999,999,999,999,999,348,045,199,999</td><td>37,711,800</td><td>37,750,399</td><td>完整</td></tr></tbody></table>
### R35　区间及无理值下界
<table><thead><tr><th>左端 A</th><th>右端 B</th><th>旧下界</th><th>新下界</th><th>口径</th></tr></thead><tbody><tr><td>3</td><td>8,553</td><td>186</td><td>198</td><td>完整</td></tr>
<tr><td>3</td><td>11,485</td><td>238</td><td>241</td><td>完整</td></tr>
<tr><td>3</td><td>18,487</td><td>352</td><td>354</td><td>完整</td></tr>
<tr><td>3</td><td>41,797</td><td>614</td><td>634</td><td>完整</td></tr>
<tr><td>3</td><td>47,029</td><td>661</td><td>686</td><td>完整</td></tr>
<tr><td>3</td><td>52,573</td><td>735</td><td>745</td><td>完整</td></tr>
<tr><td>3</td><td>250,045</td><td>2,208</td><td>2,217</td><td>完整</td></tr>
<tr><td>3</td><td>283,519</td><td>2,385</td><td>2,406</td><td>完整</td></tr>
<tr><td>3</td><td>317,619</td><td>2,546</td><td>2,588</td><td>完整</td></tr>
<tr><td>3</td><td>2,978,857</td><td>11,530</td><td>11,737</td><td>完整</td></tr>
<tr><td>3</td><td>3,435,231</td><td>12,651</td><td>12,872</td><td>完整</td></tr>
<tr><td>3</td><td>12,920,765</td><td>30,727</td><td>30,974</td><td>完整</td></tr>
<tr><td>3</td><td>15,842,965</td><td>35,068</td><td>35,328</td><td>完整</td></tr>
<tr><td>3</td><td>18,948,993</td><td>39,386</td><td>39,733</td><td>完整</td></tr>
<tr><td>3</td><td>620,924,853</td><td>394,867</td><td>396,005</td><td>完整</td></tr>
<tr><td>3</td><td>858,897,627</td><td>486,987</td><td>490,004</td><td>完整</td></tr>
<tr><td>3</td><td>1,741,617,103</td><td>774,467</td><td>780,013</td><td>完整</td></tr>
<tr><td>2,000,003</td><td>620,000,311</td><td>17</td><td>18</td><td>完整</td></tr>
<tr><td>2,000,003</td><td>762,000,381</td><td>20</td><td>21</td><td>完整</td></tr>
<tr><td>2,000,003</td><td>904,000,453</td><td>23</td><td>24</td><td>完整</td></tr>
<tr><td>2,000,003</td><td>956,000,479</td><td>24</td><td>25</td><td>完整</td></tr>
<tr><td>2,000,003</td><td>1,002,000,501</td><td>25</td><td>26</td><td>完整</td></tr>
<tr><td>2,000,003</td><td>1,056,000,529</td><td>26</td><td>27</td><td>完整</td></tr>
<tr><td>2,000,003</td><td>1,160,000,581</td><td>28</td><td>29</td><td>完整</td></tr>
<tr><td>2,000,003</td><td>1,282,000,641</td><td>30</td><td>31</td><td>完整</td></tr>
<tr><td>2,000,003</td><td>1,330,000,665</td><td>31</td><td>32</td><td>完整</td></tr>
<tr><td>2,000,003</td><td>1,400,000,701</td><td>32</td><td>33</td><td>完整</td></tr>
<tr><td>2,000,003</td><td>1,446,000,723</td><td>33</td><td>34</td><td>完整</td></tr>
<tr><td>2,000,003</td><td>1,474,000,737</td><td>33</td><td>35</td><td>完整</td></tr>
<tr><td>2,000,003</td><td>1,700,000,851</td><td>38</td><td>39</td><td>完整</td></tr>
<tr><td>2,000,003</td><td>1,844,000,923</td><td>40</td><td>41</td><td>完整</td></tr>
<tr><td>2,000,003</td><td>2,560,001,281</td><td>50</td><td>52</td><td>完整</td></tr>
<tr><td>10,000,003</td><td>13,000,001,301</td><td>50</td><td>53</td><td>完整</td></tr>
<tr><td>10,000,003</td><td>13,650,001,365</td><td>50</td><td>55</td><td>完整</td></tr>
<tr><td>10,000,003</td><td>15,200,001,521</td><td>55</td><td>60</td><td>完整</td></tr>
<tr><td>10,000,003</td><td>16,300,001,631</td><td>60</td><td>62</td><td>完整</td></tr>
<tr><td>10,000,003</td><td>16,550,001,655</td><td>60</td><td>64</td><td>完整</td></tr>
<tr><td>1,000,000,000,000,000,001</td><td>8,551,099,999,999,999,991,449</td><td>186</td><td>198</td><td>完整</td></tr>
<tr><td>1,000,000,000,000,000,001</td><td>12,920,764,399,999,999,987,079,237</td><td>30,727</td><td>30,974</td><td>完整</td></tr>
<tr><td>1,000,000,000,000,000,001</td><td>18,948,992,508,199,999,981,051,009</td><td>39,386</td><td>39,733</td><td>完整</td></tr>
<tr><td>1,000,000,000,000,000,000,000,000,000,000,000,001</td><td>620,924,851,999,999,999,999,999,999,999,999,999,379,075,149</td><td>394,867</td><td>396,005</td><td>完整</td></tr>
<tr><td>1,000,000,000,000,000,000,000,000,000,000,000,001</td><td>858,897,626,999,999,999,999,999,999,999,999,999,141,102,373</td><td>486,987</td><td>490,004</td><td>完整</td></tr>
<tr><td>1,000,000,000,000,000,000,000,000,000,000,000,001</td><td>1,741,617,101,999,999,999,999,999,999,999,999,998,258,382,899</td><td>774,467</td><td>780,013</td><td>完整</td></tr></tbody></table>
### R36　区间及无理值下界
<table><thead><tr><th>左端 A</th><th>右端 B</th><th>旧下界</th><th>新下界</th><th>口径</th></tr></thead><tbody><tr><td>3</td><td>16,085</td><td>315</td><td>321</td><td>完整</td></tr>
<tr><td>3</td><td>16,743</td><td>327</td><td>333</td><td>完整</td></tr>
<tr><td>3</td><td>17,413</td><td>335</td><td>336</td><td>完整</td></tr>
<tr><td>3</td><td>67,853</td><td>875</td><td>888</td><td>完整</td></tr>
<tr><td>3</td><td>72,603</td><td>914</td><td>923</td><td>完整</td></tr>
<tr><td>3</td><td>77,503</td><td>957</td><td>962</td><td>完整</td></tr>
<tr><td>3</td><td>968,601</td><td>5,434</td><td>5,504</td><td>完整</td></tr>
<tr><td>3</td><td>988,247</td><td>5,504</td><td>5,565</td><td>完整</td></tr>
<tr><td>3</td><td>1,019,477</td><td>5,613</td><td>5,695</td><td>完整</td></tr>
<tr><td>3</td><td>1,040,157</td><td>5,689</td><td>5,761</td><td>完整</td></tr>
<tr><td>3</td><td>1,071,539</td><td>5,796</td><td>5,876</td><td>完整</td></tr>
<tr><td>3</td><td>1,093,273</td><td>5,865</td><td>5,876</td><td>完整</td></tr>
<tr><td>3</td><td>19,567,346,703</td><td>3,783,602</td><td>3,810,038</td><td>完整</td></tr>
<tr><td>101</td><td>63,961,401,240,199</td><td>768,691,679</td><td>768,744,167</td><td>完整</td></tr>
<tr><td>2,000,003</td><td>670,000,335</td><td>18</td><td>19</td><td>完整</td></tr>
<tr><td>2,000,003</td><td>858,000,429</td><td>22</td><td>23</td><td>完整</td></tr>
<tr><td>10,000,003</td><td>16,670,001,667</td><td>64</td><td>65</td><td>完整</td></tr>
<tr><td>1,000,000,000,000,000,000,000,000,000,000,000,001</td><td>288,353,737,999,999,999,999,999,999,999,999,999,711,646,263</td><td>237,302</td><td>238,800</td><td>完整</td></tr>
<tr><td>1,000,000,000,000,000,000,000,000,000,000,000,001</td><td>19,567,346,701,999,999,999,999,999,999,999,999,980,432,653,299</td><td>3,783,602</td><td>3,810,038</td><td>完整</td></tr>
<tr><td>1,000,000,000,000,000,000,000,000,000,000,000,001</td><td>644,615,480,001,999,999,999,999,999,999,999,999,355,384,519,999</td><td>37,432,184</td><td>37,600,399</td><td>完整</td></tr></tbody></table>
### R37　区间及无理值下界
<table><thead><tr><th>左端 A</th><th>右端 B</th><th>旧下界</th><th>新下界</th><th>口径</th></tr></thead><tbody><tr><td>3</td><td>147</td><td>9</td><td>10</td><td>完整</td></tr>
<tr><td>3</td><td>163</td><td>10</td><td>11</td><td>完整</td></tr>
<tr><td>3</td><td>191</td><td>11</td><td>12</td><td>完整</td></tr>
<tr><td>3</td><td>14,601</td><td>287</td><td>304</td><td>完整</td></tr>
<tr><td>3</td><td>14,781</td><td>287</td><td>304</td><td>完整</td></tr>
<tr><td>3</td><td>14,949</td><td>300</td><td>304</td><td>完整</td></tr>
<tr><td>3</td><td>15,117</td><td>300</td><td>305</td><td>完整</td></tr>
<tr><td>3</td><td>118,999</td><td>1,292</td><td>1,311</td><td>完整</td></tr>
<tr><td>3</td><td>122,631</td><td>1,314</td><td>1,372</td><td>完整</td></tr>
<tr><td>3</td><td>129,819</td><td>1,365</td><td>1,396</td><td>完整</td></tr>
<tr><td>3</td><td>138,413</td><td>1,421</td><td>1,456</td><td>完整</td></tr>
<tr><td>3</td><td>141,117</td><td>1,437</td><td>1,464</td><td>完整</td></tr>
<tr><td>3</td><td>143,567</td><td>1,455</td><td>1,481</td><td>完整</td></tr>
<tr><td>3</td><td>148,807</td><td>1,490</td><td>1,512</td><td>完整</td></tr>
<tr><td>3</td><td>497,437</td><td>3,467</td><td>3,520</td><td>完整</td></tr>
<tr><td>3</td><td>519,185</td><td>3,560</td><td>3,667</td><td>完整</td></tr>
<tr><td>3</td><td>544,453</td><td>3,673</td><td>3,704</td><td>完整</td></tr>
<tr><td>3</td><td>593,433</td><td>3,880</td><td>3,918</td><td>完整</td></tr>
<tr><td>3</td><td>131,324,853</td><td>140,391</td><td>141,753</td><td>完整</td></tr>
<tr><td>3</td><td>159,167,235</td><td>159,600</td><td>160,803</td><td>完整</td></tr>
<tr><td>3</td><td>220,639,443</td><td>198,705</td><td>200,005</td><td>完整</td></tr>
<tr><td>3</td><td>439,399,139</td><td>314,102</td><td>315,207</td><td>完整</td></tr>
<tr><td>3</td><td>1,120,199,883</td><td>582,624</td><td>583,507</td><td>完整</td></tr>
<tr><td>3</td><td>6,874,014,953</td><td>1,909,565</td><td>1,920,022</td><td>完整</td></tr>
<tr><td>3</td><td>701,793,787,500,003</td><td>3,707,312,228</td><td>3,710,039,908</td><td>完整</td></tr>
<tr><td>5</td><td>147</td><td>8</td><td>9</td><td>完整</td></tr>
<tr><td>5</td><td>163</td><td>9</td><td>10</td><td>完整</td></tr>
<tr><td>5</td><td>191</td><td>10</td><td>11</td><td>完整</td></tr>
<tr><td>7</td><td>147</td><td>7</td><td>8</td><td>完整</td></tr>
<tr><td>7</td><td>163</td><td>8</td><td>9</td><td>完整</td></tr>
<tr><td>7</td><td>191</td><td>9</td><td>10</td><td>完整</td></tr>
<tr><td>2,000,003</td><td>1,104,000,553</td><td>27</td><td>28</td><td>完整</td></tr>
<tr><td>2,000,003</td><td>1,210,000,605</td><td>29</td><td>30</td><td>完整</td></tr>
<tr><td>1,000,000,000,000,000,001</td><td>14,600,799,999,999,999,985,401</td><td>287</td><td>304</td><td>完整</td></tr>
<tr><td>1,000,000,000,000,000,000,000,000,000,000,000,001</td><td>131,324,852,999,999,999,999,999,999,999,999,999,868,675,147</td><td>140,391</td><td>141,753</td><td>完整</td></tr>
<tr><td>1,000,000,000,000,000,000,000,000,000,000,000,001</td><td>159,167,233,999,999,999,999,999,999,999,999,999,840,832,767</td><td>159,600</td><td>160,803</td><td>完整</td></tr></tbody></table>
### R38　区间及无理值下界
<table><thead><tr><th>左端 A</th><th>右端 B</th><th>旧下界</th><th>新下界</th><th>口径</th></tr></thead><tbody><tr><td>3</td><td>181</td><td>11</td><td>12</td><td>完整</td></tr>
<tr><td>3</td><td>183</td><td>11</td><td>12</td><td>完整</td></tr>
<tr><td>3</td><td>207</td><td>12</td><td>13</td><td>完整</td></tr>
<tr><td>3</td><td>211</td><td>12</td><td>13</td><td>完整</td></tr>
<tr><td>3</td><td>82,939</td><td>997</td><td>1,033</td><td>完整</td></tr>
<tr><td>3</td><td>89,727</td><td>1,046</td><td>1,092</td><td>完整</td></tr>
<tr><td>3</td><td>89,743</td><td>1,046</td><td>1,092</td><td>完整</td></tr>
<tr><td>3</td><td>94,501</td><td>1,110</td><td>1,130</td><td>完整</td></tr>
<tr><td>3</td><td>96,797</td><td>1,127</td><td>1,150</td><td>完整</td></tr>
<tr><td>3</td><td>100,101</td><td>1,148</td><td>1,168</td><td>完整</td></tr>
<tr><td>3</td><td>162,599</td><td>1,575</td><td>1,659</td><td>完整</td></tr>
<tr><td>3</td><td>173,363</td><td>1,693</td><td>1,725</td><td>完整</td></tr>
<tr><td>3</td><td>185,413</td><td>1,762</td><td>1,800</td><td>完整</td></tr>
<tr><td>3</td><td>200,797</td><td>1,852</td><td>1,887</td><td>完整</td></tr>
<tr><td>3</td><td>213,349</td><td>1,926</td><td>1,965</td><td>完整</td></tr>
<tr><td>3</td><td>225,055</td><td>1,997</td><td>2,042</td><td>完整</td></tr>
<tr><td>3</td><td>310,411</td><td>2,552</td><td>2,561</td><td>完整</td></tr>
<tr><td>3</td><td>356,783</td><td>2,774</td><td>2,822</td><td>完整</td></tr>
<tr><td>3</td><td>404,605</td><td>3,013</td><td>3,034</td><td>完整</td></tr>
<tr><td>3</td><td>659,785</td><td>4,154</td><td>4,251</td><td>完整</td></tr>
<tr><td>3</td><td>764,267</td><td>4,647</td><td>4,660</td><td>完整</td></tr>
<tr><td>3</td><td>771,805,215,600,003</td><td>3,949,926,585</td><td>3,957,528,856</td><td>完整</td></tr>
<tr><td>3</td><td>827,180,944,200,003</td><td>4,133,971,011</td><td>4,142,461,039</td><td>完整</td></tr>
<tr><td>3</td><td>23,170,735,854,000,003</td><td>36,995,043,527</td><td>37,100,399,076</td><td>完整</td></tr>
<tr><td>5</td><td>181</td><td>10</td><td>11</td><td>完整</td></tr>
<tr><td>5</td><td>183</td><td>10</td><td>11</td><td>完整</td></tr>
<tr><td>5</td><td>207</td><td>11</td><td>12</td><td>完整</td></tr>
<tr><td>5</td><td>211</td><td>11</td><td>12</td><td>完整</td></tr>
<tr><td>7</td><td>181</td><td>9</td><td>10</td><td>完整</td></tr>
<tr><td>7</td><td>183</td><td>9</td><td>10</td><td>完整</td></tr>
<tr><td>7</td><td>207</td><td>10</td><td>11</td><td>完整</td></tr>
<tr><td>7</td><td>211</td><td>10</td><td>11</td><td>完整</td></tr>
<tr><td>2,000,003</td><td>1,620,000,811</td><td>37</td><td>38</td><td>完整</td></tr>
<tr><td>1,000,000,000,000,000,001</td><td>162,598,999,999,999,999,837,401</td><td>1,575</td><td>1,659</td><td>完整</td></tr>
<tr><td>1,000,000,000,000,000,000,000,000,000,000,000,001</td><td>23,170,735,854,000,001,999,999,999,999,999,999,976,829,264,145,999,999</td><td>36,995,043,527</td><td>37,100,399,076</td><td>完整</td></tr></tbody></table>
### R39　区间及无理值下界
<table><thead><tr><th>左端 A</th><th>右端 B</th><th>旧下界</th><th>新下界</th><th>口径</th></tr></thead><tbody><tr><td>3</td><td>205</td><td>12</td><td>13</td><td>完整</td></tr>
<tr><td>3</td><td>225</td><td>13</td><td>14</td><td>完整</td></tr>
<tr><td>3</td><td>227</td><td>13</td><td>14</td><td>完整</td></tr>
<tr><td>3</td><td>233</td><td>13</td><td>14</td><td>完整</td></tr>
<tr><td>3</td><td>247</td><td>14</td><td>15</td><td>完整</td></tr>
<tr><td>3</td><td>57,485</td><td>786</td><td>796</td><td>完整</td></tr>
<tr><td>3</td><td>59,777</td><td>808</td><td>818</td><td>完整</td></tr>
<tr><td>3</td><td>62,001</td><td>828</td><td>840</td><td>完整</td></tr>
<tr><td>3</td><td>63,355</td><td>844</td><td>847</td><td>完整</td></tr>
<tr><td>3</td><td>67,593</td><td>874</td><td>877</td><td>完整</td></tr>
<tr><td>3</td><td>100,889</td><td>1,168</td><td>1,175</td><td>完整</td></tr>
<tr><td>3</td><td>104,233</td><td>1,184</td><td>1,205</td><td>完整</td></tr>
<tr><td>3</td><td>113,313</td><td>1,254</td><td>1,271</td><td>完整</td></tr>
<tr><td>3</td><td>199,629</td><td>1,849</td><td>1,860</td><td>完整</td></tr>
<tr><td>3</td><td>210,103</td><td>1,944</td><td>1,974</td><td>完整</td></tr>
<tr><td>3</td><td>211,891</td><td>1,965</td><td>1,978</td><td>完整</td></tr>
<tr><td>3</td><td>224,481</td><td>2,031</td><td>2,040</td><td>完整</td></tr>
<tr><td>3</td><td>226,313</td><td>2,042</td><td>2,059</td><td>完整</td></tr>
<tr><td>3</td><td>220,601,013</td><td>198,804</td><td>200,005</td><td>完整</td></tr>
<tr><td>3</td><td>25,324,043,472,000,003</td><td>39,334,527,445</td><td>39,375,288,597</td><td>完整</td></tr>
<tr><td>3</td><td>761,361,019,440,000,003</td><td>369,743,490,716</td><td>371,003,990,800</td><td>完整</td></tr>
<tr><td>5</td><td>205</td><td>11</td><td>12</td><td>完整</td></tr>
<tr><td>5</td><td>225</td><td>12</td><td>13</td><td>完整</td></tr>
<tr><td>5</td><td>227</td><td>12</td><td>13</td><td>完整</td></tr>
<tr><td>5</td><td>233</td><td>12</td><td>13</td><td>完整</td></tr>
<tr><td>5</td><td>247</td><td>13</td><td>14</td><td>完整</td></tr>
<tr><td>7</td><td>205</td><td>10</td><td>11</td><td>完整</td></tr>
<tr><td>7</td><td>225</td><td>11</td><td>12</td><td>完整</td></tr>
<tr><td>7</td><td>227</td><td>11</td><td>12</td><td>完整</td></tr>
<tr><td>7</td><td>233</td><td>11</td><td>12</td><td>完整</td></tr>
<tr><td>7</td><td>247</td><td>12</td><td>13</td><td>完整</td></tr>
<tr><td>10,000,003</td><td>9,440,000,945</td><td>41</td><td>43</td><td>完整</td></tr>
<tr><td>1,000,000,000,000,000,001</td><td>873,999,999,999,999,999,127</td><td>39</td><td>40</td><td>完整</td></tr>
<tr><td>10,000,000,000,000,000,000,000,000,000,000,000,000,001</td><td>8,644,948,443,600,000,019,999,999,999,999,999,999,999,135,505,155,639,999,999</td><td>402,018,686,780</td><td>403,752,886,000</td><td>完整</td></tr></tbody></table>
### R40　区间及无理值下界
<table><thead><tr><th>左端 A</th><th>右端 B</th><th>旧下界</th><th>新下界</th><th>口径</th></tr></thead><tbody><tr><td>3</td><td>245</td><td>14</td><td>15</td><td>完整</td></tr>
<tr><td>3</td><td>277</td><td>15</td><td>16</td><td>完整</td></tr>
<tr><td>3</td><td>287</td><td>16</td><td>17</td><td>完整</td></tr>
<tr><td>3</td><td>125,353</td><td>1,372</td><td>1,386</td><td>完整</td></tr>
<tr><td>3</td><td>132,641</td><td>1,414</td><td>1,440</td><td>完整</td></tr>
<tr><td>3</td><td>137,449</td><td>1,443</td><td>1,456</td><td>完整</td></tr>
<tr><td>3</td><td>284,201</td><td>2,406</td><td>2,424</td><td>完整</td></tr>
<tr><td>3</td><td>304,353</td><td>2,526</td><td>2,541</td><td>完整</td></tr>
<tr><td>3</td><td>536,001</td><td>3,680</td><td>3,718</td><td>完整</td></tr>
<tr><td>3</td><td>560,001</td><td>3,782</td><td>3,808</td><td>完整</td></tr>
<tr><td>3</td><td>219,781,173</td><td>198,321</td><td>200,005</td><td>完整</td></tr>
<tr><td>3</td><td>6,864,792,803</td><td>1,907,882</td><td>1,920,022</td><td>完整</td></tr>
<tr><td>3</td><td>786,920,774,100,003</td><td>4,008,264,420</td><td>4,017,528,856</td><td>完整</td></tr>
<tr><td>3</td><td>25,308,128,412,000,003</td><td>39,318,267,266</td><td>39,375,288,597</td><td>完整</td></tr>
<tr><td>3</td><td>760,940,494,160,000,003</td><td>369,970,701,139</td><td>371,003,990,800</td><td>完整</td></tr>
<tr><td>5</td><td>245</td><td>13</td><td>14</td><td>完整</td></tr>
<tr><td>5</td><td>277</td><td>14</td><td>15</td><td>完整</td></tr>
<tr><td>5</td><td>287</td><td>15</td><td>16</td><td>完整</td></tr>
<tr><td>7</td><td>245</td><td>12</td><td>13</td><td>完整</td></tr>
<tr><td>7</td><td>277</td><td>13</td><td>14</td><td>完整</td></tr>
<tr><td>7</td><td>287</td><td>14</td><td>15</td><td>完整</td></tr>
<tr><td>10,000,003</td><td>4,049,000,405</td><td>21</td><td>22</td><td>完整</td></tr>
<tr><td>10,000,003</td><td>11,710,001,171</td><td>45</td><td>50</td><td>完整</td></tr>
<tr><td>10,000,000,000,000,000,000,000,000,000,000,000,000,001</td><td>8,639,691,877,600,000,019,999,999,999,999,999,999,999,136,030,812,239,999,999</td><td>403,227,368,830</td><td>403,752,886,000</td><td>完整</td></tr></tbody></table>
