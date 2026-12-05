# 自身边界剩余方向的紧致主元障碍

设 $B\ge2$，尺度族 $\mathcal S\subseteq\{2,\ldots,\lfloor B\rfloor\}$ 对大于一的约数封闭。取 $r$ 个互异的实际正奇指标 $I$，不对指标的间隔、大小或剩余类作限制。记
$$
C_m=(m^i-1)_{i\in I},\qquad J(d)=(J_i(d))_{i\in I}.
$$
固定奇素数 $p$ 且 $p^2>B$，记 $\mathcal O=\{m\in\mathcal S:p\mid m\}$、$o=|\mathcal O|$。假定紧致的 $p$-单位尺度至少有 $r$ 个。在任一紧致 Jordan 主元基 $\{J(d):d\in\mathcal P\}$ 内工作，记
$$
 V=J_{\mathcal P}^{-1}\operatorname{span}_{\mathbb Q_p}\{C_m:m\in\mathcal O\}.
$$
记 $K_{\mathcal P}(D)$ 为主元坐标中，各自多项式在相应真实紧致根上为零的平方次数至多 $D$ 的有理核。以下证明，在线性多消元指标下，
$$
V[Y]_{\le D}\cap K_{\mathcal P}(D)=0
\quad\text{若 }T\ge p,\ D=O(TB),\ B\to\infty .
$$
此外，即使允许 $O(TB^2/p)$ 条紧致正根例外，或者加入少量非主元紧致核方向，仍有严格的定量障碍。

## 1. 实际指标的广义 Vandermonde 性质

任取 $t\le r$ 个不同的实际原尺度 $m>1$，再取 $t$ 个实际指标 $i_1,\ldots,i_t$。方阵 $(m^{i_j}-1)$ 的行列式是整数。若它在 $\mathbb Q_p$ 中为零，则它在 $\mathbb R$ 中也为零，因而有非平凡实线性组合
$$
g(x)=\sum_{j=1}^t a_j(x^{i_j}-1)
$$
同时在所取 $t$ 个正尺度以及 $x=1$ 上消失。不同正整数指数保证 $g$ 非零，且至多有 $t+1$ 项。Descartes 符号法则给至多 $t$ 个正根，矛盾。因而任一非平凡的原列关系必须有至少 $r+1$ 个实际尺度。这里的符号论证只在实数域使用。它通过整数行列式的非零性返回 $\mathbb Q_p$，没有对 $p$ 进系数使用符号法则。

恒等式
$$
 C_m=\sum_{\substack{d\mid m\\d>1}}J(d),\qquad
 J(d)=\sum_{\substack{m\mid d\\m>1}}\mu(d/m)C_m
$$
在保留尺度及其 $p$-单位子族上都是单位三角换列。因此紧致 Jordan 列有秩 $r$，且 $\dim V=o$ 在 $o\le r$ 时成立。若 $m=pb\in\mathcal O$，则 $p\nmid b$。从上述恒等式也得
$$
C_{pb}=J(p)+\sum_{\substack{a\mid b\\a>1}}(J(pa)+J(a)).
$$
因此 $V$ 正是纯 $p$ 方向及所有复合自身轴主元匹配之后的剩余方向的张成，即 $J_{\mathcal P}^{-1}J(p)$ 和 $J_{\mathcal P}^{-1}(J(pb)+J(b))$ 的张成。如果没有任何自身轴，结论平凡。否则 $p\in\mathcal S$，这些向量在 $o\le r$ 时给 $V$ 一组基。

## 2. 非零方向的活跃主元权重

令 $N=r+1-o>0$。对 $0\ne v\in V$，将 $J_{\mathcal P}v$ 写成自身原列组合，再把主元 Jordan 组合按 Möbius 恒等式展开成紧致原列。左右实际尺度互斥，且组合非零。这段原列关系至少有 $r+1$ 项，故紧致原支撑至少有 $N$ 个。若 $S(v)=\{d\in\mathcal P:v_d\ne0\}$，这些原紧致尺度都整除某个 $d\in S(v)$。

设 $X=N/2$。至少 $N-X$ 个原紧致支撑尺度 $m$ 满足 $m\ge X$，因为小于 $X$ 的正整数不足 $X$ 个。一个 $d$ 至多有 $d/X$ 个不小于 $X$ 的约数，按互异整数商 $d/m$ 计数即可。因此
$$
 \sum_{d\in S(v)}d\ge X(N-X)=N^2/4 .
$$
另一方面，
$$
 \sum_{d\le B}\frac d{\varphi(d)}
 \le B\prod_{\ell\ {\rm prime}}\left(1+\frac1{\ell(\ell-1)}\right)\le {\rm e}B .
$$
第一不等式把 $d/\varphi(d)$ 展开为 $\sum_{a\mid d}\mu^2(a)/\varphi(a)$，第二不等式用 $\sum_{n\ge2}1/[n(n-1)]=1$。Cauchy 不等式及 $\sqrt d\ge d/\sqrt B$ 于是给
$$
 Z(v):=\sum_{d\in S(v)}\varphi(d)
 \ge \frac{(\sum_{d\in S(v)}\sqrt d)^2}{{\rm e}B}
 \ge \boxed{\frac{N^4}{16{\rm e}B^2}}. \tag{1}
$$
这里不需要用单个整数的除数函数或最小欧拉函数界。

## 3. 真根上的一致移位与例外行

设 $0\ne F(Y)\in V[Y]$，$\deg_YF\le D$，其系数张成维数为 $k\le o$。取这个张成的基，用基坐标表示 $F$，得到 $k$ 个独立的标量多项式。用物理变量 $x$ 替换 $Y=x^2$，所得 $f_1,\ldots,f_k$ 仍独立，次数至多 $2D$。按不同首次数取一组基，将其 $x,x+1,\ldots,x+k-1$ 的列换成前向差分的各列，行列式首项是不同首次数的降阶乘 Vandermonde。故此 Casoratian 在 $\mathbb Q_p[x]$ 非零，次数至多 $2kD-k(k-1)/2$。

每个在系数张成上活跃的紧致主元 $d$，每条本原分数 $\alpha=a/d\in(0,1)$ 给出真实带符号根 $x=\alpha+\ell$，$-T\le\ell\le T-1$，其中 $T$ 是整数。连续 $k$ 次平移全部在同一根窗内的起点有 $2T-k+1$ 个。若这些点评价都为零，该主元作为固定非零行向量给出 Casoratian 的行关系。约分分母及分子唯一，故这些候选点在所有本原轨道之间互异。

更一般，令 $H$ 为所有正主元根中 $F_d(x^2)\ne0$ 的行数。一行在带符号窗出现为正、负两点，各至多破坏 $k$ 个候选起点。令 $Z$ 为系数张成上所有活跃主元的权重和，包含任一非零系数方向的活跃权重，故 (1) 对 $Z$ 仍有效。于是有精确下界
$$
\boxed{\quad D+H\ge \frac{(2T-k+1)Z}{2k}+\frac{k-1}{4}\quad}. \tag{2}
$$
因为 $k\le o\le B/p<p\le T$，在所问的每个 $T\ge p$ 上，结合 (1) 得
$$
 D+H\ge \frac{(N/B)^4}{32{\rm e}}\,TBp .
$$
特别地，若 $r\gg B$，则 $N\gg B$。$D=O(TB)$ 时至少有 $\Omega(TBp)$ 条正主元根观察非零。在 $p^2/B\to\infty$ 时，保留 $O(TB^2/p)$ 条不匹配行仍不够。

当前十三素数族的这个适用条件无需用到其精细盒证书。该族含一切 $2\le m\le cB$，$c=.4363$，自由方向数 $u/B\to\gamma=.3469728$，所以 $r/B\ge c-\gamma+o(1)=.0893272+o(1)$。且 $o/B\le1/p$。这就给 $N/B$ 一个统一正下界。真根平移只涉及常量区域 $(-T,T)$ 和精确有理根，因此不依赖于此外的 $p$ 进赋值、素数分布估计或候选指标规律。

## 4. 允许非主元紧致关系时的必要规模

设非零 $F\in V[Y]_{\le D}$ 由主元根核和 $s$ 条其他紧致轨道的根核表示。令 $\mathcal D$ 为这些非主元轴。减去其贡献后，所得 $G(Y)$ 属于 $K_{\mathcal P}(D)$，且系数空间包含在 $V+\operatorname{span}\{J_{\mathcal P}^{-1}J(d):d\in\mathcal D\}$ 内。这里 $s$ 只计非零的使用方向。

若 $sB<N^2/4$，则 $G\ne0$。否则 $F$ 的任一个非零系数会给一个只涉及自身原列与所用非主元 Jordan 列的关系。按第 2 节阈值 $X=N/2$ 计数，其非主元尺度权和必至少 $N^2/4$，矛盾。原列关系确为形式非零，因为自身尺度的非零原系数不可能由 $p$-单位 Jordan 列抵消。

对 $G$ 系数张成中的任一非零 $v$，展开其原列关系时除自身列外可使用活跃主元及这 $s$ 条非主元。这个形式关系也非零。自身原系数若不全为零，它与所有紧致 Jordan 项的原支撑互斥。若全为零，则紧致主元与非主元是不同 Jordan 轴，单位三角换列确保形式关系仍非零。于是实际 $\#$ 原列支撑至少 $r+1$。与第 2 节相同的阈值计数得到
$$
 \sum_{\text{活跃主元 }d}d+\sum_{d\in\mathcal D}d\ge N^2/4 .
$$
当 $sB\le N^2/8$ 时，活跃主元的欧拉权重至少 $N^4/(64{\rm e}B^2)$，而 $G$ 的系数维数 $k\le o+s$。若 $s\le\epsilon\min(T,B)$ 且 $\epsilon\le1/2$，则 $k\le3T/2$，故 (2)（用 $H=0$）给
$$
 D\ge\frac{T N^4}{256{\rm e}\,B^2(o+s)}.
$$
在 $D\le C TB,\ N\gg B,\ p^2>B,\ T\ge p$ 下，取仅依赖 $C$ 和 $N/B$ 下界的足够小的 $\epsilon$，该不等式矛盾。因此精确有理匹配至少要用 $\Omega(\min(T,B))$ 个非主元紧致轴。特别地 $T=p^\nu,\nu\ge2$ 时，这个数是 $\Omega(B)$。这个结论排除少量轴的精确修补，尚不限制使用稠密非主元族的可能抵消，也不直接给模 $p^P$ 的深层下界。

## 5. 单轴主元匹配及精度

以下才额外要求每个 $d=pb\in\mathcal O,\ b>1$ 对应的 $b$ 都在所选主元内，并且短平方次数 $D-n_d\ge pT-1$，其中 $n_d=T\varphi(d)$，$T=p^\nu,\nu\ge1$。有理主元可包含所有这些 $b$。因为所有 $p$-单位小尺度 $b\le B/p$ 的子族向下封闭，Jordan 列在该子族上继承原列满秩，可以延拓为紧致主元基。需要整基的步骤须另用静态整归一化，不能从此有理事实推断。

给定任一整数值边界多项式 $F$，可在线性且整的方式下用短输入 $f$ 精确拟合真紧致主元 $b$ 的全部值。带符号 $b$ 根模 $pT$ 的每类至多两个，因为乘 $b$ 后点差绝对值小于 $2bT<2pT$。碰到两个点时，高位商模 $p$ 互异。完全低块 Lucas 基加至多一次高位多项式可在物理次数 $2pT-1$ 内模 $p$ 满射，故整地右逆，再取偶部，得到所需的 $f$。真模型需要拟合 $F/Q_d$ 在这些根上的值，$Q_d$ 在紧致平方上是单位，仍可取同一个整数值插值方法。写两种模型的匹配多项式为 $g=f$ 或 $g=Q_d f$，则 $\deg_Yg\le D$，并且 $g$ 属于相应的自身短轴。

以主元 $b$ 的单位坐标 $e_b$ 记 $w_d=J_{\mathcal P}^{-1}J(d)$。在相应关系 $A_i$ 模掉后，
$$
 w_d F\equiv w_d(F-g)\equiv(w_d+e_b)(F-g)\pmod{A_i},
$$
因为 $e_b(F-g)\in K_{\mathcal P}\subset K$。因此所有复合轴剩余项及纯 $p$ 轴均有 $V[Y]_{\le D}$ 中的代表。若各 $F$ 从高次数边界像中选，映射 $F\mapsto F-g$ 在每轴有理单射。次数模型的短轴与纯高次数空间相交为零，真模型的短轴因低投影整可逆也同样。各剩余方向是 $V$ 的一组基，所以只模紧致主元根核，联合剩余项保有全部有理秩。完整关系 $A_i$ 仍可能消掉它们。第 4 节给出只用紧致非主元核尝试精确消去时的进一步必要条件。

最后假定静态整格 $L=L_c$，以 $\mathcal E=L\otimes\Lambda_D$ 及 $M=C(H)$ 记完整像。若 $p^E\mathcal E\subset M$，且 $w_d+e_b$ 在归一整坐标中被 $p^{\lambda_d}$ 整除，主元匹配是整数值格线性映射，便有
$$
F\in p^{(P+E-\lambda_d)_+}\Lambda_D
\quad\Longrightarrow\quad
(w_d+e_b)(F-g)\in p^P M .
$$
所以联合边界比较在该轴只须精度 $\min(P,(P+E-\lambda_d)_+)$，纯 $p$ 轴仍用 $P$。不假定统一 $E$ 时，可以先投到 $\mathcal E/(p^PM+p^{P+J}\mathcal E)$。从 $M/p^PM$ 的投影核在每个有限自由像 Smith 轴 $e_i$ 至多贡献 $\min(P,(e_i-J)_+)$ 层，故可用 $J$ 替换 $E$，再收 $J+1,\ldots,J+P$ 层的完整紧致尾部。缺秩轴在这项核中没有贡献，按无限指数上估也成立。这个深度折扣是整值的。若静态赋值折扣仅为 $o(P)$，它自身不会在 $P\asymp TB$ 改变主阶。

## 6. 允许全部非主元之后的有理维数入口

令 $u=|\mathcal S|-r$，$Z_c=\sum_{p\nmid d}\varphi(d)$，$Z_o=\sum_{p\mid d}\varphi(d)$。设 $D\ge\max_{p\nmid d}T\varphi(d)-1$，记 $\mathcal N_c(D)$ 为把自身轴置零后，既消元又在全部真紧致根上消零的有理多项式空间。在全部紧致根核空间上取消元像 $K$。每条紧致标量评价有理满射，由精确根数及维数公式得
$$
\operatorname{codim} K=T Z_c-(u-o)(D+1)+\dim \mathcal N_c(D).
$$
于是一个实际匹配边界子空间 $\mathcal D_\partial$ 若满足 $\dim\mathcal D_\partial>\operatorname{codim}K$，便必然存在非零有理抵消。这个入口需要使用完整紧致根核，因而允许第 4 节所需的多条非主元轴。

例如，若 $\mathcal N_c(D)=0$ 且 $u(D+1)\ge T(Z_c+Z_o)$，自由的 $V[Y]_{\le D}$ 与 $K$ 的交至少有 $TZ_o$ 维。在相同条件下，对实际边界只能用第 5 节得到 $\dim\mathcal D_\partial=\sum_{p\mid d}\min(n_d,D-n_d+1)$。这个数至多为 $o(D+1)-TZ_o$，当 $u(D+1)=T(Z_c+Z_o)$ 时，右边刚好等于 $\operatorname{codim}K$。所以仅用平衡点的维数，无法推出真实边界一定发生抵消。还需估计实际方向交叠，或在可行的次数增量内改善秩。
