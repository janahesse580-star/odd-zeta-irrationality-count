# 保留自身轨道的真实低次余项

设有限尺度族 $\mathcal S\subseteq[2,B]$ 对大于 $1$ 的约数封闭。固定奇素数 $p$、窗宽 $T=p^k$、同一组互异奇消元指数 $I$ 和平方次数 $D$。记 $n_d=T\varphi(d)$，假定 $D\ge\max_{d\in\mathcal S}n_d$。在固定 $\mathcal S,p,I$ 及 $D=O_{\mathcal S}(T)$ 时，下面把真实相对紧致商归约到个别次数 $<n_h$ 的联合余项，并保留所有 $p$ 倍数原尺度的自由多项式。由归约引入的截顶长度误差为 $O_{\mathcal S,p,I}(T)$，一致于截顶精度。另证所有真实自身根因子在精度 $p^{k+3v_p(d)}$ 内可代为 $1$（$p\ge5$）。

## 1. 按约分分母变换原坐标

令 $\Lambda_D$ 为在 $Y=x^2$、$x\in\mathbb Z_p$ 上整值、次数至多 $D$ 的多项式格。原坐标记为 $P_m\in\Lambda_D$，并换成
$$
R_d=\sum_{\substack{m\in\mathcal S\\d\mid m}}P_m,\qquad d\in\mathcal S.
$$
整除关系按递减排列时是单位三角变换，所以保持整个整值格。约分分母 $d$ 的全部真实观察就是对 $R_d$ 的标量评价。由于 $m^i-1=\sum_{d\mid m,d>1}J_i(d)$，消元条件成为
$$
C(R)=\sum_{d\in\mathcal S} J(d)R_d=0,\qquad J(d)=(J_i(d))_{i\in I}.
$$

记环境格 $E=\bigoplus_d\Lambda_D$，紧致和自身的观测映射分别为 $A,B_{\rm o}$，其核为 $H=\ker A$、$U=\ker B_{\rm o}$。每个轨道只限制一条新坐标。紧致轨道 $p\nmid d$ 的消零空间是其真根因子 $Q_d^\#$ 的整数值倍数，带有 [上一轮标量除法](odd-zeta-count-round42-elimination.md) 的固定分母代价。对自身轨道 $p\mid d$，用常数项为 $1$ 的真根因子
$$
Q_d(Y)=\prod_{\substack{1\le j\le dT\$j,d)=1}}\left(1-\frac{d^2Y}{j^2}\right).
$$
它在紧致平方上是单位，故自身轴的消零空间**恰好**是 $Q_d\Lambda_{D-n_d}$。这里的倍数条件来自真实非紧致根，而整值性可在紧致域上除以单位，所以无需为非紧致根作整值除法。

记相对紧致商为
$$
\mathcal R=A(\ker C)/A(U\cap\ker C).
$$
由新坐标的分离，令所有自身坐标为零也能实现 $A(E)$，即 $A(U)=A(E)$。因此有精确整同构
$$
\mathcal R\simeq
\frac{C(U)\cap C(H)}{C(U\cap H)}. \tag{1}
$$
证明是对 $y\in A(\ker C)$ 取任意 $u\in U$ 满足 $A(u)=y$。因为 $y=A(z)$ 可取 $C(z)=0$，有 $C(u)=C(u-z)\in C(H)$。换取 $u$ 只改变 $C(U\cap H)$ 中的项。若类为零，可从 $u$ 减去一个 $U\cap H$ 的向量使 $C(u)=0$，这给出同构的核。对任意 $C(u)=C(h)$ 属于交，向量 $u-h\in\ker C$，因此映射满射。论证允许完整紧致像未饱和。

## 2. 同时压缩交的两侧

取 $r=|I|$ 个紧致主元 $P$，对非一约数封闭。假设 $J_P=(J(h))_{h\in P}$ 可逆。实际任意互异奇指标满足此条件，因为在 $P$ 上，Jordan 列与原来 $h^i-1$ 的列只差一个整单位三角变换，后者是广义 Vandermonde 子矩阵。定义 $\widetilde C=J_P^{-1}C$，以及逐分量的余项映射
$$
\pi:G\longmapsto(G_h\bmod Q_h^\#)_{h\in P}.
$$
这里是通常多项式余项，次数严格低于 $n_h$。三格 $\mathcal A=\widetilde C(U),\mathcal B=\widetilde C(H),\mathcal Q=\widetilde C(U\cap H)$ 都含子格
$$
M_0=\bigoplus_{h\in P} e_h Q_h^\#\Lambda_{D-n_h},
$$
因为在真实轨道坐标里可只保留一条紧致主元消零轴，其它轴全零。$M_0\subseteq\ker\pi$。另一方面，存在与 $k$ 无关的常数 $a$，使 $p^a x\in M_0$ 对全部 $x\in\widetilde C(E)\cap\ker\pi$ 成立。先用固定的 $p$ 幂清除 $J_P^{-1}$ 的分母，再用上一轮的紧致整值除法反向界即可。

于是自然映射
$$
\frac{\mathcal A\cap\mathcal B}{\mathcal Q}
\longrightarrow
\frac{\pi\mathcal A\cap\pi\mathcal B}{\pi\mathcal Q} \tag{2}
$$
的核与余核都被 $p^a$ 杀掉。对核，被 $\pi$ 送进 $\pi\mathcal Q$ 的元素减掉一个 $\mathcal Q$ 代表后在 $\ker\pi$，再乘 $p^a$ 即可。对余核，若一个余项同时取自 $a_0\in\mathcal A,b_0\in\mathcal B$，其差在 $\ker\pi$，故 $p^a(a_0-b_0)\in M_0$。于是 $p^a a_0$ 已在原交中。这给出论证。各格或其子商所需的生成元数为 $O_{\mathcal S,p,I}(T)$，故 (2) 核余核的长度都是 $O_{\mathcal S,p,I}(T)$。再对两模取模 $p^P$ 的商，长度差仍有同阶上界，且不依赖 $P$。

具体的 $\pi\mathcal Q$ 只需非主元列。在轨道 $d\notin P$ 上的自由输入次数为 $D-n_d$，乘真正 $Q_d$ 后，以列 $J_P^{-1}J(d)$ 同时送到各主元余项。对于自身列，使用上节无分母损失的方式；对于各紧致列，使用固定分母代价的真根核。所有主元轨道自身的消零列被 $\pi$ 消去。若只把这一低端目标估成环境格，余项坐标数是 $\sum_{h\in P}n_h$。输入维数与此数之差为
$$
\sum_{d\notin P}(D-n_d+1)-\sum_{h\in P}n_h
=(|\mathcal S|-r)(D+1)-T\sum_{d\in\mathcal S}\varphi(d).
$$
因此保留真实自身自由度后，冻结 $p$ 倍数原坐标时额外损失的维数不再出现。联合低次余项的整值秩仍须处理，维数恒等式本身不给满射。

在六素数权截断可沿用上一轮向下封闭的 $p$ 单位主元。对上一轮的 $.43$ 参数及给定大素数范围，仍可取 $n_h\le .214BT$ 且 $\sum_{h\in P}n_h<(.0443+o(1))TB^2$。固定分母成本不在 $p,B$ 同时增长时自动一致，故本归约本身尚未给出计数提阶。

## 3. 全部自身因子的统一同余

令 $d=p^a b$，$p\nmid b$、$a\ge1$，并置 $n=k+a$。在 $1\le j\le dT$ 且 $(j,d)=1$ 的分子集合里，每个模 $p^n$ 的单位类恰出现 $\varphi(b)$ 次。这是因为同一类的 $b$ 个代表在模 $b$ 下遍历全部类。令
$$
S_m=\sum_{\substack{1\le j\le dT\$j,d)=1}}j^{-2m}.
$$
对所有 $m\ge1$，$v_p(S_m)\ge n-1$。完整单位和从层 $n-1$ 提升到层 $n$ 时，对每个代表的 $p$ 个提升作一阶展开模 $p^n$。含 $\sum_{t=0}^{p-1}t$ 的一阶项模 $p^n$ 消失，故完整和同余于下层单位和的 $p$ 倍，归纳即可。若 $p-1\nmid 2m$，乘一个单位使 $g^{-2m}\not\equiv1\bmod p$，置换单位类后还得到 $v_p(S_m)\ge n$。

形式对数满足
$$
\log Q_d(Y)=-\sum_{m\ge1}\frac{d^{2m}S_m}{m}Y^m.
$$
对 $m\ge2$，有 $2am+n-1-v_p(m)\ge n+2a$。当 $p\ge5$ 时，$m=1$ 也因改进的单位和界得到 $n+2a$。指数化不降低此公共赋值。因此
$$
Q_d(Y)\equiv1\pmod{p^{k+3a}}\quad(p\ge5),\qquad
Q_d(Y)\equiv1\pmod{3^{k+3a-1}}\quad(p=3).
\tag{3}
$$
这些是多项式逐系数同余。相应精度内，在低次矩阵的自身输入上可用相同次数的未乘因子多项式，$\mathbb Z_p$ 平方上的评价同余得到保留。该同余深度只随 $k=\log_p T$ 增长。

## 4. 较高奇指数下的自身列局部化

记 $i_{\min}=\min I$，令 $e\ge0$ 使 $p^eJ_P^{-1}$ 整。若 $d=pb$、$b>1$、$p\nmid b$ 且 $b\in P$，则
$$
J_P^{-1}J(pb)\equiv -e_b\pmod{p^{i_{\min}-e}}.
$$
因为 $J_i(pb)=(p^i-1)J_i(b)$。同理对 $a\ge2$，$J_P^{-1}J(p^a b)$ 的所有系数被 $p^{(a-1)i_{\min}-e}$ 整除。这也适用于 $b=1$，约定 $J_i(1)=1$。对 $d=p$ 本身，所得恒定向量不对应紧致轴 $e_b$，应单独保留。

若 $D-n_{pb}\ge n_b-1$，则对任一 $F\in\Lambda_D$，可取 $q\in\Lambda_{D-n_{pb}}$ 及与 $T$ 无关的固定 $s$，使
$$
\pi\!\left(J_P^{-1}J(pb)\,p^sF\right)
\equiv
\pi\!\left(J_P^{-1}J(pb)\,Q_{pb}q\right)
\pmod{p^{\,i_{\min}-e}\pi(\Lambda_D^r)} \tag{4}
$$
（假设 $i_{\min}>e$）。只须在整条 $b$ 轨道上插值 $F/Q_{pb}$，乘固定的 $p^s$ 消除标量 cardinal 的代价。自身因子在紧致平方上为单位，所以这些数据整。第 $b$ 个余项由精确插值变为零；其余分量由上述 Jordan 系数同余控制。对于六素数权截断及大素数 $p$，通常 $b\le B/p$ 自动落在低主元区，并且 $n_b+n_{pb}=Tp\varphi(b)\le cBT$。

(4) 控制的是低余项环境格中的同余。把环境格换成未饱和的相对商会改变截顶条件。这里还没有从固定的低精度推出随窗宽线性增长的估值。

## 5. 连续高奇指标下，复合自身轴在环境截顶中消失

合用[连续奇指标的整主元构造](odd-zeta-count-round43-elimination.md)和两位 Lucas 插值。取该节的六素数权截断与向下封闭主元 $P$，$B^{1/2+\epsilon}\le p\le B^{1-\epsilon}$，$D\ge .435BT$。允许原指标向后补到 $r'=((p-1)/2)h+t$；这里的消元映射施加全部补后指标。记 $i_0$ 为起始奇指标，并假设 $L=i_0-h\ge1$。设 $\mathcal C=\widetilde C(E)$，沿用上文 $\mathcal B=\widetilde C(H)$、$\mathcal Q=\widetilde C(U\cap H)$。则在环境截顶
$$
\mathcal C/(\mathcal Q+p^L\mathcal C)
$$
中，$\mathcal B$ 的像只需自身分母 $p$ 生成，故最多有 $(p-1)T$ 个生成元。真实相对商通过 (1) 映到这一环境截顶的像，长度也至多 $L(p-1)T$。

证明如下。连续指标的归一化行变换 $S$ 满足 $p^h S$ 整，且 $SJ_P$ 是单位方阵，后者由向下封闭主元上的原列到 Jordan 列的整单位三角变换得到。各原尺度列在 $S$ 下整：对 $p$ 单位这是纤维归一化，对 $p$ 倍数使用 $i_0>h$ 及常数列 $SE_1$ 整。因此 $\mathcal C=\Lambda_D^{r'}$，且上一节的 $e$ 可取 $h$。所有复合自身分母都是 $pb$ 且 $2\le b\le B/p$，因为 $p^2>B$。这样的 $b$ 必在主元基区，且 $w_{pb}:=J_P^{-1}J(pb)\equiv-e_b\pmod{p^L}$。

给定 $F\in\Lambda_D$，在全部带符号真 $b$ 根上插值 $F/Q_{pb}$。这些数据为整且为偶。带符号根模 $pT$ 互异，因为乘 $b$ 后根差为非零整数，绝对值 $<2bT<pT$。完整 Lucas 基 $\binom{x}{j}$、$0\le j<pT$，在模 $pT$ 的剩余类上给单位三角模 $p$ 评价矩阵。因此可在物理次数 $pT-1$ 内整值精确提升，再取反射平均。对充分大的 $B$，由 $n_{pb}\le .43BT$、$p/B\to0$ 得 $pT-1\le 2(D-n_{pb})$，所以所得偶多项式是 $q\in\Lambda_{D-n_{pb}}$。此时 $G=F-Q_{pb}q$ 在真 $b$ 根上精确为零，故 $e_bG\in\mathcal Q$。又 $w_{pb}Q_{pb}q\in\mathcal Q$，所以
$$
w_{pb}F=w_{pb}Q_{pb}q-e_bG+(w_{pb}+e_b)G\ \in\ \mathcal Q+p^L\mathcal C.
$$
从 $\mathcal B=\mathcal Q+\sum_{p\mid d}w_d\Lambda_D$ 得仅余 $d=p$ 的像。$Q_p\Lambda_{D-n_p}$ 是到真 $p$ 根的有理评价之核，故在 $\Lambda_D$ 内饱和，余商自由秩为 $n_p=(p-1)T$。这给生成元与长度界。原相对商映射的核可能包含落入 $p^L\mathcal C+\mathcal Q$ 的非平凡类，实际 Smith 截顶还需要饱和控制。

## 6. 小网格校验

配套校验器对 228 组自身分母和完整窗宽复算逐系数同余，其中 174 组在下一层已不成立。另以同一真实约分根网格验证 (1) 和 (2)，在这些算例中用整系数多项式子格和单位主元，因而余项没有消去分母。对于尺度 $\{2,3,5,6,10\}$、$p=5$、$T=5$、$D=21$，直接紧致观测和两种消元商的截顶 Smith 计算都给长度 53，消元目标由 44 个多项式系数缩为 15 个真余项系数。这个有限算例只涉及所用的整系数子格；上面的整同构与有界代价归约适用于整个整数值格。
