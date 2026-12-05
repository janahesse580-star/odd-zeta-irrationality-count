# 五尺度零容量族的精确第三层

沿用[第 40 轮](odd-zeta-count-round40-hankel.md)的 $p=5$、尺度 $2,3,5,6,10$、消元指标 $3,5$。设 $T=5^k$、$U=T/5$、$D=\lceil13(T+2)/3\rceil$、$a=2(D-4T)$。真实根矩阵及纯截断模型在所需精度模 $125$ 相同，完整紧致像整满射。这两项均由第 40 轮证明。记 $N_i$ 为相对 Smith 指数至少 $i$ 的个数，则对 $k\ge4$，
$$
\boxed{N_3=
\begin{cases}
(U-59)/6,&k\text{ 偶},\\
(U-61)/6,&k\text{ 奇}.
\end{cases}}
$$
特别地，$T=625$ 的前三层是 $104,95,11$，$T=3125$ 的前三层是 $520,510,94$。相对指数恰为二的分别是 $84,416$ 个。本结论只使用到模 $125$ 的转移。

## 已知两层与左提升

每个紧致实根行归一化到自由坐标 $C$ 的系数精确为 1。用物理整数变量 $J=6x=r+Tz$，其中 $0\le r<T$，把两短坐标和自由坐标的最高位块写成 $A(r),B(r),C(r)=C_8(r)$。自由坐标的 $C_0,\ldots,C_7$ 块在模 5 下是任意圆盘函数。各圆盘的十个 $z$ 在 $-6,\ldots,5$ 内，由 $6\nmid r+Tz$ 决定。局部类型根据 $rT\bmod6$ 分成坏类 B（余数 $0,1$）、X（余数 $2,5$）、Y（余数 $3,4$）。消去八个低自由块以后，三个最高块的模 5 右核分别为 $A+B-C=0$、$\langle(2,4,1)\rangle$、$\langle(0,0,1)\rangle$。

坏圆盘的额外左关系 $\lambda_r$ 是十点上消失到 $z$ 次数 8 的精确 Lagrange 行，整归一化到模 5 等于五对同余 $z$ 值按差商求和。它关于圆盘中心奇对称。依第 40 轮，它也精确消去 $A,B$ 的高位常量，且其在 $z$ 倍的两方向和 $z{z-1\choose8}=9{z\choose9}$ 的三个权重分别模 5 为 $1,1,-1$。模 5 左核由坏圆盘的 $\lambda_r$ 组成。偶子空间中，$r\leftrightarrow T-r$ 使其左系数 $\alpha(r)$ 取反，$r=0$ 的系数为零。

写 $r=u+Uw$，$0\le u<U$，$w\in\{0,1,2,3,4\}$。第 40 轮的一次提升配对是
$$
\sum_{r\ {\rm B}}\alpha(r)\,\partial_w(A+B-C)(r).
$$
一次提升的右空间可写成 $A=2C+G,\ B=4C-G$（模 5），其中 $C$ 在 Y 上为零，$G$ 在 X 与 Y 上为零，低位 Mahler 次数至多 $a$。在整数代表中取 $A=2C+G,\ B=-C-G$，使 $A+B-C=0$ 精确成立；八个低自由块分别提升其由局部右核确定的模 5 值。

对 $Q$ 为 5 的幂，记 $\mathcal B_d(Q)$ 为 Mahler 次数至多 $d$ 的模 5 取值码。Vandermonde 恒等式
$$
\sum_{r=0}^{Q-1}{r\choose i}{Q-1-r\choose j}={Q\choose i+j+1}
$$
给出 $\mathcal B_d(Q)^\perp=\mathcal B_{Q-d-2}(Q)$。令 $b=T-a-2$。写导数的转置为
$$
h(u,w)=\sum_{\substack{v\ {\rm B}\\v\ne w}}\frac{\alpha(u,v)}{v-w}
$$
（此式亦由次数 $\le4$ 的基值函数 $1-(X-w)^4$ 求导）。左侧可提升到模 25 的充要条件，是存在 $\omega\in\mathcal B_b(T)$ 满足 $\omega|_{\rm Y}=h|_{\rm Y}$。这来自对支撑在 Y 且属于 $\mathcal B_a(T)$ 的一次右核坐标 $A+B-C$ 取正交补。$\omega$ 唯一，因为第 39 轮周期插值使 $\mathcal B_a(T)$ 在四个余类 ${\rm B}\cup{\rm X}$ 上满射。偶子空间取 $\omega$ 为偶函数。

对每个非 Y 圆盘选左行 $\mu_r$，使其消掉模 25 的低八个自由块的局部高位基函数 ${z\choose j}$（$j<8$），且其在局部最高三个方向上的模 5 权重为 $(1,1,-1)$。局部右核描述及低八块的满秩允许选择，整提升时用满秩低块修正一位。于是
$$
\Lambda=\sum_{r\ {\rm B}}\alpha(r)\lambda_r-
5\sum_{r\notin {\rm Y}}(h-\omega)(r)\mu_r
$$
是模 25 左提升。上述构造先在双边完整模型完成后取偶部分，因 2 是单位，投影不影响配对。若 $M$ 是压缩评价矩阵，第三层由模 5 配对 $\Lambda M\widetilde x/25$ 定出，其中 $\widetilde x$ 提升一次右核。对 Smith 对角矩阵直接计算，这个配对的左零空间维数恰为 $N_3$；改变任一合法左提升不改变它在一次右核上的值。

## 模 125 精确按 $u$ 分解

置 $R(s)=\sum_{i=1}^4{5\choose i}s^i/5$。有
$$
(1+t)^T=1+t^T+5R(t^U)+25R_2(t)\pmod{125},
$$
其中 $R_2$ 为整多项式。非 $iU$ 的中间项的估值至少 2，由 ${T\choose j}=(T/j){T-1\choose j-1}$ 得到。对 $iU$ 项，逐次使用 ${5n\choose5m}/{n\choose m}\equiv1\bmod25$，其证明是每块单位乘积 $\prod_{j=1}^4(5v+j)\equiv24\bmod25$。由于 ${5\choose i}$ 本身含一层 5，所写的一次修正在这些指数上精确至模 $125$。

对 $(1+t)^{r+Tz}$ 展开，所需四项是 $(1+t)^r$ 乘以
$$
(1+t^T)^z+5zR(1+t^T)^{z-1}
+25zR_2(1+t^T)^{z-1}
+25{z\choose2}R^2(1+t^T)^{z-2},
$$
这里 $R=R(t^U)$，负 $z$ 用形式幂级数解释。对坏圆盘的 $\lambda_r$，首项精确消失。考虑 $R_2$ 的 $t^j$ 项及目标低位下标 $i$。若 $j>i$，高位块至少降一，故短坐标没有该项，自由块上 $z{z-1\choose b-1}$ 的次数至多 8。若 $j\le i$，高位块不变，只有最高三个方向的权重 $(1,1,-1)$ 可在除以 25 后出现，并被整数提升中的 $A+B-C=0$ 消掉。一次 $R$ 项用同样的高位计算，对自由低八块精确消失，最高块在所取提升后的系数分别是 $2c_A-c_B+c_C,c_A-c_B$，其中 $(c_A,c_B,c_C)\equiv(1,1,-1)\bmod5$。二者都含一层 5，所以在除以 25 后只需要低位系数模 5。$R^2$ 项也只需要低位系数模 5。低位下标在这些项中只发生 $U$ 的整数倍偏移，Lucas 公式
$$
{u+Uw\choose v+\ell U}\equiv{u\choose v}{w\choose\ell}\pmod5,\qquad 0\le v<U,
$$
恰给出固定 $u$ 的局部模型 $J'=w+5z$ 中的转移。对 $\mu_r$ 模 25，只需常数项与一次 $R$ 项。低八块原项被消掉；最高块和一次 $R$ 项在除以 5 后仍只需要低位系数模 5，理由同上。

因此全局除以 25 的配对是下式对 $u$ 求和，所有 $\Phi,\Psi$ 都可在 $J'=w+5z$ 的局部模型精确计算：
$$
\sum_{v\ {\rm B}}\alpha(v)\Phi_v-
\sum_{w\notin{\rm Y}}\bigl(h(w)-\omega(w)\bigr)\Psi_w,\qquad
\Phi_v=\lambda_v M\widetilde x/25,\quad
\Psi_w=\mu_w M\widetilde x/5.
$$
本分解保留了根方向系数模 $125$ 的实际值。它也解释了局部模型只需三次的 $A,B$、自由最高块上的三次 $C$，及自由低八块按 $w$ 的四次插值。

从工作区根目录运行 `python -B advances/checks/odd-zeta-count-round41-hankel-check.py`。检查器借用同目录的第 40 轮检查器，精确验证十二个相位、两类反射、两个右坐标的局部配对及公式在 $k=4,5,6$ 的代入值。

## 十二相位的小矩阵

令 $a_3=a-3U$ 及 $b_1=b-U=4U-a-2$，故 $a_3+b_1=U-2$。左侧 $\omega(u,w)=\omega_0(u)+w\omega_1(u)$，其中 $\omega_0$ 任意而 $\omega_1\in\mathcal B_{b_1}(U)$。右侧 $C$ 是 $w$ 的三次多项式，三次单项式系数 $C_3\in\mathcal B_{a_3}(U)$，低次项只受在 Y 消失的条件约束。

下表取 $U\equiv1\bmod6$，另一种 $U\equiv5$ 将 $u$ 换成 $-u\bmod6$。左基在 $(\alpha_{\rm B},\omega_0,\omega_1)$ 的坐标序中按基五编码由小到大选取首个独立向量，满足 $h|_{\rm Y}=\omega|_{\rm Y}$。右基是 $\prod_{y\ {\rm Y}}(w-y)w^j$，按 $j$ 递增。各条矩阵删去最后一列后，左核是一条直线。下表的行 $\ell$ 给出该直线在原左坐标中的向量，并归一化为与最后一列配对取 1。精确计算可运行同目录的 checker。

| $u\bmod 6$ | 类型序列 | $C$ 配对矩阵 | $\ell$ | $\eta=\ell_{\omega_1}$ |
| --- | --- | --- | --- | --- |
| 0 | BXYYX | $[0,4]$ | $(4,0,4)$ | 4 |
| 1 | XYYXB | $[0,4]$ | $(4,4,4)$ | 4 |
| 2 | YYXBB | $\bigl[\begin{smallmatrix}2&3\\1&3\end{smallmatrix}\bigr]$ | $(4,0,3,4)$ | 4 |
| 3 | YXBBX | $\bigl[\begin{smallmatrix}3&0&1\\3&3&1\\2&0&2\end{smallmatrix}\bigr]$ | $(2,2,0,2)$ | 2 |
| 4 | XBBXY | $\bigl[\begin{smallmatrix}3&2&4\\3&0&3\\4&3&1\end{smallmatrix}\bigr]$ | $(2,2,2,2)$ | 2 |
| 5 | BBXYY | $\bigl[\begin{smallmatrix}2&0\\2&4\end{smallmatrix}\bigr]$ | $(0,4,1,4)$ | 4 |

若坏圆盘数为一，$G$ 是支撑仅于一点的三次多项式，故为零。若坏圆盘数为二，$G=G_3(u)\prod_{w'\notin{\rm B}}(w-w')$。精确代入上表的归一化行，对三次系数为 1 的 $G$ 所给配对等于 $\eta$。于是自由标量左行 $v(u)\ell$ 的 $G$ 配对为 $\omega_1(u)G_3(u)$，其中 $\omega_1=\eta v$。

偶性可直接从表检查。对 $u\ne0$，反射令 $u'=U-u$ 及 $w'=4-w$，左侧的坏类系数反序取负，而 $(\omega'_0,\omega'_1)=(\omega_0+4\omega_1,-\omega_1)$。表中的归一化行正好对应 $v(u')=-v(u)$。对 $u=0$，坏类只在 $w=0$，故其系数为零，偶性也强制 $\omega_1(0)=0$，从而 $v(0)=0$。右侧三次系数 $C_3,G_3$ 都是 $u$ 的奇函数，来自 $w$ 的反射斜率 $-1$。

## 全局精确维数

在右侧令 $C_3=0$，可独立测试所有相位的低次 $C$（在一对反射圆盘中只需选一个）。所以左核的局部形式必须为 $v(u)\ell$，其中 $v$ 奇且 $\eta v\in\mathcal B_{b_1}(U)$。任意奇的 $C_3\in\mathcal B_{a_3}(U)$ 都可得到，因为各相位至多两个 Y 点，可逐圆盘用低次项修正，随后取偶部。由此第三层左核必须且只需 $v\in\mathcal B_{b_1}(U)$；事实上 $G$ 配对自动为零，因为它是 $\langle\eta v,G_3\rangle$，其中 $G_3\in\mathcal B_{a_3}(U)$。

记 E 为两个 $\eta=2$ 的余类，补集上 $\eta=4$。上述双条件等价于 $v\in\mathcal B_{b_1}(U)$ 且 $v|_{\rm E}=0$。证明是 $v1_{\rm E}\in\mathcal B_{b_1}(U)$ 与在 E 上满射的 $\mathcal B_{a_3}(U)$ 正交；这里使用第 39 轮的周期插值及 $a_3\ge\lceil U/3\rceil$。反向包含立即成立。再由 $b_1\ge\lceil U/3\rceil$，限制 $\mathcal B_{b_1}(U)^-\to\mathbb F_5^{\rm E,-}$ 也满射，取奇部即可。E 在反射下稳定且不含不动点，所以 $N_3=(b_1-|{\rm E}|)/2$。当 $k$ 偶，$U\equiv5$，E 为 $\{2,3\}$，$|{\rm E}|=(U+1)/3$，$b_1=(2U-58)/3$。当 $k$ 奇，$U\equiv1$，E 为 $\{3,4\}$，$|{\rm E}|=(U-1)/3$，$b_1=(2U-62)/3$。这给出所述公式。
