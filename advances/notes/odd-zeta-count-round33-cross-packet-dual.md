# 次数截断后的跨平方类整除

取一个奇素数 $p>B$，其处所有有理轨道方向的分母为单位，且每行方向可取为原始的 $\ell_i\in(\mathbb Z_p^u)^*$。平方根点 $y_i=x_i^2\in\mathbb Z_p$ 在有理数域两两不同；其模 $p$ 的平方类可以重合。记 $R$ 为所选根行数。以下公式应用于原素数主带中任一已经选取的独立行集合。该主带内阶乘块与整单项式换基为单位，故两者的最大子式内容相同。

## 整留数配对

写 $\Phi(Y)=\prod_i(Y-y_i)$、$\Phi_i(Y)=\Phi(Y)/(Y-y_i)$。在次数小于 $R$ 的正、对偶向量多项式上，用配对
$$
\beta(P,Q)=[Y^{-1}]\,P(Y)\cdot Q(Y)/\Phi(Y).
$$
单项式基中该配对反三角，反对角均为单位，故是 $\mathbb Z_p$ 上的完美配对。它满足
$$
\beta(P,\ell_i\Phi_i)=\ell_i(P(y_i)).
$$
当 $D<R-1$ 时，次数不超过 $D$ 的正方的正交补恰为对偶多项式的低次数格 $U=\{Q:\deg Q\le R-D-2\}$。包含方向由次数给出，等号由反三角配对给出。因而原截断根评价的转置像在对偶侧是以下格 $L$ 投影到 $E/U$ 后的像：
$$
E=(\mathbb Z_p^u)^*[Y]_{<R},\qquad
L=\sum_i \mathbb Z_p\,\ell_i\Phi_i.
$$
原截断矩阵行秩满 $R$ 当且仅当这个投影保持格的有理秩。此时写 $S=L^{\rm sat}=(L\otimes\mathbb Q_p)\cap E$。由 Lagrange 插值，它也可写成
$$
S=\{Q\in E:Q(y_i)\in\mathbb Q_p\ell_i\text{ 对每个 }i\}.
$$
它是一个秩 $R$ 的原始格。由于模 $p$ 不同的类的 $\Phi_c$ 彼此整互素，关于这些整多项式的 CRT 在 $\mathbb Z_p$ 上有效。在完整次数 $R-1$ 时整个评价格正好分解成各包的完整评价格。因此 ${\rm length}(S/L)$ 是所有单包的最大子式内容赋值之和。

## 各阶余量的精确恒等式

令 $e_1,\ldots,e_R$ 为 $S\hookrightarrow E/U$ 像格各 Smith 指数。原截断矩阵的总内容为单包内容加上 $\sum_i e_i$。对每个正整数 $k$，都有
$$
 \sum_i\min(k,e_i)
 =\log_p\left|
 \big((S+p^k E)/p^kE\big)\cap\big((U+p^k E)/p^kE\big)
 \right|.
$$
右边是 $S/p^kS\to(E/U)/p^k(E/U)$ 的核的基数，因为 $S$ 是原始的。对相邻 $k$ 取差，得到每一层的跨包额外赋值。这里需要使用真实饱和格的模 $p^k$ 像。若仅检验 $Q(y_i)\equiv \ell_i c_i\pmod {p^k}$，会允许不能提升到饱和格的伪解。

更适合精确复算的形式，是取每个方向 $\ell_i$ 的整线性补坐标 $\pi_i$，即原始的商映射到 $(\mathbb Z_p^u)^*/\mathbb Z_p\ell_i$，并令
$$
A_\perp:E\longrightarrow \bigoplus_i(\mathbb Z_p^u)^*/\mathbb Z_p\ell_i,
\qquad Q\longmapsto(\pi_i Q(y_i))_i .
$$
若 $\ell_i$ 的第 $b$ 坐标为单位，可取第 $j\ne b$ 输出为 $Q_j(y_i)-(\ell_{i,j}/\ell_{i,b})Q_b(y_i)$。则 $S=\ker A_\perp$，并有整格同构
$$
 E/(U+S)\ \simeq\ A_\perp(E)/A_\perp(U).
$$
左边的扭子正是跨包内容。右边先对 $A_\perp(E)$ 作 Smith 整化，再把 $A_\perp(U)$ 表示到这个已生成的格中，即可得到各阶 $e_i$ 的非零部分，无需假设原矩阵为方阵。若 $u(D+1)=R$，两个互补评价像等秩，此时跨包总量也等于
$\nu_p(A_\perp(U))-\nu_p(A_\perp(E))$。一般情形后者是一个下界，因为第一个内容在整个自由输出格中计算；精确式需要上述相对格。

## 使用范围

这是对 $p^k$ 各层均有效的整配对，适用于与旧 Hermite 对偶相同的节点，但不把 $p$-进归一化旗标当成只有第一阶的信息。它不能从 $\bmod p$ 秩亏推出整个跨包内容的上界：例如对不同模 $p$ 的四中心、二维方向 $(1,t_i)$ 和一次多项式，取 $y_i=t_i$ 再只把最后一个 $y_i$ 改为 $t_i+p^j$。前三行的三列 Vandermonde 子式为单位，后行补上唯一缺失方向，行列式恰有赋值 $j$。每个包的旧信用仍为零，而跨包层数随 $j$ 任意变化。这个模型不是当前受限高度的全分格；实际可用的跨包主项仍需对其特殊分数节点估计。
