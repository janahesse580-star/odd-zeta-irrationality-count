# 紧致根的整数值插值与最大 Smith 指数

对一个固定的紧致分母集合，平方根的标量插值可以在逐个节点的层面控制所需分母。这个估计给出一个排除深层 Smith 指数的充分条件，适用于能够按方向作三角插值的紧致根系统。

## 标量插值的逐节点估计

固定素数 $p$、分母上限 $B$，并取与 $p$ 互素的分母集 $\mathcal D\subseteq[2,B]$。令 $T\ge1$，取所有 $0<x\le T$ 的约分根 $x=b/d$，其中 $d\in\mathcal D$。记根数为 $R$，$A=\sum_{d\in\mathcal D}\tau(d)$，并取 $J=\lceil\log_p(2TB^2)\rceil$。则从偶整数值多项式到平方节点的评价满足
$$
p^{4(A+1)J}\mathbb Z_p^R
\ \subseteq\
\left\{\bigl(Q(x_i^2)\bigr)_{i=1}^R:
\deg Q\le R-1,\ Q(y^2)\in\mathbb Z_p\ \text{对所有 }y\in\mathbb Z_p\right\}.
\tag{1}
$$
因此这个评价的最大 Smith 指数为 $O_B(\log_p T+1)$。

对任意剩余类 $z\bmod p^j$，分母 $d$ 的根数与 $T\varphi(d)/p^j$ 的差不超过 $\tau(d)$。这是在 $b\equiv dz\bmod p^j$ 中对 $(b,d)=1$ 作 Möbius 容斥，因为每个容斥模数都与 $p$ 互素。去掉同一个根 $x_i$ 后误差至多增一。

对该 $x_i$，取平方变量中的 Lagrange 多项式
$$
L_i(Y)=\frac{\prod_{j\ne i}(Y-x_j^2)}
{\prod_{j\ne i}(x_i^2-x_j^2)}.
$$
把分子在任意 $y\in\mathbb Z_p$ 处求值。由于每个差平方是 $(y-x_j)(y+x_j)$，只累计到模 $p^J$ 的剩余类计数，得到分子赋值至少为
$$
2T\left(\sum_{d\in\mathcal D}\varphi(d)\right)\sum_{h=1}^Jp^{-h}
-2(A+1)J .
$$
分母在 $y=x_i$ 作同一个计数即可给上界，误差项换成 $+2(A+1)J$。这里不需要估算分母的更深层，因为每个非零 $x_i\pm x_j$ 都可写成分母与 $p$ 互素、分子绝对值至多 $2TB^2$ 的分数。故 $p^{4(A+1)J}L_i(y^2)$ 在 $\mathbb Z_p$ 上整数值。对每个 $i$ 使用它，得到 (1)。

## 按方向逐层插值

设紧致方程的方向 $\ell_d$ 在固定整基下可写为 $(a_{d,1},\ldots,a_{d,u})$，并且第 $i$ 组 $\mathcal D_i$ 的方向有 $a_{d,i}\ne0$ 而 $a_{d,j}=0$ 对 $j>i$。在第 $i$ 个输入坐标上允许 $F_iQ_i$，其中 $Q_i$ 在平方变量中次数至多 $D_i$，在 $\mathbb Z_p$ 的平方上整数值，$F_i$ 在这些平方上一致为单位。这包括把自身分母的根因子作为 $F_i$，并缩短该坐标的商多项式次数的模型。若每组紧致根数 $R_i\le D_i+1$，则所有紧致方程的联合评价像包含
$$
p^E\mathbb Z_p^{R_c},\qquad
E=\sum_{i:\,R_i>0}
\left(4\left(1+\sum_{d\in\mathcal D_i}\tau(d)\right)J
+\max_{d\in\mathcal D_i}v_p(a_{d,i})\right).
\tag{2}
$$
按 $i$ 升序构造输入。每步减去前面已选坐标在本组的贡献，再逐节点除以 $a_{d,i}F_i(x^2)$。用 (1) 给剩余值插值。若先前坐标最多带分母 $p^{E_{\rm prev}}$，本步最多再损失 (2) 中的对应项。以后选取的坐标不会修改本步的组。最后统一乘 $p^E$ 即得所声明的包含。因为 $F_i(x^2)$ 是单位，其次数增长不进入所需赋值。

只要这一逐层次数容量成立，消去分母包后的相对最大 Smith 指数也至多 $E$。对固定尺度与素数，整个相对长度至多 $O_{s,B}(T\log T)$。这给出一个适用于完整根因子乘法的充分条件。稠密格中的这一条件有实质限制。例如任意 $u$ 条方向都独立且紧致轨道数比 $u$ 多 $\Omega(B)$ 时，倒数第二层至多包括 $u-1$ 条方向。最后一层必须容纳 $\Omega(B)$ 个不同分母，欧拉权重总量为 $\Omega(B^2)$，在现有 $D=O(TB)$ 次数预算下无法采用这种逐层插值。 [欧拉权重反集中](odd-zeta-count-round30-packet-rank.md)

精确复核了八组真实约分平方根的标量插值，共 183 个节点。另以含非单位方向枢轴和单位根因子的两个三角系统验证 (2)，分别包含 34 和 51 个根方程。 [核验程序](../checks/odd-zeta-count-round37-compact-cardinal-check.py)
