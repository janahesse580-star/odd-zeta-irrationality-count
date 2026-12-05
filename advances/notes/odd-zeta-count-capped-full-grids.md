# 对全分格作欧拉函数筛选的计数下界

设 $N_s$ 为 $\zeta(3),\zeta(5),\ldots,\zeta(s)$ 中无理值的个数。用全分格并在分母上端筛选高欧拉函数值，可以证明
$$
\liminf_{\substack{s\to\infty\\s\ {\rm 为奇数}}}
\frac{N_s(\log s)^{1/3}}{s^{2/3}}
\ge (K_*-\gamma)
\left(\frac{3\pi^2}{16(Z_*^2/\gamma-W_*)}\right)^{1/3}
>1.6450225,
\qquad K_*=\frac{11}{12},\quad \gamma=\frac{3129}{10000}.
$$
这里 $Z_*,W_*$ 是下述约分轨道集的欧拉函数一阶与二阶矩。该证明沿用全分格的三角失活估计与固定跨度探针的极限指数预算。 [全分格构造及递推](odd-zeta-count-all-full-grids.md) · [探针的闭式预算](odd-zeta-count-fixed-span-limit.md)

## 筛选尺度与轨道矩

令 $c=3/4$，取
$$
\mathcal S_B=\{2\le m\le B:\ m\le cB\ \text{或 }m\text{ 被 }2,3\text{ 中至少一个整除}\}.
$$
若 $m\in\mathcal S_B$ 且 $d\ge2$ 是其真因子，则 $d\le B/2<cB$，故 $d\in\mathcal S_B$。因此所有非整数分格 $\{b/m:1\le b<m\}$ 的约分分母集正是 $\mathcal S_B$。对选入的 $m$，总有 $\varphi(m)\le cB$。上段选入的数至少含一个不超过 $3$ 的素因子；下段可直接用 $\varphi(m)\le m$。

记 $Z_0=3/\pi^2$ 和 $W_0=(5/24)\prod_{p\text{ 奇}}(1-2/p^2+1/p^3)$ 为不加筛选时的两个矩。删除 $cB<m\le B$ 中与 $6$ 互素的数后，
$$
\begin{aligned}
K_*&=1-(1-c)\prod_{p\mid6}(1-1/p)=\frac{11}{12},\\
Z_*&=Z_0\left(1-(1-c^2)\prod_{p\mid6}\frac{p}{p+1}\right)=\frac{25}{32}Z_0,\\
W_*&=W_0\left(1-(1-c^3)\prod_{p\mid6}\frac{p^2}{p^2+p-1}\right)=\frac{547}{880}W_0.
\end{aligned}
$$
上式来自固定素数整除型的常密度和 $\varphi(m)/m$ 的欧拉积。这里 $K_*=\lim|\mathcal S_B|/B$，$Z_*=\lim B^{-2}\sum_{d\in\mathcal S_B}\varphi(d)$，$W_*=\lim B^{-3}\sum_{d\in\mathcal S_B}\varphi(d)^2$。仍有 $d>B/2$ 的轨道只来自自身尺度。

## 精细的失活预算

取 $u=\lfloor\gamma B\rfloor$，令 $r_0=|\mathcal S_B|-u$ 为消元指标数。按全分格证明，失活时先记原分子恒零的尺度数为 $b_0$，再记原分子非零的失活轨道在消元商中的秩为 $h$。若原分子张成维数是 $k$，则 $b_0+h\le u-k$。写 $x=b_0/u,\ y=h/u$。

用辅助素数集合 $\mathcal P=\{2,3,5,7,11,13,17,19,23,29,31\}$ 估计第一类失活权重。在一个整除型内，记其密度为 $\rho$，$\varphi(d)/d$ 的上界为 $e=\prod_{p\in\mathcal P,\,p\mid d}(1-1/p)$，选中区间端点为 $l$。含 $2,3$ 中任一素数的型有 $l=1$，其余型有 $l=c$。对 $\lambda=ic/80$，$i=0,\ldots,80$，置
$$
C_\lambda=\sum_{\rm 型}\frac{\rho}{2e}(el-\lambda)_+^2 .
$$
在有限剩余类上对超过 $\lambda B$ 的权重求和，第一类失活的总权重至多 $B^2(\lambda\gamma x+C_\lambda)+O(B)$。
取严格的有理下界 $z_-<Z_*$ 及严格上界 $Z_0^+> Z_0$，并写
$$
A(x)=\max_\lambda\left(x-\frac{\lambda\gamma x+C_\lambda}{z_-}\right),
\qquad J=Z_0^+/z_-,\qquad a=J/4 .
$$
因为 $u/B=\gamma+O(B^{-1})$，而 $Z/B^2\ge z_-$ 对足够大的 $B$ 成立，这类失活的总量至多 $Z(x-A(x))+O(B)$。每个线性函数斜率为正，且 $C_c=0$，所以 $A(0)=0$、$A$ 递增。

第二类失活轨道都在 $d\le B/2$，其总权重至多 $aZ+O(B)$。若 $A(x)+y\ge a$，即可合并两类上界。否则置 $Y(x)=a-A(x)$，有 $0\le y<Y(x)$。

比较一个高行和它在商空间中的基时，所用的不超过 $h+1$ 个分母 $d>T$ 两两不同。它们的支撑并集至多
$$
 B\sum_{j=1}^{h+1}\frac1{T+j}
 \le B\log\left(1+\frac{h+1}{T}\right).
$$
取 $b=(u-b_0)/B$ 和 $T=\lceil(h+1)/(b+b^2/2)\rceil$，则该并集大小至多 $Bb=u-b_0$，因为 $1+b+b^2/2\le e^b$。故商空间中的关系在活跃坐标中也是实际关系。高行的自身尺度列构成单位三角子矩阵，所以高组最多有 $h$ 行，总重至多 $Bh/2$。

令
$$
D_\gamma(x)=(1-x)\bigl(1+\gamma(1-x)/2\bigr).
$$
核验给出非平凡分支中 $D_\gamma(x)>0.1317$，因而 $T/B=y/D_\gamma(x)+O(B^{-1})$。低组使用不筛选的 $\sum_{d\le T}\varphi(d)\le Z_0^+T^2+O(1)$。于是第二类归一化权重至多
$$
\frac{\gamma}{2z_-}y+J\,\frac{y^2}{D_\gamma(x)^2}+O(B^{-1}).
$$
要将它控制在 $A(x)+y+O(B^{-1})$ 以内，只需检查 $y=0,Y(x)$ 两端，因为差是关于 $y$ 的凸函数。前者由 $A(x)\ge0$ 得到。后者要验证
$$
\left[A(x)+\left(1-\frac{\gamma}{2z_-}\right)Y(x)\right]D_\gamma(x)^2-JY(x)^2\ge0 .
$$
核验器求取各仿射函数交点，找出真正取到最大值的区间。在每个区间上对这个多项式的 Bernstein 系数逐项比较，2112 个有理系数均严格为正。故两类相加给 $Z_{\rm lost}\le Z(u-k)/u+O(B)$，满足原移位余子式度数估计。 [精确失活预算核验](../checks/odd-zeta-count-capped-full-grids-check.py)

## 行列式推出计数

两段根矩阵公因子分别使用各约分分母的 $W_*$ 平方矩和大辅助素数的平方余数包；相关推导只要求统一的分母上界。固定跨度探针对新尺度仍用 $(m^i-1)$ 的全分格 Hurwitz 恒等式消去无理项，实指数则沿用 $\pi^2/8$ 的极限预算。故现有余体积形式给出
$$
\beta^3<\frac{3\pi^2}{16(Z_*^2/\gamma-W_*)}.
$$
先固定有限截断参数，在 $B=\lfloor\beta(s^2/\log s)^{1/3}\rfloor$ 上得到 $N_s>r_0$。由于 $r_0/B\to K_*-\gamma$，取 $\beta$ 的上确界得到开头的结论。配套脚本用有理欧拉积和 Machin 公式的有理界验证闭式系数位于 $(1.6450225,1.6450229)$。
