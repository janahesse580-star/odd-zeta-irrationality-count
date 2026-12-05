# 纯六次稀疏删根的中段第十四层

沿用[单一六次相位的稀疏删根核](zeta7-euler-pure-six-sparse.md)。在 $d/3<q<p$ 内，实际有理头的第十四层可化为两个标量的有限域公式。除去原来保留的保护素数 $p$，中段仍可能出现更深的分母。这里给出局部公式与例子。

## 记号与局部公式

令 $D_0$ 包含所有大于 $p$ 的素数在 $[1,d]$ 内的全部倍数，$D=D_0\cup\{a,a+p\}$，其中 $d-2p<a<p$、$6\mid a$。保留根集合记作 $K=[1,d]\setminus D$。取原构造的移位系数 $c_0,\ldots,c_R$，满足 $R<d-2p$、$c_0=1$。对 $\omega^2-\omega+1=0$ 写
$$
 B(s)=\prod_{j\in K}(1-s/j),\quad
 Q_\omega(s)=\sum_{k=0}^R c_k\omega^k B(s+k),\quad
 J_\omega=[1/Q_\omega]_{\le6},\quad
 A=-\operatorname{Tr}\mathcal T_\omega((Q_\omega J_\omega-1)/s^7).
$$
固定 $d/3<q<p$ 的素数，令 $U_q=\prod_{j\in K}j/q^{\mathbf1_{q\mid j}}$。此处 $q,2q$ 均被保留，因此 $U_q$ 是 $q$ 单位。设
$$
 \mathcal K_q=\{1\le k\le R:k+q,\ k+2q\in D\},\qquad
 \rho_k=-U_q^{-1}\prod_{j\in K\setminus\{k\}}(j-k)\pmod q.
$$
在 $\mathcal K_q$ 中，令 $y=c_{a-q}\rho_{a-q}$ 若 $q<a$ 且 $a-q\in\mathcal K_q$，其余情形令 $y=0$。其余各 $k$ 的 $c_k\rho_k$ 之和记作 $x$。另取
$$
 C_{a,q}=U_q^{-1}\prod_{j\in K}(j-a)\pmod q.
$$
若 $q>a$，定义 $S_q=\sum_{k=0}^R c_k/(a-k)\pmod q$。若 $q<a$，则 $C_{a,q}=0$，无需定义 $S_q$。

得到 $q^{14}A$ 在 $q$ 处为整，且
$$
 q^{14}A\equiv
 \begin{cases}
 -\operatorname{Tr}\bigl(\omega^{2q}(x+y\omega^{-q})^7\bigr), & q<a,\\[2mm]
 x^6\bigl(x-C_{a,q}S_q\bigr), & q>a
 \end{cases}\pmod q.
$$
特别地，若显示的余数非零，则实际分母有精确十四层。若 $q<a$ 且 $7\nmid q-\left(\frac{-3}{q}\right)$，第一行余数为零恰当且仅当 $x=y$。

## 紧致类、单位类与平局

由 $q<p$ 可知 $d-2q>d-2p>R$。因此每个 $k=1,\ldots,R$ 的移位类有且只有三个候选根 $k,k+q,k+2q$，并且 $k$ 本身始终保留。压缩的 $qB(qz+k)$ 只有两根均删除时才可能模 $q$ 非零，此时恰等于 $\rho_k z$。未移位类为整，因此
$$
 qQ_\omega(qz)\equiv a_\omega z\pmod q,
 \qquad a_\omega=\sum_{k\in\mathcal K_q} c_k\omega^k\rho_k.
$$

这里 $D_0$ 只有大素数和它们的二倍，因为 $3p>d$。若两根都由 $D_0$ 删除，则 $k+q<2p$ 必为奇素数，且 $(k+2q)/2$ 是素数。因此 $k$ 为偶数。模三看，若 $k\not\equiv0\pmod3$，两个素数候选有一个可被三整除，故 $6\mid k$。特殊根 $a$ 只可在第一高根 $k+q$ 出现，对应 $k=a-q$；因此它只产生 $y\omega^{-q}$。另一特殊根 $a+p$ 在第一高根的位置要求 $k>R$。若在第二高根的位置，则 $k$ 为奇数，第一高根是小于 $2p$ 的偶数，也无法删除。故 $a_\omega=x+y\omega^{-q}$。

由于 $q^2 Q_\omega$ 整系数，而其一次项模 $q$ 等于 $a_\omega$，反演给出 $q^{2i}[s^i]J_\omega\equiv(-a_\omega)^i\pmod q$。令 $V_\omega=q^{14}(Q_\omega J_\omega-1)/s^7$。它为 $q$-整系数多项式，而且
$$
 V_\omega(s)\equiv a_\omega^6 (q^2 Q_\omega(s))/s\pmod q.
$$
右侧作为模 $q$ 多项式可精确除以 $s$。因此零类贡献 $a_\omega^7$。在 Abel 泛函中，将各剩余类按 $s=b+q(z-1)$、$1\le b\le q$ 分组，模 $q$ 的因子是 $\omega^b/(1-\omega^q)$。零类因子为 $\omega^{2q}$，因为 $\omega^q$ 仍为本原六次根。

在单位类，$q^2 B$ 非零要求该类的全部根都被删。其第一代表元小于等于 $q<p$，只能是特殊根 $a$。特别地，当 $q<a$ 时所有单位类都整层消失。当 $q>a$ 时，$C_{a,q}$ 恰好在整个 $a$ 类被删时非零，且可能贡献的单位起点为 $a-k$。乘入 Abel 相位以后，移位中的 $\omega^k$ 被约掉。取迹时 $\operatorname{Tr}(\omega^a/(1-\omega^q))=1$。这给出单位贡献 $-C_{a,q}x^6 S_q$，可在同一尺度上与零类的 $x^7$ 平局。

对第一行的零判别，置 $w=\omega^q$、$b=x+yw^{-1}$。若 $b$ 是单位，则取迹为零等价于 $(b/\bar b)^7=-w^2$。范数一群的阶为 $q-\left(\frac{-3}{q}\right)$，且 $(-w^2)^7=-w^2$。在七次幂为自同构时，这等价于 $\operatorname{Tr}(w^2b)=y-x=0$。在分裂代数中，非零零因子不会使该迹为零，零元素可单独检验。

[精确校验器](../checks/zeta7-euler-pure-six-middle-depth-check.py) 核对六组同一构造的有限参数，包括第一行有 $x,y$ 均非零的特殊项、第二行单位类与紧致类平局，以及无平局的情形。六个第十四层余数均非零。对四个小素数的 940 个有限域点还核对了迹的零判别。其中 $(d,p,a,q)=(302,103,102,101)$ 直接计算了完整有理头，得到精确深度十四。有限核算为适配小参数缩短了移位阶数。这里没有证明非零素数的渐近密度。
