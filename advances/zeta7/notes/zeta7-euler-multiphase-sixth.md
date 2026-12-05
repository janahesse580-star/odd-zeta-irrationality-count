# 同时消去五个覆盖带的第六分母层

在四相位 Euler 删根线性形式中，整数移位系数可把靠近 $p=d/(q+1)$ 的五个素数带从至多六层降到至多五层。所覆盖的对数素数质量为 $(29/250000+o(1))d$。原有第七层约分和余项非零判别仍然适用。新余项满足 $|L|\le e^{-0.023d}$，其余素数的总分母仍待界定。

## 参数及线性形式

沿用[混合相位构造](zeta7-euler-multiphase-deletion.md)的 $E_d(s)=\prod_{j=1}^d(1-s/j)$、删根集合 $D=\{j\equiv0\pmod{12}:d/100<j\le7d/50\}$、$\Delta_D(s)=\prod_{a\in D}(1-s/a)$、$B=E_d/\Delta_D$、四相位权重 $\lambda=(-64,108,-48,4)$ 和目标系数 $\Theta=473165/20736$。取 $d\in25000\mathbb N$，令 $N=d/12500$、$h=12N$，并取 $T=N$。将移位系数改为
$$
c_i=(-1)^i\binom Ni\binom{12i+T}{T},\qquad
Q(s)=\sum_{i=0}^N c_i B(s+12i),\qquad J=[1/Q]_{\le6},\qquad U=(QJ-1)/s^7.
$$
记 $\mathcal M=\sum_\ell\lambda_\ell\mathcal T_\ell$、$A=-\mathcal M(U)$ 及 $L=\Theta\zeta(7)-A$。因 $c_0=1$ 且 $1,\ldots,h$ 保留，$Q(0)=1$。原第七层计算只用到这些性质、移位系数为整数及步长为十二，因此十一段第七层约分和两段保护余式均继续成立。

## 第六层公式

设 $p>7$，$d=qp+b<p^2$，$1\le q\le5$，$\max D<b<p$ 且 $h<b$。令 $m=p-b-1$，$R_b=E_b/\Delta_D$，$\kappa_q=[z^6]E_q(z)^{-1}$。写 $v_\ell=\omega_\ell/(1-\omega_\ell)$，并定义
$$
W_q(t)=(-1)^q\sum_\ell\lambda_\ell\operatorname{Tr}(\omega_\ell^{-t}v_\ell^{q+1}),
\qquad C_q=W_q(0)=\mathcal M(E_q),\qquad
S(a)=\sum_{i=0}^N\frac{c_i}{a-12i}.
$$
二阶相位的迹仍取两倍。实际第六层满足
$$
p^6 A\equiv-\kappa_q\sum_{t=1}^{m}(-1)^t\binom mt
\frac{S(p-t)}{\Delta_D(p-t)}\bigl(W_q(tp)-C_q\bigr)\pmod p. \tag{1}
$$

先看零余类。未移位的 $B(pz)$ 可提出 $E_q(z)$，其余各因子的乘积模 $p^2$ 为 $1+p\sigma_0z$，其中 $\sigma_0\equiv-H_b+\sum_{a\in D}1/a$，$H_b=\sum_{j=1}^b1/j$。完整块的单位倒数和模 $p$ 为零。对非零移位 $k=12i\le h$，根 $k,k+p,\ldots,k+qp$ 均保留。这 $q+1$ 个根在除去分母的 $q$ 个 $p$ 因子之后，给出模 $p^2$ 的首项 $p\sigma_k z E_q(z)$，其中
$$
\sigma_k\equiv\frac{(-1)^k}{k\binom bk\,\Delta_D(k)}\pmod p.
$$
这里用到了 $\prod_{1\le j\le b,j\ne k}(1-k/j)=(-1)^{k-1}/\binom bk$。所以 $Q(pz)\equiv E_q(z)(1+p\sigma z)\pmod{p^2}$ 按系数成立，其中 $\sigma=\sum_i c_i\sigma_{12i}$。设 $J_q=[1/E_q]_{\le6}$ 和 $U_q=(E_qJ_q-1)/z^7$，反演截取得到
$$
p^7 U(pz)\equiv U_q(z)+p\sigma\kappa_q E_q(z)\pmod{p^2}.
$$
由于 $\deg U_q\le q-1\le4$，混合迹精确消去 $U_q$。这是因为混合迹消去基 $E_0,\ldots,E_4$，而 $\mathcal T_\ell(E_j)$ 关于相位范数 $\nu_\ell$ 的次数至多 $\lfloor(j+1)/2\rfloor$。因此零余类给第六层的贡献是 $-\kappa_q C_q\sigma$。其中 $q\le4$ 时 $C_q=0$，$q=5$ 时 $C_5=2$。

再看单位余类。由于 $b$ 覆盖第一块中的全部删根，$B(s+k)$ 在各类均取 $p$ 整值。因此 $p^6U(s)\equiv\kappa_q Q(s)/s\pmod p$ 对单位 $s$ 成立。对一个移位 $k$，按 $s+k=a+pz$ 重新分组。抽出 $R_b(s+k)$ 后，保留因子分成 $q$ 个完整块。每块的单位比值模 $p$ 为一。若 $1\le a\le b$，各块的模 $p$ 根给 $E_q(z)$，所以 $B(a+pz)\equiv R_b(a)E_q(z)$。非零 $R_b(a)$ 要求 $a\in D$，此时 $a>k$ 且 $a-k\equiv0\pmod{12}$。因 $\sum_\ell\lambda_\ell=0$，混合迹为 $C_q$。从这一部分得到 $-\kappa_q C_q\sum_{a\in D}R_b(a)S(a)$。另有 $k>0$ 时的 $s+k=p(z+1)$ 组，此时 $s\equiv-k$，混合迹也是 $C_q$，贡献 $+\kappa_q C_q\sum_{i>0}c_i/(12i)$。

若 $b<a<p$，同样分块给 $B(a+pz)\equiv R_b(a)E_q(z+1)$。在相位 $\omega$ 下，对 $z\ge0$ 作 Abel 求和给出
$$
\omega^{a-p}(-1)^q\left(\frac{\omega^p}{1-\omega^p}\right)^{q+1}.
$$
在迹中可用 $\omega^p$ 重新标记相位。因 $p^2\equiv1\pmod{12}$，令 $a=p-t$ 后所得混合权重为 $W_q(tp)$。单位分母给 $1/(a-k)$，所以这一部分的贡献是 $-\kappa_q\sum_{t=1}^m R_b(p-t)S(p-t)W_q(tp)$。这些分组可保持同余，因为余类内整值多项式按 Newton 基求 Abel 和仅引入 $1-\omega^p$ 的幂作为分母，均为 $p$ 单位。

当 $C_q\ne0$ 时，需合并零余类和前缀。考虑有理函数
$$
F(u)=\frac{m!}{u(u+1)\cdots(u+m)\Delta_D(u)}.
$$
它在零点的留数为一，常数项为 $-H_m+\sum_{a\in D}1/a\equiv\sigma_0$。对 $k>0$ 的移位中心，$F(k)\equiv\sigma_k$，因为 $H_b\equiv H_m$ 及 $\binom bk\equiv(-1)^k\binom{m+k}k$。在 $a\in D$ 处的留数模 $p$ 为 $R_b(a)$，因为两者均同余于 $-w_a/\binom{m+a}{a}$，其中 $w_a=\prod_{j\in D\setminus\{a\}}(1-a/j)^{-1}$。在 $-t$ 处的留数为 $(-1)^t\binom mt/\Delta_D(-t)$，它与 $R_b(p-t)$ 同余。由于 $m+\max D<p$，这些留数及移位评估均允许模 $p$ 化简。将 $F$ 作部分分式分解，在零点取常数项并在其余移位中心以 $c_i$ 加权评估，得到
$$
\sigma\equiv \sum_{i>0}\frac{c_i}{12i}
-\sum_{a\in D}R_b(a)S(a)-\sum_{t=1}^m R_b(p-t)S(p-t)\pmod p.
$$
于是零余类和前缀合起来给 $+\kappa_q C_q\sum_{t=1}^m R_b(p-t)S(p-t)$。加上后缀的贡献便得到 (1)。

## 素数带与实误差

比较 $a=12i$ 处的留数，得到精确恒等式
$$
S(a)=\frac{(-1)^N12^N N!}{\prod_{i=0}^N(a-12i)}
\prod_{t=1}^T\left(1+\frac at\right).
$$
两边在无穷远均趋于零，因为 $T\le N$。若 $m\le T$，则 $S(p-t)\equiv S(-t)=0\pmod p$ 对 $1\le t\le m$ 成立。因此对每个 $q=1,2,3,4,5$，以下素数带均满足 $v_p(A)\ge-5$
$$
\frac d{q+1}<p<\frac{d+T}{q+1}.
$$
各带彼此分离并处于已知的覆盖带内，因为 $b=d-qp>d/6-(5/6)T>7d/50$。由素数定理，区间内各素数的 $\log p$ 之和为 $(29/250000+o(1))d$。有些素数在原始移位系数下已发生第六层消去，故这个质量衡量新构造统一保证 $v_p(A)\ge-5$ 的范围。

令 $C=\binom{h+T}{T}$。移位系数满足 $|c_i|\le C\binom Ni$，且 $C\le(13e)^N$。由[复路径估计](zeta7-euler-multiphase-contour.md)，改动移位系数带来倍率 $2^N C^7$ 和一个多对数因子。Mellin 分部积分在 $x=1$ 的边界项由六次对数权重消去。利用 $\log2>173/250$、$\log2<7/10$、$\log(5/2)<23/25$ 和 $\log13<13/5$，扣除倍率后的衰减率下界满足
$$
\frac{51\log2}{1200}-\frac1{300}-\frac{12}{12500}\log(5/2)
-\frac{\log2+7(1+\log13)}{12500}>\frac{23}{1000}.
$$
因此对充分大的 $d$ 有 $|L|\le e^{-0.023d}$。取 $T=N/2$ 时同样有这个实误差界，并且生成函数额外保留阶数 $N/2$ 的端点零点，此时素数带总宽度为 $(29/500000)d$。

## 未完全覆盖时的公式

对 $1\le q\le4$，只需 $p>\max D>h$，可允许 $0\le b<p$ 任意。此时 $R_b=E_b/\Delta_D$ 一般为有理函数。定义
$$
\beta=\sum_{12i>b}c_iR_b(12i),\qquad
\widehat\kappa=[z^6]\bigl(E_q(z)+\beta E_q(z+1)\bigr)^{-1},\qquad
S_{\rm reg}(a)=\sum_{12i\ne a}\frac{c_i}{a-12i}.
$$
则有
$$
p^6 A\equiv-\widehat\kappa\sum_{\substack{b<a<p\\a\notin D}}
 R_b(a)S_{\rm reg}(a)W_q((p-a)p)\pmod p. \tag{2}
$$

确实，$Q(pz)$ 模 $p$ 只收到未移位项 $E_q(z)$ 以及 $12i>b$ 的项 $c_iR_b(12i)E_q(z+1)$。在模 $p^2$ 下，若一个移位的当前余类有 $q$ 个根，可再乘一个至多一次的单位校正。若有 $q+1$ 个根，则这一乘子只需保留常数项。因此 $Q(pz)\bmod p^2$ 的次数至多 $q+1$，相应的 $p^7U(pz)\bmod p^2$ 的次数至多 $q$。故零余类仍被混合迹消去。

在 $a\in D$ 的单位余类，$pB(a+pz)\bmod p^2$ 的次数至多 $q$，其模 $p$ 的次数至多 $q-1$，这同样来自该余类内保留根的数目。模 $p^2$ 展开单位分母时，至多有一个一次校正。所以此类对 $p^7U$ 的贡献仍为至多 $q$ 次的整值多项式，且起始相位为一，因为 $a>h$ 且 $a\equiv 12i\pmod{12}$。混合迹在这类中也为零。

剩余单位类只有 $b<a<p$ 且 $a\notin D$ 可以贡献。若 $12i=a$，该项已在零余类内。若 $12i>a$，重新分组后从 $z=1$ 开始，但缺少的 $E_q(1)$ 为零，故沿用同一个 $W_q$。整数 $s+12i$ 恰是 $p$ 的倍数的单位组只贡献 $\mathcal M(E_q)=0$。其余计算与覆盖区间相同，得到 (2)。

## 复核

在工作区根目录运行 **python outputs/zeta7-euler-multiphase-sixth-check.py**。脚本以有理数直接构造多项式、反演截取及 Abel 有理头。校验覆盖情形的 30 个有理头和未完全覆盖情形的 12 个有理头。覆盖例中 15 个含新移位系数的第六层全为零，原始移位系数下的 15 个例子中有 11 个第六层非零。
