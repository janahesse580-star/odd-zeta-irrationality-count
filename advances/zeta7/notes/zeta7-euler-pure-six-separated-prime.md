# 任意比例的分母清理与独立保护素数

在[纯六次相位构造](zeta7-euler-pure-six-sparse.md)中，可以把保护素数和分母清理下界分开。固定 $0<\rho<\sigma<1/2$，沿素数 $p$ 取 $d=2p-1$。对所构造的有理头 $A$，有 $p^7A\equiv-1\pmod p$，同时所有 $q>\sigma d$ 对既约分母的对数贡献合计为 $o(d)$。这里允许除 $p$ 外有少量异常素数。相应的实余项满足
$$
\big|(1-2^{-6})(1-3^{-6})\zeta(7)-A\big|
\le \exp[-\kappa(\rho)d+o(d)],\qquad
\kappa(\rho)=-\log\max_{0\le x\le1}
\frac{x^{1-\rho}(1-x)^\rho}{\sqrt{1-x+x^2}} .
$$

## 恢复少量根

令 $D_0$ 包含所有 $1\le j\le d$ 中含有大于 $\sigma d$ 的素因子的整数，取出 $p$。于是 $p$ 是唯一保留的 $p$ 的倍数，且 $|D_0|=O_\sigma(d/\log d)$。对每个 $1\le u<p$，若 $u,u+p$ 均在 $D_0$，则恢复 $u$。令 $D$ 为这一步之后依旧删除的根。每个模 $p$ 的剩余类现在都有至少一个保留根。

恢复的根数为 $o(d/\log d)$。确实，一个恢复的 $u$ 写成 $u=jP$、$u+p=kP'$，其中 $P,P'>\sigma d$ 为素数，$j,k\le 1/\sigma$ 属于有限集合。固定 $j,k$，选有限集合 $\mathcal S$ 的素数 $\ell>1/\sigma+2$，取固定模数 $M_0=\prod_{\ell\in\mathcal S}\ell$。对充分大的 $p$，两素数条件意味着 $P\not\equiv0,-p/j\pmod\ell$。这是两个不同的剩余类。因此，用固定模数的算术级数素数定理，在所有模 $M_0$ 的单位类中，能出现的第一素数所占比例至多为
$$
\prod_{\ell\in\mathcal S}\left(1-\frac{1}{\ell-1}\right).
$$
误差可在有限个剩余类上一致控制，即使 $p$ 随 $d$ 变化。先令 $d\to\infty$，再扩充固定集合 $\mathcal S$，乘积趋于零。最后求和有限多组 $j,k$，即得所述恢复根数。这个论证只使用固定模数，无需随 $d$ 增长的双素数渐近。[固定模数算术级数素数定理](https://personal.math.ubc.ca/~bennett/BeMaObRe-IJM-2018.pdf)

除 $p$ 及恢复根的那些大素因子外，每个 $q>\sigma d$ 的倍数都在 $D$ 中。所以这些 $q$ 处的有理头为整。异常大素数不超过 $o(d/\log d)$ 个，因一个根至多含一个大于 $\sigma d$ 的素因子。每个异常 $q$ 的分母深度为 $O_\sigma(1)$，可直接用纯六次构造中的 $7\gamma_q+7e_q$ 上界。深度为七的 $p$ 也只增加 $O(\log d)$ 费用，故外段总费用为 $o(d)$。

## 保护素数的精确第七层

记 $r=\lfloor\rho d\rfloor$、$M=|D|$、$R=r+M$，令 $B(s)=\prod_{j\notin D}(1-s/j)$。由于 $R<\sigma d$，起始根 $1,\ldots,R$ 全部保留。用[原 Pascal 插值](zeta7-euler-phases-six-ten-sparse.md)取
$$
C(y)=(1-y)^rP(y)=\sum_{k=0}^R c_k y^k,\qquad P(0)=1,
$$
要求对每个 $1\le k\le R$ 且 $k+p\in D$ 有 $c_k\equiv0\pmod p$。条件数至多为 $M$，且 $R<p$，所以可以取 $0\le P_j<p$，进而有 $|c_k|\le p\binom Rk$。

令 $Q_\omega(s)=\sum_k c_k\omega^kB(s+k)$，其中 $\omega^2-\omega+1=0$。因为 $p$ 是唯一保留的 $p$ 的倍数，$B(pz)\equiv1-z\pmod p$。如果 $k+p$ 保留，$B(pz+k)$ 的分子含两个与 $p$ 相乘的因子，分母只含一层 $p$，所以该移位在模 $p$ 下消失。如果 $k+p$ 删除，插值条件提供消失所需的一层。于是
$$
Q_\omega(pz)\equiv1-z,
\qquad J_\omega(pz)\equiv1+z+\cdots+z^6\pmod p,
$$
其中 $J_\omega=[Q_\omega^{-1}]_{\le6}$。写 $U_\omega=(Q_\omega J_\omega-1)/s^7$。上式给出 $p^7U_\omega(pz)\equiv-1$。另一方面，$p^7U_\omega$ 的所有系数都在 $p$ 处为整，因为 $pQ_\omega$ 的系数为整且逆截取第 $i$ 项深度至多 $i$。每个单位剩余类里的分子都含一个保留根，所以 $pQ_\omega$ 在该类上模 $p$ 消失。由 $s^7$ 在该类上是单位，得到 $p^7U_\omega$ 在所有单位类上为零。

把 Abel 求和按剩余类分组，只有 $p$ 的倍数类贡献，其中常数 $-1$ 的权为 $\omega^p/(1-\omega^p)$。因此 $A=-\operatorname{Tr}\mathcal T_\omega(U_\omega)$ 满足
$$
p^7A\equiv\operatorname{Tr}\frac{\omega^p}{1-\omega^p}
=\operatorname{Tr}(\omega^{2p})=-1\pmod p.
$$
如果假设 $\zeta(7)$ 有理，充分大的保护素数便不可能进入其固定分母，所以相应的余项非零。

## 实衰减与剩余门槛

所有删根都大于 $\sigma d$。选 $\alpha_0\in(\rho,\sigma)$，即可逐步复用[纯六次核的 Newton 熵估计](zeta7-euler-pure-six-sparse.md)。具体地，单删根的正 Newton 权指数至多为 $vH(\alpha_0/v)-H(\alpha_0)$。加入移位后的指数关于 $v$ 的最大值在 $\min(1,\alpha_0/(1-R(x)))$ 取得，其中 $R(x)=x/\sqrt{1-x+x^2}$。内段极值随 $x$ 递增，因 $(1-x)/(\sqrt{1-x+x^2}(1-R(x)))=\sqrt{1-x+x^2}+x$ 递增。故全局最大值落回 $v=1$ 的包络，正是上式定义的 $\kappa(\rho)$。删根部分分式的系数、$P$ 的系数及逆截取只产生 $e^{o(d)}$ 因子。这里的逆截取也可用 $R<\sigma d$ 与 $\rho<\sigma$ 的固定间隙直接估计。

小素数的旧论证同样适用。把删根按 $jP$ 的有限个系数 $j\le1/\sigma$ 拆开，对大于这些系数的素数使用区间 Brun–Titchmarsh。每个固定素数可直接分层估计。故对任意 $X=d^{o(1)}$，小于等于 $X$ 的素数的分母对数和仍为 $o(d)$。剩下需要证明
$$
\sum_{X<q\le\sigma d} (-v_q(A))_+\log q
\le (\kappa(\rho)-\varepsilon)d+o(d)
$$
在同一构造的无穷子序列上成立。若成立，清分母后的非零整数会趋于零。

还可令 $T=\lfloor\sigma d\rfloor$、$R=T-1$，并令 $J$ 为 $D\cap[p+1,p+R]$ 的大小。它恰好是需要满足的移位同余数。取 $r=R-J$ 和次数至多 $J$ 的 $P$，Pascal 矩阵仍可逆，且 $r/d\to\sigma$。在 Newton 权的估计中，令 $\alpha_0=T/d$，它仍同时满足 $\alpha_0\le (a-1)/d$ 对每个删根 $a$ 成立，以及 $\alpha_0>R/d$。同一极值证明给出 $\kappa(\sigma)$。此时即使删根与移位终点之间的距离没有固定比例，因最小间距至少为一，$\Delta_D(k)=\prod_{a\in D}(1-k/a)\ge M!/d^M=e^{-o(d)}$ 对 $k\le R$ 成立。保护素数条件也保持成立。

两组具体参数已有精确的实轴证书。$\sigma=1/4$ 时，余项至多为 $e^{-0.45d}$，剩余分母平均深度的充分门槛为 1.80 层并留固定余量。$\sigma=1/32$ 时，余项至多为 $e^{-0.118d}$，对应门槛为 3.776 层。由 $R(1-y)\le e^{-y/2}$ 及 $y/\sqrt{1-x+x^2}\le2y/\sqrt3$，可直接得到 $\kappa(\sigma)\ge\sigma\log(1/\sigma)-O(\sigma)$。所以在依次选取更小的固定 $\sigma$ 时，允许的平均深度可以增大。实际深度也可能随着阈值下移而增大，仍需统一算术控制。

[精确核验脚本](../checks/zeta7-euler-pure-six-separated-prime-check.py)用有理数验证两组实轴界，并按 $R=T-1$ 在八组有限参数上计算完整有理头，包括两组 $\sigma=1/32$。它精确验证了八个第七层、156 个恢复根、219 个外段素数的整性以及 68 项外段异常深度上界。恢复代价的渐近估计来自上面的素数同余计数。
