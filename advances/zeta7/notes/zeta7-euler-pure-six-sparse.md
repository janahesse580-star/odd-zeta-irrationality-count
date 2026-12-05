# 稀疏删根与单一六次相位的合拢

沿用 [六次与十次相位的稀疏删根构造](zeta7-euler-phases-six-ten-sparse.md) 中的外段整化和移位补偿。在外段已经整化以后，只保留六次单位根的迹，仍能对所有 $p'>p$ 去掉实际分母，并在保护素数 $p$ 处恰好保留 $p^8$。同一构造的实余项满足
$$
|L|\le e^{-0.49d}.
$$
这个指数大于原双相位构造的 $0.096$。此外，二进分母以及所有 $q\le X(d)$ 的素数分母合计只花 $o(d)$ 个对数单位，其中 $X(d)$ 可取任何满足 $\log X=o(\log d)$ 的函数。尚待控制的是这个尺度与保护素数之间的实际总分母。

## 保持外段和非零判别

令 $r=\lfloor31d/100\rfloor$，先取 $p\in(0.34d,0.342d)$ 为保护素数，置 $b=d-2p$。下文还会用 $p/d\to1/3$ 的参数。使用原构造的 $D_0$、$M$、$R=r+M$ 与
$$
C(y)=(1-y)^rP(y)=\sum_{k=0}^R c_k y^k,\qquad P(0)=1 .
$$
其中 $D_0$ 包含所有大于 $p$ 的素数在 $[1,d]$ 内的全部倍数，$M=|D_0|=o(d)$。系数 $P_j$ 在 $0,\ldots,p^2-1$ 中选取，使被删根落入移位范围的剩余类的所有 $c_k$ 都被 $p^2$ 整除。原 Pascal 矩阵的可逆性只用二项式与模 $p$ 的 Vandermonde 行列式，与相位无关。它同时给出 $R<b$ 及 $|c_k|\le p^2\binom Rk$。

取 $D=D_0\cup\{a,a+p\}$，其中 $b<a<p$，且 $a$ 是六的倍数。因为 $C$ 在一处至少 $r$ 阶消失，$\sum_k c_k/(a-k)$ 通分后的分子次数至多 $M$，并且模 $p$ 非零，因为在 $a=0$ 的留数为一。故可以在与 $d$ 同阶的窗口里避开该分子的根。原第八层余式中只需把双相位迹改为
$$
V_p(a)=\operatorname{Tr}_{\mathbb Q(\omega)/\mathbb Q}
\frac{\omega^a}{1-\omega^p}=1,\qquad \omega^2-\omega+1=0 .
$$
这里 $\omega^a=1$，且 $\omega^p$ 为一对共轭本原六次根之一。紧缩的 $\kappa_2=[z^6]E_2(z)^{-1}=127/64$ 和单位类的有限差分因子仍为 $p$ 单位，所以 $v_p(A)=-8$。

大于 $p$ 的素数继续在保留根中没有倍数，Euler 有理头因而在这些素数处整。六次迹的 Dirichlet 权给出 $L=(1-2^{-6})(1-3^{-6})\zeta(7)-A$。若 $\zeta(7)$ 有理，其固定分母至多涉及有限个保护素数，所以第八层保证相应的 $L\ne0$。

## 单相位的实衰减证书

记 $E_d(s)=\prod_{j=1}^d(1-s/j)$、$B=E_d/\prod_{a\in D}(1-s/a)$。对删根分式作部分分式，写 $B=\sum_{a\in D}w_a E_d/(1-s/a)$。由删根的间距至少为一，
$\sum_a|w_a|=\exp(O(|D|\log(d/(|D|+1))+|D|))=e^{o(d)}$。
单删根 $a$ 的正 Newton 展开在 $E_u$ 上的系数为
$$
\frac{\binom u{a-1}}{\binom da},\qquad a-1\le u<d .
$$
设 $v=u/d$、$\alpha=(a-1)/d$，并记二元熵为 $H(t)=-t\log t-(1-t)\log(1-t)$。由二项式的熵估计，系数至多为 $(d+1)^2\exp(d[vH(\alpha/v)-H(\alpha)])$。对于固定 $v$，方括号关于 $\alpha$ 的导数为 $\log((v-\alpha)/(1-\alpha))\le0$。每个删根 $a$ 至少为 $0.316d$，因此可令 $\alpha_0=0.315$，将指数统一上界为 $vH(\alpha_0/v)-H(\alpha_0)$。

设 $D(x)=1-x+x^2$、$R(x)=x/\sqrt{D(x)}$、$S(x)=(1-x)/\sqrt{D(x)}$。本原六次相位下，未移位的 $E_u$ 生成核模恰为 $R(x)^{u+1}$。移位乘子在物理变量中的模为 $(1-x)^r|P(x^{-1})|x^{-r}$，且 $|x^M P(x^{-1})|\le (M+1)p^2$。记 $\rho_d=r/d$、$\mu_d=M/d$。利用 $D(x)\ge3/4$，把 $R(x)^{u+1}x^{-r-M}(1-x)^r$ 改写为 $xD(x)^{-(M+1)/2}R(x)^{u-r-M}S(x)^r$，可统一提出 Mellin 权所需的因子 $x$。剩余的对数指数核为
$$
f_x(v)=(v-\rho_d-\mu_d)\log R(x)+\rho_d\log S(x)+vH(\alpha_0/v)-H(\alpha_0).
$$
在 $0<x<1$ 上，关于 $v$ 的导数为 $\log R(x)-\log(1-\alpha_0/v)$，随 $v$ 下降，所以最大值在 $v=\min(1,\alpha_0/(1-R(x)))$ 取得。在 $R(x)\le1-\alpha_0$ 的内点区间，最大值等于
$$
(\alpha_0-\rho_d-\mu_d)\log\frac{R(x)}{1-R(x)}
+\rho_d\log\frac{S(x)}{1-R(x)}-\mu_d\log(1-R(x))-H(\alpha_0).
$$
由于 $\alpha_0>\rho_d+\mu_d$，$R$ 递增，而且 $S/(1-R)=\sqrt D+x$ 递增，这个最大值随 $x$ 递增到 $v=1$ 的边界。故 $e^{d f_x(v)}$ 至多为 $e^{o(d)}$ 乘以 $R^{0.69d}S^{0.31d}$ 的最大值。这里先取 $R^{1-\rho_d-\mu_d}S^{\rho_d}$ 的最大值再取极限，两项指数始终远离零，故在 $[0,1]$ 上一致收敛。

在每个小区间 $[i/1024,(i+1)/1024]$ 上利用 $R$ 递增和 $S$ 递减，精确核验以下 1024 个有理不等式
$$
2^{142}R((i+1)/1024)^{138}S(i/1024)^{62}<1 .
$$
因此每个核都有 $x e^{-0.49d}$ 乘指数余量，因为 $71\log 2/100>0.49$。原稀疏删根的逆截取仍至多为 $e^{o(d)}$，使用 $\Delta_D(k)\ge |D|!/d^{|D|}$ 及 $\binom Rk\le\binom dk$。把至多六阶 Euler 导数移到 Mellin 对数权后，该指数余量吸收所有 $e^{o(d)}$ 因子，得到所述实余项界。

## 二进制与极小素数的共同预算

对任何素数 $q$，令 $e_q=\lfloor\log_q d\rfloor$，以及
$$
\gamma_q=\sum_{j=1}^{e_q}\max_{u\bmod q^j}\#\{a\in D:a\equiv u\bmod q^j\}.
$$
完整的 $E_d$ 在整数处取整，按每一级根计数，删根使 $B$ 在整数点的深度至多 $\gamma_q$。移位求和保留这个逐点界，所以 $q^{\gamma_q}Q_\omega$ 是 $q$-整值多项式。用 $\binom{s}{k}=(-1)^{k-1}(s/k)E_{k-1}(s)$ 在 Newton 基中估计，$[s^i]Q_\omega$ 的深度至多 $\gamma_q+ie_q$，于是逆截取的第 $i$ 项深度至多 $i(\gamma_q+e_q)$。

若 $t=v_q(s)<e_q$，直接估计 $(Q_\omega J_\omega-1)/s^7$，得到深度至多 $\gamma_q+6(\gamma_q+e_q-t)+7t\le7\gamma_q+7e_q$。若 $v_q(s)\ge e_q$，令 $s=q^{e_q}z$。此时 $Q_\omega(q^{e_q}z)$ 各系数的深度至多 $\gamma_q$，截取逆的第 $i$ 项深度至多 $i\gamma_q$。二者乘积减一在 $z=0$ 至少有七重零点，且系数深度至多 $7\gamma_q$。除以 $q^{7e_q}z^7$ 后仍得同一上界。Abel 泛函对整值多项式的 Newton 基分母只有 $1-\omega$，它是代数单位。因此实际头满足
$$
-v_q(A)\le 7\gamma_q+7e_q .
$$
其中 $q$ 在保护区间以上已由单独的外段论证完全清除。

在 $q=2$，取 $J=\lfloor\log_2\log d\rfloor$，前 $J$ 项各至多 $|D|=O(d/\log d)$，后部逐级使用 $d/2^j+1$，所以 $\gamma_2=o(d)$。对奇素数 $q$ 和任意固定 $0<\beta<1$，把 $\gamma_q$ 的求和按 $q^j\le d^\beta$ 分开。删根集合 $D_0$ 只含素数 $p<P\le d$ 及 $p<P\le d/2$ 的素数的两倍。在每个模 $q^j$ 的单位剩余类中分别应用区间 Brun–Titchmarsh 不等式，乘二在这些模数下可逆。非单位类中没有这些删根，因为 $P>p>d^\beta$ 对充分大的 $d$ 成立。两个素数区间的总长度至多 $0.82d$，而各区间的长度和 $d$ 同阶，所以该段第 $j$ 项至多为
$$
\left(\frac{1.64}{1-\beta}+o(1)\right)\frac{d}{\varphi(q^j)\log d}+2.
$$
这里的 2 对应两个人工保护删根。后一段用 $d/q^j+1$ 求和，得到 $O(d^{1-\beta}+e_q)$。由 $\sum_{j\ge1}1/\varphi(q^j)=q/(q-1)^2$ 和素数 Mertens 估计，对 $2\le X\le d^\delta$ 及固定的 $0<\delta<\beta$ 得
$$
\sum_{q\le X}(-v_q(A))_+\log q
\le \left(\frac{11.48}{1-\beta}+o(1)\right)d\,\frac{\log X}{\log d}+o(d).
$$
特别地，若 $\log X=o(\log d)$，左侧为 $o(d)$。这里使用 [Montgomery–Vaughan 的区间 Brun–Titchmarsh 不等式](https://personal.science.psu.edu/rcv4/personal/Publications/large_sieve.pdf#page=3)。

## 让第十四层所在的区间只花次线性费用

在 $d/3<q<p$ 上，实际分母有十四层的精确实例。该段的统一深度至多为 14，最高层的有限域公式可直接判定具体余式。[第十四层公式及核验](zeta7-euler-pure-six-middle-depth.md)

让 $p$ 遍历充分大的素数，再取整数
$$
d=3p-\left\lceil \frac{p}{\sqrt{\log p}}\right\rceil .
$$
则 $p/d\to1/3$ 且 $b=d-2p\sim d/3$。在 $b<a<p$ 中，六的倍数仍有 $\gg d/\sqrt{\log d}$ 个，超过 $M=O(d/\log d)$。所以仍可避开有限域分子的至多 $M$ 个根。证明保护素数的第八层只用 $2p<d<3p$、$R<b$、删根均大于 $R$ 以及上述避根条件，均继续成立。实轴估计使用的删根下限 $0.316d$ 也仍满足。小模数筛法里的两个素数区间总长度可上调为 $5d/6$，所以小素数分母总费用为 $o(d)$ 的结论成立。

在这个选参下，$d/3<q<p$ 的素数的对数质量为 $o(d)$，深度统一有界，故这整段的对数分母也是 $o(d)$。甚至只用 $\gamma_q\le3$、$e_q=1$ 给出的深度 28 就足以得到这一结论。在这**同一个**纯六次构造上，如果对某个固定 $\varepsilon>0$ 沿无穷子序列证明
$$
\sum_{X(d)<q\le d/3}(-v_q(A))_+\log q
\le (0.49-\varepsilon)d+o(d),\qquad \log X=o(\log d),
$$
就得到 $\zeta(7)$ 的无理性。若它等于 $a/b$，则存在固定正整数 $B$ 使 $B\Theta\zeta(7)$ 为整数。令 $D_A$ 为 $A$ 的既约分母。保护素数使充分大的 $d$ 上 $L\ne0$，而 $B D_A L$ 为整数。分母界与实衰减使其绝对值趋于零，引起矛盾。

[精确核验脚本](../checks/zeta7-euler-pure-six-sparse-check.py)检查了 1024 个有理实轴不等式、两种选参下共 9 个第八层见证、184 个外段整性和 158 个内段分母上界。有限核算使用较短的移位阶数，渐近移位阶数的论证见正文。

[下一种选参](zeta7-euler-pure-six-separated-prime.md)把保护素数和清理下界分开，可在同一近似中把任意固定比例以上的素数分母费用降为 $o(d)$。
