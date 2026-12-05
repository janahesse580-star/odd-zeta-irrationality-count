# 稀疏删根的中小素数分母渐近式

设 $0<\sigma<1/2$ 固定，沿保护素数 $p_*\to\infty$ 取 $d=2p_*-1$。从 $[1,d]$ 删除所有具有大于 $\sigma d$ 的素因子的根，保留 $p_*$，并按分离保护规则恢复少量根。记最终删根集为 $D$，保留集为 $K$，令

$$
B(s)=\prod_{j\in K}(1-s/j),\qquad h_q=\max\{0,-\min_{s\in\mathbb Z}v_q(B(s))\},\qquad
L_\sigma=\sum_{m\ge1}(1/m-\sigma)_+.
$$

删根可唯一写成 $mP$，其中 $P$ 是大于 $\sigma d$ 的素数；因两个这样的素数乘积超过 $d$，不同 $m$ 对应的集合不交。原保护步骤恢复 $o(d/\log d)$ 个根，因此 $|D|=(L_\sigma+o(1))d/\log d$。实际五段联合构造取 $\sigma=3/8$，此时 $L_\sigma=3/4$。[保护素数与恢复计数](zeta7-euler-pure-six-separated-prime.md)

**结论。** 对每个固定 $0<\theta\le1/2$，有加权渐近式

$$
 \sum_{q\le d^\theta}\left|h_q-|D|\frac q{(q-1)^2}\right|\log q=o(d),
 \qquad\sum_{q\le d^\theta}h_q\log q=(L_\sigma\theta+o(1))d. \tag{1}
$$

对最终 Abel 有理头 $A$，因此有实际分母的充分上界

$$
 \sum_{q\le d^\theta}(-v_q(A))_+\log q\le(7L_\sigma\theta+o(1))d. \tag{2}
$$

公式 (1) 关于 $B$ 的所有整数取值。公式 (2) 关于做完 Abel 和及取迹的标量。两者之间还可以发生约分。

## 下界：局部 Haar 平均

设 $e_q=\lfloor\log_q d\rfloor$，$E_d(s)=\prod_{j=1}^d(1-s/j)$，$\lambda_q=q/(q-1)^2$。对任何大于删根乘子上限的 $q\le d^\theta$，删根均为 $q$ 单位。在 $\mathbb Z_q^\times$ 上取归一化 Haar 测度。若 $j$ 是单位，条件平均值 $\mathbb E[v_q(s-j)]=\sum_{a\ge1}1/\varphi(q^a)=\lambda_q$；若 $q\mid j$，平均值是零。因此

$$
\mathbb E[v_q(E_d(s))]=(d-\lfloor d/q\rfloor)\lambda_q-v_q(d!)=O(e_q+1),
\qquad
\mathbb E[v_q(B(s))]=\mathbb E[v_q(E_d(s))]-|D|\lambda_q.
$$

第一式由 Legendre 公式得到。整数在 $\mathbb Z_q$ 中稠密，且 $v_q(B(s))$ 在避开有限个零点后局部常值，因此最小整数估值至多是平均值。故 $h_q\ge |D|\lambda_q-O(e_q+1)$。在任何固定 $\theta<1$ 范围内，这些误差带 $\log q$ 求和都是 $o(d)$。

## 上界：只对 prime-power 模数使用平均分布

由于 $E_d$ 是整值多项式，且对上述 $q$ 删根分母均为单位，

$$
 h_q\le \sum_{j=1}^{e_q}\max_b\#\{a\in D:a\equiv b\pmod{q^j}\}. \tag{3}
$$

在 $q^j>d$ 时 numerator 和 denominator 中同一类的保留根计数差无须继续计入。具体可直接按 $v_q$ 逐级计数保留根，分母在更深层的计数为零，而分子贡献非负。对 $j\le e_q$，完整根的计数差每级非负。

取 $Q=d^{1/2}/(\log d)^B$，其中 $B$ 足以应用 Bombieri–Vinogradov 定理，令 $X=Q/(\log d)^2$。对 $q^j\le Q$，按有限个乘子 $m$ 分组。$m$ 在此模数下可逆。每个组的最大计数，至多为 $\int_{\sigma d}^{d/m}(\log x)^{-1}dx/\varphi(q^j)$ 加两个端点的最大误差。恢复根只能降低计数。各 $q^j$ 为不同模数，故把误差乘 $\log q$ 求和，可由 Bombieri–Vinogradov 的素数计数版本统一控制为 $o(d)$。积分总和为 $L_\sigma d/\log d+O_\sigma(d/\log^2 d)$，与 $|D|$ 的差是 $o(d/\log d)$。[Vaughan 对 Bombieri–Vinogradov 定理的证明](https://personal.science.psu.edu/rcv4/personal/Publications/s2-10-2-153.pdf)

对 $q\le X$ 的剩余幂次 $q^j>Q$，逐类用 $d/q^j+1$，对 $j$ 求和至多 $O(d/Q+e_q)$。这一项带 $\log q$ 求和为 $o(d)$。遗漏的主项 $|D|\sum_{q^j>Q}1/\varphi(q^j)$ 同样是 $o(d)$。因此在 $q\le X$ 范围得到 (1) 中的绝对误差结论。

对 $X<q\le d^{1/2}$，第一层的区间 Brun–Titchmarsh 上界为 $O_\sigma(d/(q\log d))$，总对数费用为 $O_\sigma(d\log\log d/\log d)=o(d)$。更深层的容量和为 $O(d/q^2+e_q)$，总费用也为 $o(d)$。同一区间的主项总量为 $o(d)$。有限多个 $q$ 若整除某个删根乘子，仍有 $h_q=o(d)$，可由下面的定素数公式或以前的逐级稀疏估计处理。最后用 $\sum_{q\le x}q\log q/(q-1)^2=\log x+O(1)$ 得到 (1)。[Montgomery–Vaughan 的区间 Brun–Titchmarsh 不等式](https://personal.science.psu.edu/rcv4/personal/Publications/large_sieve.pdf#page=3)

## 固定素数的精确主项

对固定素数 $q$，令 $a_m=(1/m-\sigma)_+$。则

$$
 \frac{h_q\log d}{d}\longrightarrow
 \max_{b\ge0}\left\{\lambda_q\sum_{v_q(m)=b}a_m
 -\sum_{v_q(m)>b}(v_q(m)-b)a_m\right\}. \tag{4}
$$

给定 $v_q(s)=b$ 后，删根 $mP$ 对深度的贡献是 $v_q(s-mP)-v_q(m)$。若 $b<v_q(m)$ 则为 $b-v_q(m)$，若 $b>v_q(m)$ 则为零，若二者相等则由单位部分的素数分布决定。对后者先逐级取任意固定有限个幂次。素数定理在这些固定级数上给出一致计数，恢复根在有限层的影响为 $o(d/\log d)$。剩余幂次用 Brun–Titchmarsh 控制到 $q^j\le d^{1/2}$，再用逐类容量控制更高层。先固定层数再让它趋于无穷，得到关于单位部分一致的上界和主项 $\lambda_q$。完整 $E_d$ 值的估值非负，给出上界。另一方面，在固定的 $v_q(s)=b$ 中，平均 $v_q(E_d(s))$ 为 $O_{q,b}(\log d)$，因为全域平均为 $d/(q-1)-v_q(d!)=O(\log d)$ 且该类有固定正测度。其余项在该类的均值给出匹配下界。取最大值即 (4)；大于所有 $v_q(m)$ 的 $b$ 都给零。

在 $\sigma=3/8$ 时，奇素数的定素数系数是 $(3/4)\lambda_q$，二进系数为 $9/8$。后者来自奇数类的 $2(5/8)-1/8$，偶数类的最大系数只有 $2(1/8)$。[精确脚本](../checks/zeta7-euler-pure-six-small-prime-asymptotic-check.py)核对了 45 个整数极小估值和 135 个条件 Haar 均值恒等式，包含恢复规则、二进与奇素数。

## 五段构造的实际下一项

原 Newton 系数估计给出 $(-v_q(A))_+\le7h_q+7e_q$。这一点可以直接从 $q^{h_q}Q_\omega$ 整值得到。其第 $i$ 阶系数的分母深度至多 $h_q+i e_q$，截取逆的第 $i$ 阶深度至多 $i(h_q+e_q)$。在 $v_q(s)<e_q$ 的类直接估计，在零类先令 $s=q^{e_q}z$，再利用分子的七阶消零；通过整值 Newton 基进行 Abel 求和及取迹。对 $q\le d^\theta$ 求和，$7e_q$ 的对数费用为 $o(d)$，于是 (2) 成立。[Abel 分层引理](zeta7-euler-pure-six-unit-abel.md)

以联合选参的 $\sigma=3/8$ 为例，$q\le d^{1/100}$ 对有理头的充分预算至多 $(.0525+o(1))d$。按先前只用 Brun–Titchmarsh 最大误差的统一估计，这一段原先要支付超过 $.106d$ 的充分预算。若只继续改进素数分布来精确计算 $B$ 逐点费用，(1) 给出了当前根设置已达到的主项。继续压低实际 (2) 需要在零剩余类使用 Abel 泛函和七阶消零。

对于 $1/2<\theta<1$，同一 Haar 下界仍给 $L_\sigma\theta d+o(d)$。上界可对 $d^{1/2}<q\le d^\theta$ 的第一层使用区间 Brun–Titchmarsh，并把 $1/\log(d/q)$ 留在和内。素数定理后得到

$$
 \sum_{q\le d^\theta}h_q\log q
 \le \left[L_\sigma\bigl(\tfrac12+2\log\tfrac1{2(1-\theta)}\bigr)+o(1)\right]d.
$$

这一上界也按照 (2) 给出实际有理头的充分预算，但与闭合所需的 $.338d$ 尚有很大差距。
