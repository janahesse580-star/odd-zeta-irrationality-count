# 保留根对 Abel 分层的整除性

令 $B$ 为稀疏删根构造的有理系数多项式，前 $R$ 个正整数全为保留根。设 $C(y)=(1-y)^rP(y)\in\mathbb Z[y]$，$\deg C\le R$，$Q_\omega(s)=C(\omega S)B(s)$，其中 $S B(s)=B(s+1)$，$\omega^2-\omega+1=0$。令 $h_q$ 是 $B$ 在所有整数处的最大非负 $q$ 分母深度。归一化 $Q_\omega(0)=1$ 后，记 $J(s)=[1/Q_\omega]_{\le6}$ 和

$$
 A=-\operatorname{Tr}\mathcal T_\omega(U),\qquad
 U(s)=\frac{Q_\omega(s)J(s)-1}{s^7},\qquad
 \mathcal T_\omega(f)=\sum_{s\ge1}^{\mathrm{Abel}}\omega^s f(s).
$$

这一定义中的 $U$ 为多项式。下面把它分为按 $v_q(s)$ 编号的有限层以及最后一个零剩余类，再对每层使用整除性。

## 一般剩余类

取任意素数 $q$，令 $u=q^a$、$1\le b<u$、$t=v_q(b)<a$ 和 $m=\lfloor r/u\rfloor$。置 $w=\omega^u$。对 $0\le i\le6$，有

$$
 v_{\mathfrak q}\!left(\sum_{z\ge0}^{\mathrm{Abel}}w^z Q_\omega(b+uz)(b+uz)^{i-7}\right)
 \ \ge\ m-h_q-(7-i)t. \tag{1}
$$

对该和式的定义，是将 $q^{(7-i)t}(b+uz)^{i-7}$ 按 $q$-进精度截取为关于 $z$ 的多项式，再取局部极限。当 $w$ 的阶为 6、3 或 2 时，$1-w$ 的范数分别为 1、3 或 4。在阶 3 时 $q=2$，在阶 2 时 $q=3$，所以在每种情形，$1-w$ 都是 $\mathfrak q\mid q$ 处的单位。

**证明。** 用 Frobenius 模 $q$ 定义 $V(y)=((1-y)^u-(1-y^u))/q\in\mathbb Z[y]$。在多项式环内精确展开

$$
 C(y)=\sum_{h=0}^m q^h(1-y^u)^{m-h}C_h(y),\qquad
 C_h(y)=\binom mh(1-y)^{r-mu}V(y)^hP(y).
$$

记 $n=m-h$。若 $y^k$ 出现在 $C_h$ 中，则 $k\le R-nu$，所以 $B(b+k+uz)=0$ 对 $0\le z<n$ 成立。把 $y$ 替换成 $\omega S$，再按 $s=b+uz$ 写，$(1-y^u)^n$ 变成 $(1-wS_z)^n$。在带权 Abel 和中把它移到右侧权函数上，变为 $(1-S_z^{-1})^n$。所有边界项都是前述 $n$ 个保留根上的零项。这个分部求和恒等式先对多项式权以形式变量 $w$ 证明，再代入 $\omega^u$。

令 $b'=b/q^t$，则归一化权函数 $(b'+q^{a-t}z)^{i-7}$ 的第 $j$ 项系数属于 $q^{(a-t)j}\mathbb Z_q$。$n$ 阶差分消掉次数小于 $n$ 的项，剩余各项均为 $q^{(a-t)n}$ 的倍数。整数值多项式经 Abel 泛函仍为局部整，因为 Newton 基 $\binom zj$ 的 Abel 值为 $w^j/(1-w)^{j+1}$。该性质也保证有限精度多项式截取定义的局部极限存在。于是该单项的估值下界为 $h+(a-t)n-h_q-(7-i)t\ge m-h_q-(7-i)t$。求和得到 (1)。

## 小素数单位类及浅层

令 $e_q=\lfloor\log_q d\rfloor$。由 $q^{h_q}Q_\omega$ 为局部整值多项式，Newton 基的 $s^i$ 系数界给出 $v_{\mathfrak q}([s^i]J)\ge-i(h_q+e_q)$。取 $u=q^{t+1}$ 并在所有 $v_q(b)=t$ 的类中求和。乘上 $\omega^b$ 只改变单位。因此，对 $0\le t\le e_q$，$Q_\omega J/s^7$ 部分的 Abel 贡献估值至少为

$$
 \left\lfloor\frac r{q^{t+1}}\right\rfloor-7h_q-6e_q-t. \tag{2}
$$

完整的第 $t$ 层再减去 $1/s^7$。此校正项的 Abel 贡献估值至少为 $-7t$，由同样的幂级数截取直接得到。特别地，若 $\lfloor r/q\rfloor\ge7h_q+6e_q$，单位类在有理头 $A$ 中的贡献为 $q$-整。该分解与原多项式的 Abel 值一致，因为有限剩余类分组对多项式是精确恒等式，局部截取极限在取差后仍得到同一多项式。取迹保留估值下界。对最后一个零剩余类，应直接使用 $U$ 的多项式值。

在分离保护的构造中，设 $r/d\to\rho>0$。任取固定 $0<\theta<\beta<1$。依删根计数，$h_q\le\sum_{j\le e_q}\max_b\#\{a\in D:a\equiv b\bmod q^j\}$。对 $q^j\le d^\beta$，分别在素根和两倍素根上应用区间 Brun–Titchmarsh。不含单位素根的类无贡献。两倍素根在奇素数模下依然用同一模数。对 $q=2$，两倍素根的偶数类计数转化为模 $2^{j-1}$ 的素根计数，$j=1$ 直接使用素数计数。对 $q^j>d^\beta$，用逐类容量 $d/q^j+1$ 求和。由此一致得到

$$
 h_q \ll_\beta \frac{d}{q\log d}+d^{1-\beta}+e_q\qquad(q\le d^\theta).
$$

因此对所有 $q\le d^\theta$，最终头的单位层都是整的，且其中 $Q_\omega J/s^7$ 部分的估值至少为 $(\rho+o(1))d/q$。更一般地，固定 $\varepsilon>0$，以上述 $q\le d^\theta$ 和 $q^t\le(\log d)^{1-\varepsilon}$ 为范围，(2) 右侧一致为正并与 $\rho d/q^{t+1}$ 渐近相等。浅层真正可能产生的分母因而仅来自减一校正项，每个 $q$ 的深度最多为 $7\max t$。在所有 $q\le d^\theta$ 上，该校正的总对数费用为 $o(d)$，因为只有 $q\le(\log d)^{1-\varepsilon}$ 才有 $t\ge1$。这里采用 [Montgomery–Vaughan 的区间 Brun–Titchmarsh 不等式](https://personal.science.psu.edu/rcv4/personal/Publications/large_sieve.pdf#page=3)。

这将小素数的剩余任务定位到 $q^{1+\max t}\mid s$ 的那一类。那里权函数在零附近有极点，必须利用 $Q_\omega J-1$ 的七阶消零和紧支部分更具体的算术结构。公式 (2) 本身未给出该类的总分母估计。

[精确核验](../checks/zeta7-euler-pure-six-abel-layer-check.py)使用整值 Newton 基的 Abel 值逐项计算了 28 个剩余类及权指数的组合，覆盖 $q=2,3$ 和奇素数的深度一至三剩余类。
