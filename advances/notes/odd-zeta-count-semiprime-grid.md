# 用半素数分母改进奇数 ζ 值无理个数的下界

设 $N_s=\#\{i=3,5,\ldots,s:\zeta(i)\notin\mathbb Q\}$。则
$$
\boxed{\displaystyle\liminf_{\substack{s\to\infty\\s\text{ 为奇数}}}
\frac{N_s\log s}{s^{2/3}(\log\log s)^{2/3}}\ge\frac{3}{100}.}
\tag{1}
$$
证明保留素数分母构造的核和移位余子式，改用半素数的完整非整数格点。同一个既约分母上的多项式先相加，消元和有限有理项分别按原分母及既约分母计算。共享格点的损失由消元行空间中非零向量的最小支撑和大素因子分组联合控制。 [原移位论证](odd-zeta-count-two-thirds.md) · [多分子构造](odd-zeta-count-square-root.md)

## 1. 分母与根方程

记 $r=N_s$，置
$$
B=\left\lfloor\frac15\left(\frac{s^2}{\log\log s}\right)^{1/3}\right\rfloor,
\qquad y=(\log B)^2.
$$
反设 $r\le B\log\log B/(10\log B)$。由 Apéry 定理知 $r\ge1$。从满足
$$
b=ap\in(7B/10,B],\qquad y<a\le B^{1/4},\qquad a,p\text{ 是素数}
\tag{2}
$$
的整数中选出 $2r$ 个不同分母，记集合为 $\mathcal B$。在这个范围 $p>(7/10)B^{3/4}>a$，分解唯一。素数定理在 $B/a\ge B^{3/4}$ 的区间一致给出
$$
\pi(B/a)-\pi(7B/(10a))\ge\frac{29}{100}\frac{B}{a\log B}
$$
对充分大的 $B$ 成立。由素数倒数的 Mertens 估计，
$\sum_{y<a\le B^{1/4},\ a\text{ 素数}}1/a=(1+o(1))\log\log B$，所以可选分母数大于 $2r$。

定义 $\mathcal D=\{d\ge2:d\mid b\text{ 对某个 }b\in\mathcal B\}$，$Z=\sum_{d\in\mathcal D}\varphi(d)$。完整非整数格点 $j/b$, $1\le j<b$ 的并集恰好是这些既约分母的本原格点。两条界为
$$
(7/5-o(1))rB\le\sum_{b\in\mathcal B}\varphi(b)\le Z
\le\sum_{b\in\mathcal B}(b-1)\le2rB. \tag{3}
$$
这里 $\varphi(ap)/(ap)=(1-1/a)(1-1/p)=1-o(1)$ 一致成立。

对无理指数 $i$ 施加逐点消元 $\sum_b(b^i-1)P_b=0$。矩阵 $J=(b^i-1)_{i,b}$ 的任意 $r$ 列独立。非零行组合对应的多项式 $\sum_i c_i(x^i-1)$ 在正半轴至多有 $r$ 个不同零点，其中一个是 $1$。因此消元零空间维数 $r$。每个 $P_b$ 用整数 Taylor 基的偶化基表示，通过该零空间的整数基选择系数。对既约分母 $d$ 定义
$$
P^{(d)}=\sum_{b\in\mathcal B:d\mid b} P_b.
$$
取偶数 $n$，截断 $L=3n/2$。中央分式零点和 $0<t\le L$ 的正格点零点只对 $P^{(d)}(t+n/2)$ 施加。中央位置经偶性配对后共有 $F_n=(n/2+L)Z=2nZ$ 条根方程。令
$$
\eta=\frac{s\log B}{4B^2\log\log B},\qquad D=2\left\lceil (1+\eta)F_n/r\right\rceil .\tag{4}
$$
取非零的偶多项式向量 $(P_b)$，次数至多 $D$。其存在性和系数上界在第 4 节给出。

## 2. 共享格点的秩与权重

记零多项式 $P_b$ 的数目为 $m_0$，其余称为有效分母，数目为 $A=2r-m_0$。一个非零系数向量在 $\ker J$ 中，所以 $A\ge r+1$。在有效列上，消元矩阵仍满行秩，令 $u_0=A-r=r-m_0$，行空间记为 $M$。任一非零 $M$ 向量至少有 $u_0+1$ 个非零坐标。否则它至少有 $r$ 个零坐标，与任意 $r$ 列独立矛盾。

只考虑至少有一个有效分母 $b=ap$ 的大素数 $p$。若 $P^{(p)}=0$，记 $c_p$ 为有效列中所有含因子 $p$ 的分母的指示向量。此时其支撑大小 $g_p$ 至少为 2。不同 $p$ 的这些支撑不交。令 $V$ 为这些指示向量的张成，$v=\dim V$ 是相应的素数个数，$\ell=\dim(V\cap M)$，$h=v-\ell$。若 $k$ 是所有 $P_b$ 的张成维数，则
$$
k\le A-\dim(M+V)=u_0-h. \tag{5}
$$
事实上，多项式的每个系数向量同时被 $M$ 和 $V$ 消去。

若 $\ell>0$，可取非零的 $V\cap M$ 向量，使它在指示向量基的 $\ell-1$ 个最大支撑上系数为零。剩余 $h+1$ 个最小支撑的大小之和因此至少为 $u_0+1$。最小支撑的平均不大于所有支撑的平均，所有支撑的总大小至多为 $A$。所以
$$
\frac{A}{v}\ge\frac{u_0+1}{h+1},\qquad
\frac v2\le h+1+\frac{vm_0}{2A}\le h+1+\frac{m_0}{4}. \tag{6}
$$
第二式用 $A=2u_0+m_0$，第三式用 $2v\le A$。每个这样的素数 $p\le B/2$，故相应轨道权重 $\sum(p-1)\le B(h+1+m_0/4)$。若 $\ell=0$，直接用 $v=h$，也得同一上界。

记 $Z_a=\sum_{d:P^{(d)}\ne0}\varphi(d)$。由于所有 $b>7B/10$，每个既约分母 $d=b$ 只来自自己的列。失去的 $d=b$ 和完全没有有效列的大素数 $p$，合计权重至多 $m_0 B$。确实，可以把每个这样的 $p$ 分配到一个含它的无效分母列，每列至多接受其唯一的大素因子，且 $\varphi(ap)+\varphi(p)=a(p-1)\le B$。全部小素数 $a$ 的权重总和不超过 $E=B^{1/2}$。因此
$$
Z-Z_a\le B\left(\frac54m_0+h+1\right)+E. \tag{7}
$$

## 3. 约去余子式公因子

写 $R_n(t)=(n!)^s/(t)_{n+1}^s$，$\Theta_d\subset(0,1)$ 为既约分母恰为 $d$ 的分式集合。所用测试形式为
$$
\mathcal L(Q)=\sum_{d\in\mathcal D}\sum_{\theta\in\Theta_d}\sum_{\nu\ge0}
 R_n(t)P^{(d)}(x)\bigl(Q(x)+Q(-x)\bigr),\qquad t=\nu+\theta,
\quad x=t+n/2.
$$
所有 $P^{(d)}$ 的张成与所有 $P_b$ 的张成相同，因为每个 $P^{(d)}$ 都是后者的和，且 $P^{(b)}=P_b$。对每个 $P^{(d)}\ne0$ 的本原分式 $\theta$，有连续 $4n$ 个零点 $x=n/2+\theta+\nu$，其中 $-n-L\le\nu\le L-1$。所以阶数 $k$ 的移位余子式有次数 $(4n-k)Z_a$ 的公因子。用约分后的余子式重新构造差分方程。该论证只使用各轨道不交、多项式剖面、对称和共同的有理核，因而适用于这里按既约分母重组的轨道。所得非零测试 $Q$ 的次数低于
$$
d_*=kD-(4n-k)Z_a+O_s(1).
$$
更具体地，若约分后的差分方程没有非零的多项式右端，解在多项式基下的系数将是周期为 1 的亚纯函数。同一非零轨道的两个远端给出相反的留数多项式，与周期性矛盾。用柯西变换在无穷远处展开，就得到次数低于上述界的非零矩。 [共同因子的移位论证](odd-zeta-count-two-thirds.md) · [非零性与测试基](odd-zeta-count-square-root.md)

由 (3)–(4)，充分大的 $s$ 保证 $D\ge5nB$。将 (5) 和 (7) 代入得
$$
\begin{aligned}
d_*&\le rD-4nZ-m_0(D-5nB)-h(D-4nB)+4n(B+E)+O_s(1)\\
&\le 4\eta n Z+4n(B+E)+O_s(1).
\end{aligned}\tag{8}
$$
于是 $\limsup_{n\to\infty}d_*/n\le s/5+o(s)$。同时 $\limsup_n D/n\le(8+o(1))B=o(s)$。这足以保证矩的绝对收敛，并使共同核乘测试和剖面后仍为真分式。

## 4. 整数性和实估计

对既约分母 $d$ 的根方程乘 $\prod_{q\mid d}q^{D v_q(d)+\lfloor D/(q-1)\rfloor}$，即可清除根方程的分母。前一项覆盖线性因子分母，后一项覆盖所有块阶乘的 $q$-赋值。对 $q\nmid d$，原整数 Taylor 基的单位步长计数适用。由 (2)，每个 $q\mid d$ 都大于 $y$，清分母乘积的对数至多 $(1+1/(y-1))D\log B$。实区间上的二项式基大小为 $\exp(O(D+n))$，固定 $s$ 的消元基贡献 $O_s(1)$。因此整数根方程的最大系数 $H_n$ 满足 $\limsup_n\log H_n/n\le9B\log B$。未知数与方程数的比至少为 $1+\eta$，鸽巢原理给非零解的系数上界 $L_n$，其中
$$
\limsup_{n\to\infty}\frac{\log L_n}{n}
\le\frac{9B\log B}{\eta}
=\frac{36B^3\log\log B}{s}\le(36/125+o(1))s. \tag{9}
$$

对 $\mathcal L(Q)$ 的有理被加项按既约分母做部分分式求和。每条既约轨道的中央格点零点保证有限有理头部可由 $\operatorname{lcm}(1,\ldots,n)^s$ 同时整数化，所用的按极点分组与原证明相同。另一方面，计算 Hurwitz ζ 系数时，可在线性层面重新按原分母 $b$ 求和，因为 $P^{(d)}$ 就是相应 $P_b$ 的和。完整非整数格点给出
$$
\sum_{j=1}^{b-1}\zeta(i,j/b)=(b^i-1)\zeta(i)\qquad (i>1).
$$
分式对称性消去偶数项，简单极点项的发散部分由总留数为零消去。对其余无理指数，逐点消元使对应 ζ 系数为零。有限个有理 ζ 值的公分母只依赖 $s$。 [整数化及对称性](odd-zeta-count-square-root.md)

按既约分母重组也保留全部正截断零点。因 $(D+d_*)/n\le21s/100$ 对充分大的 $s,n$ 成立，原尾部实估计给出，整数化后的非零形式对数除以 $sn$ 的上界为
$$
1+\frac{36}{125}-\frac{79}{100}I(3/2)+o(1)<0,
\qquad I(t)=(1+t)\log(1+t)-t\log t.
$$
这里 $I(3/2)>5/3$ 已足够。先固定大的奇数 $s$，再令偶数 $n$ 趋于无穷，得到小于 1 的非零整数，遂排除反设。最后，代入 (4) 前的 $B$ 及 $\log B\sim(2/3)\log s$、$\log\log B\sim\log\log s$ 即得 (1)。

配套素数分母核验中的有理对数区间同时核对这里用到的 $I(3/2)>5/3$。 [原构造的精确核验](../checks/odd-zeta-count-two-thirds-check.py)
