# 奇数 ζ 计数下界的统一参数式

令 $N_s=\#\{j\in\{3,5,\ldots,s\}:\zeta(j)\notin\mathbb Q\}$，$c=\zeta(2)\zeta(3)/\zeta(6)$，$L=\log s$，$\ell=\log L$，$j=\log\ell$。令 $\gamma$ 为 Euler–Mascheroni 常数，并设
$$
 r=\gamma+\log2-\frac32,\qquad t_0=r+3.
$$
对充分大的 $\ell$，唯一取 $y>1$、$D_*(\ell)>0$ 满足
$$
 D_*(\ell)=y+y^{-1}-t_0,\qquad
 y+\log(4yD_*(\ell))=\ell+r+1. \tag{1}
$$
则对充分大的奇数 $s$，
$$
 \frac{N_s^2 L}{4cs}\ \ge D_*(\ell)-2e^{-\ell/5}. \tag{2}
$$
式 (2) 把此前展开中的任意固定阶迭代对数项统一到一个方程。其主项仍是原文的 $2\sqrt c\sqrt{s\ell/L}$。 [原论文](https://arxiv.org/html/2611.16156v1) · [此前的三阶界与整数基](odd-zeta-count-integral-basis.md)

## 保留零点后，行上界的误差指数小

沿用上轮的术语。$Z=|\mathcal Z_B|$、$K=Z+1$、$A=A_1(B)A_2(B)$，$m/n\to C$，且 $u=i/n$、$x_0=u/(2K)$。假定 $B^2\asymp s\ell/L$、$C/s\sim1/\ell$。对固定的 $s,B,C$ 先令偶数 $n\to\infty$。实相位为
$$
 \Phi_u(x)=2u\log(x+1/2)-(s-Z)I(x),\qquad
 I(x)=(1+x)\log(1+x)-x\log x.
$$
在原文的首一多项式 $V_i$ 中，前 $\lfloor i/(2K)\rfloor$ 个格点块被零点排除。其余取样点令 $x=t/n$，把 $|V_i(t+n/2)|^2$ 除以 $(t+n/2)^{2i}$ 后，每对根 $\pm(n/2+v+\theta)$ 的平方因子至多为 $(1-(v/n)^2/(x+1/2)^2)^2$。对块指标 $v$ 作 Riemann 和，行指数上界为
$$
 \Phi_u(x)+u\chi((x+1/2)/x_0),\qquad
 \chi(a)=\int_0^1\log(1-z^2/a^2)\,dz. \tag{3}
$$
这里省略的误差对固定 $s,B,C$ 在 $n\to\infty$ 时一致消失，范围为 $u\ge C e^{-\ell/4}$、$x\ge x_0+O(1/n)$ 的取样点。原因是对这些行 $x_0$ 有固定正下界，而在积分上端分母至少比 $x_0$ 大 $1/2+O(1/n)$。以未归一化的 $t^{-s}$ 控制无限取样和，和上轮的逐行估计相同。 [逐行实估计](odd-zeta-count-analytic.md)

令 $z_0=\log(1+1/(2x_0))$，$w=\log((x+1/2)/(x_0+1/2))$。对 $x\ge x_0$，有 $w\ge0$，且 $I'(x)\ge1/(x+1/2)$ 给出
$$
 \Phi_u(x)-\Phi_u(x_0)\le -(s-Z-2u)w.
$$
函数 $f(v)=\chi(e^v)$ 在 $v>0$ 递增且凹，因为积分内函数的导数为 $2e^{-2v}z^2/(1-e^{-2v}z^2)$，且随 $v$ 下降。直接积分也给
$$
 f'(v)=2(e^v\operatorname{artanh}(e^{-v})-1)\le \log(1/v)+O(1)\quad (0<v\le1).
$$
于是 $f(z_0+w)-f(z_0)\le f(w)-f(0)\le w(\log(1/w)+K_1)$ 当 $0<w\le1$，其中 $K_1$ 为绝对常数。将根因子的增加和实核的衰减相加，得到相对 $\Phi_u(x_0)+u\chi(e^{z_0})$ 至多增加
$$
 \sup_{0<w\le1}u w\left(\log(1/w)+K_1-\frac{s-Z-2u}{u}\right)
 \le u\exp\left(K_1-1-\frac{s-Z-2u}{u}\right).
$$
对 $w\ge1$，增加量非正，因为 $f(w)-f(0)\le-f(0)$ 且 $(s-Z-2u)/u\ge\ell/2$ 对大 $s$ 成立。同时在所取行段，$x_0\gg e^{3\ell/4}/\ell^2$，故 $f(z_0)-f(0)=O(e^{-\ell/2})$。由于 $f(0)=2\log2-2$，把 (3) 在这些行上积分，并在低于 $C e^{-\ell/4}$ 的行上使用上一轮上界，得到整行列式对数指数中的零点改进
$$
 (\log2-1)C^2+O(C^2e^{-\ell/2}). \tag{4}
$$
这是上界中的负项。原先在截止点上方用固定狭带处理的误差，在 (4) 中已用全尾部的一维极值压下去。

## 选参和整数矛盾

设 $B^2=4sD/(cL)$，令 $x=C/s$，$Y=C/(2K)$。在 $D\sim\ell$、$x\sim1/\ell$ 区域，上一轮的逆 totient 余项给出
$$
 \log A/s = D+O(e^{-\ell/4}),\qquad
 \log Y = \log(xL/(4D))+O(e^{-\ell/4}).
$$
加入 (4) 与最优整数基的 $\gamma C^2+O(C)$ 之后，归一化对数指数除以 $sC$ 的上界为
$$
 E(D,x)+O(e^{-\ell/4}),\qquad
 E(D,x)=D+1+r x-(1-x)\log\frac{xL}{4D}.\tag{5}
$$
具体地，原实估计中的两个积分平均值分别为 $\log Y+O((1+\log Y)/Y)$ 和 $\log Y-1/2+O(1/Y)$。前者乘 $-(s-Z)/s$，后者乘 $C/s$。这里 $Z\log Y/s=O(\ell^2/L)$，均落在 (5) 的指数误差内。 [逆 totient 余项](odd-zeta-count-refinement.md) · [阶乘指数](odd-zeta-count-integral-basis.md)

对固定 $D$，$\partial_x E=r+\log(xL/(4D))+1-1/x$，在 $x>0$ 严格递增。令 $x=1/y$。在驻点有 $\log(xL/(4D))=y-r-1$，代回得 $E(D,1/y)=D+3+r-y-1/y$。式 (1) 正是该最小值为零的条件。随着 $y$ 从 $D(y)>0$ 的左端增加，$y+\log(4yD(y))$ 从负无穷严格增至正无穷。$y\sim\ell$ 以及 $D_*(\ell)\sim\ell$ 均从 (1) 得到。

保持 $x=1/y$，取 $D=D_*(\ell)-e^{-\ell/5}$。由于 $\partial_D E=1+(1-x)/D\ge1$，(5) 的上界严格为负。当假定 $N_s<|\Psi_B|$ 时，原文命题 5.5 给出 $m=Cn+O_s(1)$ 的非零行列式，最优整数基使其归一化为整数。负实指数给出矛盾，所以 $N_s\ge|\Psi_B|$。再由逆 totient 余项，$|\Psi_B|^2 L/(4cs)=D+O(\ell L^{-1/3})$，得 (2)。 [原文的非零整数论证](https://arxiv.org/html/2611.16156v1#S6)

## 新出现的项

置 $a_0=r+1-\log4-2j$。展开 (1) 得
$$
 \begin{split}
 D_*(\ell)={}&\ell-2j-2-\log4
 +\frac{4j+\tfrac72+3\log2-\gamma}{\ell}\\
 &+\frac{\tfrac12(a_0^2+(a_0-t_0)^2)+3a_0-2t_0-1}{\ell^2}
 +O\left(\frac{j^3}{\ell^3}\right).
 \end{split}
$$
例如第四阶包含正的 $4j^2/\ell^2$ 项。将公式改写为移动窗口时，保持上轮的导数和秩判据，并将 $L,\ell$ 改取 $X=s/(h+1)$ 对应值。此时每格根重数为 $h+1$，截止点以 $(h+1)K$ 计，两者在 (3) 的系数中相消；Cauchy 圆盘带来的 $O(1/n)$ 位移在先取 $n\to\infty$ 时消失。$(h+(h+1)Z)\log Y/s=O(e^{-\ell/4})$，因而相同的 (2) 适用于窗口 $[h+3,s]$。 [移动窗口证明](odd-zeta-count-moving-window.md)
