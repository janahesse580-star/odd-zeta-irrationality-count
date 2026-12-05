# 按小素数整除界选取半格尺度

记 $N_s$ 为 $\zeta(3),\zeta(5),\ldots,\zeta(s)$ 中无理值的个数。用三条小素数整除界选取奇分子半格的伸缩尺度，可以降低每个尺度的平均根数及非私有格点的最大负担，得到
$$
 \boxed{\displaystyle\liminf_{\substack{s\to\infty\\s\text{ 为奇数}}}
 \frac{N_s(\log s)^{1/3}}{s^{2/3}}\ge
 \frac{105456118691}{500000000000}=0.210912237382.}
$$
这里沿用三个大素因子分母族、半格消元和双侧有理测试。 [半格构造](odd-zeta-count-half-step.md) · [三族分母的密度](odd-zeta-count-smooth-cores.md) · [双侧有理测试](odd-zeta-count-rational-tests.md)

## 尺度切分和整除排除

取下界 $c=47/500=.094$，尺度满足 $cB<m\le B$。对 $q=3,5,7$，在 $m>qcB$ 时排除 $q\mid m$。因为 $1/c<11$，若两个尺度之比是大于 1 的奇整数，就有 $q=3,5,7$ 之一整除该比。较大的尺度因大于 $qcB$ 且被 $q$ 整除而被排除。因此半格中的本原格点 $d=2m$ 仍然全部私有。

用 $c,3c,5c,7c,1$ 切出四个大区间，再将它们均分成 $8,8,8,14$ 个小段。对于小段 $(l_j,r_j]$，令 $\theta=4/25=.16$，设筛选门槛为
$$
 t_j=\max(0,1-\theta/r_j+10^{-4}).
$$
规定去掉大素因子后的余因子的奇数欧拉比至少为 $t_j$。三个分母族中，大素因子都统一趋向无穷，所以对于所选尺度 $m-\varphi(2m)\le\theta B$。在每个大区间指定的排除素数都属于余因子，故可直接在前三个奇素数的 Bernoulli 整除模式上执行。与半格证明一样，余因子的奇偶不限，供应权重是原光滑余因子估计的两倍。

对小段 $j$ 记模式给出的保留率下界和亏损上界为 $\ell_j,e_j$。具体计算沿用原式：对于有限模式的欧拉乘积 $\Phi>t_j$，保留率下界为 $\max(0,1-(1/250)/(1-t_j/\Phi))$；若 $\Phi\ge t_j$，亏损上界为 $\min(1-t_j,1-\Phi+\Phi/250)$。把这两项乘模式权重并求和，只使用该段未被排除的模式。取供应权重的有理界 $w_-\le w\le w_+$，则第 $j$ 段可选尺度数除以 $B$ 的下界为 $(r_j-l_j)w_-\ell_j$，总亏损除以 $B^2$ 的上界为 $(r_j-l_j)c_j w_+e_j$，其中 $c_j=(l_j+r_j)/2$。按既有方法取一个排序窗口，可同时使尺度平均值为 $c_jB+o(B)$。

## 次数、高度和常数

记每段固定选择数为 $\lfloor k_j B\rfloor$，相应尺寸为 $z_j=k_jc_j$，私有格点下界为 $g_j=(z_j-(r_j-l_j)c_jw_+e_j)_+$。令 $K_*=\sum_j k_j$、$Z_*=\sum_j z_j$、$S_*=\sum_j g_j$、$W_*=\sum_j g_j^2/k_j$。取 $\alpha=.671$，核验得到 $S_*/K_*>\max(\theta,1-\alpha+\theta\alpha)$，故失活轨道的主项损失仍能被分子次数吸收。大素因子分块的误差项保持 $O(B^{1.499}+B^{1.498})=o(s)$。每段的子式公因子下界继续使用对应 $g_j^2/k_j$。

取 $\tau=283/125$、$E=.776$、$\xi=.5065$、$\beta=.626$。令 $B=\lfloor\beta(s^2/\log s)^{1/3}\rfloor$、$\eta=Es/B^2$，并取 $n$ 为 250 的倍数、$H=\lfloor\xi n\rfloor$。设 $A=1+2\tau$，$I(\tau)=(1+\tau)\log(1+\tau)-\tau\log\tau$。精确核验给出 $\tau>1+\xi$、$AE Z_*<2\xi$，且
$$
 I(\tau)-1-\xi-
 \frac{A}{2}\left(\frac{Z_*}{(1-\alpha)K_*}-\frac{W_*}{Z_*}\right)
 \frac{2\beta^3}{3E}>.001.
$$
这样至少一个整数化后的有理测试非零，且其绝对值趋于零，得到 $N_s>\lfloor\alpha K\rfloor$。精确尺度密度为 $K_*=502117/10^6$，所以极限常数为 $\alpha K_*\beta=0.210912237382$。 [精确参数核验](../checks/odd-zeta-count-prime-band-filter-check.py)
