# 按素因子设置分母截断的奇数 ζ 值计数下界

设 $N_s$ 为 $\zeta(3),\zeta(5),\ldots,\zeta(s)$ 中无理值的个数。以下证明给出
$$
\liminf_{\substack{s\to\infty\\s\text{ 为奇数}}}
\frac{N_s(\log s)^{1/3}}{s^{2/3}}
\ge (K_* - \gamma)\left(\frac{3\pi^2}{16(Z_*^2/\gamma-W_*)}\right)^{1/3}
> 1.6722059 .
$$
构造沿用全非整数分格和固定跨度探针。下面给出新的选取尺度、两个欧拉函数矩和满足移位余子式条件的失活估计。 [全分格构造](odd-zeta-count-all-full-grids.md) · [前一轮的统一截断估计](odd-zeta-count-capped-full-grids.md) · [固定跨度探针的极限预算](odd-zeta-count-fixed-span-limit.md)

## 选取尺度和计算矩

令 $\mathcal P_0=\{2,3,5,7,11\}$、$c=2/3$、$\gamma=3457/10000$。当且仅当 $2\le m\le B$ 且
$$
m\prod_{p\in\mathcal P_0,\ p\mid m}(1-1/p)\le cB
$$
时保留尺度 $m$，记其集合为 $\mathcal S_B$。所有 $2\le m\le B/2$ 都被保留，所以 $\mathcal S_B$ 对大于一的约数封闭。所有分格 $b/m$ 的约分分母集正好是 $\mathcal S_B$。每个选入的尺度满足 $\varphi(m)\le cB$，约分分母 $d>B/2$ 的轨道只来自自身尺度。

对固定整除型 $M\subseteq\mathcal P_0$，置
$$
\rho_M=\prod_{p\in M}p^{-1}\prod_{p\in\mathcal P_0\setminus M}(1-p^{-1}),\qquad
e_M=\prod_{p\in M}(1-p^{-1}),\qquad l_M=\min(1,c/e_M).
$$
该型只保留 $m\le l_MB$。令 $Z_0=3/\pi^2$ 和 $W_0=(5/24)\prod_{p\text{ 奇}}(1-2/p^2+1/p^3)$。三项极限是
$$
\begin{aligned}
K_*&=\sum_M\rho_M l_M,\\
Z_*&=\lim_{B\to\infty} B^{-2}\sum_{d\in\mathcal S_B}\varphi(d)
 = Z_0\frac{\sum_M\rho_M e_M l_M^2}{\prod_{p\in\mathcal P_0}(1-p^{-2})},\\
W_*&=\lim_{B\to\infty} B^{-3}\sum_{d\in\mathcal S_B}\varphi(d)^2
 = W_0\frac{\sum_M\rho_M e_M^2 l_M^3}{\prod_{p\in\mathcal P_0}(1-2p^{-2}+p^{-3})}.
\end{aligned}
$$
这里 $K_*=\lim_B|\mathcal S_B|/B=47176/51975$。固定型取出 $\mathcal P_0$ 的有限欧拉因子以后，其余素数的平均因子保留在各自的欧拉积里。这个分解可由对 $\varphi(m)/m$ 或其平方的除数展开得到，相应展开系数的绝对值除以除数后可求和。对固定型的自然密度应用分部求和，分别得到 $l_M^2,l_M^3$。

## 失活轨道的重量

取 $u=\lfloor\gamma B\rfloor$，写 $Z=\sum_{d\in\mathcal S_B}\varphi(d)$。沿用全分格的消元记号，设原分子张成维数为 $k$，有 $b_0$ 个尺度的原分子恒零，余下的失活轨道在消元商中的秩为 $h$。全分格的秩论证给 $b_0+h\le u-k$，并且第二类失活轨道的分母均不超过 $B/2$。令 $x=b_0/u$ 与 $y=h/u$。 [商空间、高行与单位三角矩阵](odd-zeta-count-capped-full-grids.md)

用 $\mathcal P_1=\{2,3,5,7,11,13,17,19,23,29,31\}$ 的整除型给第一类加权。对 $M\subseteq\mathcal P_1$，按同一公式定义 $\rho_M,e_M$，其上端点 $l_M$ 由 $M\cap\mathcal P_0$ 决定。对每个 $\lambda=ic/90$（$0\le i\le90$）设
$$
C_\lambda=\sum_{M\subseteq\mathcal P_1}\frac{\rho_M}{2e_M}(e_Ml_M-\lambda)_+^2.
$$
每项由在一个整除型上对 $(e_Md-\lambda B)_+$ 求和而得。有限剩余类上的求和误差为 $O(B)$，所以第一类的总重至多 $B^2(\lambda\gamma x+C_\lambda)+O(B)$。取严格有理界 $z_-<Z_*$、$Z_0^+>Z_0$，定义
$$
A(x)=\max_\lambda\left(x-\frac{\lambda\gamma x+C_\lambda}{z_-}\right),\quad
J=Z_0^+/z_-,\quad a=J/4.
$$
第一类的归一化总重至多 $x-A(x)+O(B^{-1})$。由于 $e_Ml_M\le c$，有 $C_c=0$。核验器检查各仿射函数斜率为正，因此 $A(0)=0$ 且 $A$ 递增。第二类的归一化总重至多 $a+O(B^{-1})$，故只需处理 $0\le y\le Y(x)=a-A(x)$ 且 $Y(x)\ge0$ 的分支。

设 $b=(u-b_0)/B$，选择整数阈值
$$
T=\left\lceil\frac{h+1}{b+b^2/2+b^3/6+b^4/24}\right\rceil.
$$
在该分支上 $b$ 有正下界。任意由至多 $h+1$ 个不同分母 $d>T$ 组成的支撑并集至多为
$$
B\sum_{j=1}^{h+1}(T+j)^{-1}
\le B\log(1+(h+1)/T)\le Bb.
$$
最后一步使用指数函数的四阶下界。因而商空间中高行的线性关系也是活跃坐标中的实际关系。各高行在自身尺度上的单位三角矩阵给出高行最多 $h$ 个。令
$$
D(x)=(1-x)\left(1+\gamma(1-x)/2+\gamma^2(1-x)^2/6+\gamma^3(1-x)^3/24\right).
$$
在非平凡分支上 $D(x)$ 有一致正下界，故 $T/B=y/D(x)+O(B^{-1})$。低行的归一化总重至多 $Jy^2/D(x)^2+O(B^{-1})$，这里用 $\sum_{d\le T}\varphi(d)\le Z_0^+T^2+O(1)$，由严格上界 $Z_0^+>Z_0$ 和欧拉函数总和渐近式推出。

## 用小素数整除型计算高行预算

高行中有至多 $h$ 个不同整数 $d\le B/2$。选一组有限素数，以其整除型 $M$ 的 $e_Md$ 作 $\varphi(d)$ 上界。给定 $r=h/B$ 与阈值 $\mu\ge0$，高行重量除以 $B^2$ 后至多为
$$
\mu r+\frac12\sum_M \frac{\rho_M}{e_M}(e_M/2-\mu)_+^2+O(B^{-1}).
$$
对固定阈值间隔，记活跃型的 $U_M=e_M/2,\ w_M=\rho_M/e_M$，另记 $S=\sum w_M,\ U=\sum w_MU_M,\ V=\sum w_MU_M^2$。在 $\min U_M$ 与下一个端点之间取 $\mu=(U-r)/S$，得到高行上界的分段二次式
$$
H(r)=V/2-(U-r)^2/(2S).
$$
当 $r\le 1/30$ 时只使用素数 $2,3$。此时最高型只有与 $6$ 互素的数，给出 $H(r)=r/2-3r^2/2$。当 $r\ge1/30$ 时使用 $\mathcal P_0$ 的全部型。两种上界都适用于其端点，核验各分段时分别检查。剩余类求和误差对 $\mu$ 一致为 $O(B^{-1})$。分段函数是 Lipschitz 的，只要从相应一侧延拓到端点，便可把 $r=\gamma y+O(B^{-1})$ 代入并保持 $O(B^{-1})$ 误差。

因此，只须在 $0\le y\le Y(x)$ 核验
$$
A(x)+y-\frac{H(\gamma y)}{z_-}-J\frac{y^2}{D(x)^2}\ge0.
$$
在每一段 $y$ 内，其二次项系数为 $\gamma^2/(2Sz_-)-J/D(x)^2$。核验器用 $D(x)\le D(0)$ 检查这一系数为负，故每段只须核验两个端点。端点是常数或 $Y(x)$。在 $A(x)$ 的仿射区间内乘以 $D(x)^2$ 即得次数不超过十的多项式。脚本按有理交点切分，12 个高行区间共核验 70,328 个严格为正的 Bernstein 系数。$y=0$ 的端点由 $A(x)\ge0$ 直接处理。

## 计数结论

两类失活重量相加至多为 $Z(x+y)+O(B)$，满足原移位余子式的度数估计。根格的整除量仍分别由轨道平方矩与大辅助素数的平方余数类给出。固定跨度探针继续使用 $m^i-1$ 消元行及 $\pi^2/8$ 的实指数预算。这些估计取用本节计算的 $K_*,Z_*,W_*$，因此对于每个满足
$$
\beta^3<3\pi^2/[16(Z_*^2/\gamma-W_*)]
$$
的固定 $\beta$，在 $B=\lfloor\beta(s^2/\log s)^{1/3}\rfloor$ 上得到 $N_s>|\mathcal S_B|-u$。取 $\beta$ 上确界即得定理。脚本用有理欧拉积界与 Machin 公式验证闭式系数在 $(1.6722059,1.6722061)$ 内。 [精确核验器](../checks/odd-zeta-count-weighted-caps-check.py)
