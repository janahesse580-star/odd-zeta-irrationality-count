# 用全部非整数分格提高奇数 ζ 值的无理计数下界

设 $N_s$ 为 $\zeta(3),\zeta(5),\ldots,\zeta(s)$ 中无理值的个数。用到分母上界 $B$ 为止的全部非整数分格，可以证明
$$
\liminf_{\substack{s\to\infty\\s\ {\rm 为奇数}}}
\frac{N_s(\log s)^{1/3}}{s^{2/3}}
\ge (1-Z_*)
\left(\frac{3\pi^2}{16(Z_*-W_*)}\right)^{1/3}
>1.57011,
$$
其中 $Z_*=3/\pi^2$，
$$
W_*=\frac5{24}\prod_{p\ {\rm 为奇素数}}
\left(1-\frac{2}{p^2}+\frac1{p^3}\right).
$$
关键改动是让全部尺度参与点态消元，并在失活估计中区分原分子为零的约分尺度和原分子非零却发生合并抵消的尺度。后者在自身尺度列上的三角结构给出较强的秩与权重估计。分析部分沿用固定跨度探针的闭式预算。 [固定跨度构造](odd-zeta-count-fixed-span.md) · [闭式指数预算](odd-zeta-count-fixed-span-limit.md)

## 全分格、点态消元与轨道

取全部尺度 $m=2,\ldots,B$，在尺度 $m$ 采样
$\Theta_m=\{b/m:1\le b<m\}$。该集合在 $\theta\mapsto 1-\theta$ 下不变，且对 $i>1$ 有
$$
\sum_{\theta\in\Theta_m}\zeta(i,\theta)=(m^i-1)\zeta(i).
$$
由此消元矩阵用 $(m^i-1)$ 作行。若选择的奇指数集合有 $r_0$ 个，则任意 $r_0$ 列独立。否则一个非零的
$\sum_i c_i(x^i-1)$
在这些 $r_0$ 个大于一的尺度以及 $x=1$ 上都为零，违反至多 $r_0$ 个正根的稀疏多项式界。取固定 $0<\gamma<Z_*$，令 $u=\lfloor\gamma B\rfloor$，$r_0=B-1-u$。
于是对 $N_s\le r_0$ 的反设，可把所有无理值的指标纳入消元。其余有理 ζ 值仍由固定因子 $A_0$ 清分母。

约分分母为 $d$ 的合并分子为
$$
P_d^\sharp(x)=\sum_{\substack{2\le m\le B\\d\mid m}}P_m(x),\qquad 2\le d\le B.
$$
这是对所有尺度的单位三角变换，故合并分子与原分子的张成维数相等。若原分子向量非零，至少有一个合并分子非零。原 Casoratian 递推的非零性恰需一个非零约分轨道：其 Cauchy 留数在轨道两端的符号相反，周期系数若存在便迫使同一个非零多项式正负相等。因此原来依靠私有轨道寻找非零合并分子的步骤可直接用此三角性满足。全分格仍是整数平移不变的非整数相位，原移位关系、共同根因子约去、反射和 Laurent 整数化适用。区别在于这里的 Hurwitz 权重是 $m^i-1$。 [原递推的非零性证明](https://github.com/janahesse580-star/odd-zeta-irrationality-count/blob/c5186ee897f1e274a68ceae923e64674bc6b94d5/paper.pdf)

轨道总权重和平方矩为
$$
Z=\sum_{2\le d\le B}\varphi(d),\qquad
Z_*=\lim_{B\to\infty}Z/B^2,\qquad
W_*=\lim_{B\to\infty}\frac1{B^3}\sum_{2\le d\le B}\varphi(d)^2 .
$$
一阶矩由 $\varphi(d)/d=\prod_{p\mid d}(1-1/p)$ 给出 $Z_*=\tfrac12\prod_p(1-1/p^2)$。二阶矩每个素数贡献 $1-2/p^2+1/p^3$；$p=2$ 的贡献是 $5/8$。这给出开头的 $Z_*,W_*$。若 $d>B/2$，其唯一的尺度原像是 $m=d$。其余轨道的总量 $U$ 满足 $U/B^2\to Z_*/4$。

## 失活根的秩界

记原分子中恒等于零的尺度数为 $b_0$，原分子张成维数为 $k$。在活跃原尺度上，限制消元矩阵仍保持任意 $r_0$ 列独立，因此其核维数为 $u-b_0$，消元行空间的非零向量至少支撑在 $u-b_0+1$ 个坐标上。若 $P_d^\sharp\equiv0$ 且 $P_d\not\equiv0$，把 $d$ 的活跃尺度指示行记为 $\rho_d$。这些行在模去消元行空间后的秩 $h$ 满足
$$
b_0+h\le u-k .
$$

所有 $P_d\equiv0$ 的失活轨道总权重由至多 $b_0$ 个欧拉函数值之和控制。奇数 $d$ 有 $\varphi(d)\le d$，偶数 $d$ 有 $\varphi(d)\le d/2$。按奇偶两类的线性上界对大值求和，任意 $v\in[0,1]$ 给出
$$
\frac1{B^2}\sum_{P_d\equiv0}\varphi(d)
\le v\frac{b_0}{B}+\frac14(1-v)_+^2
   +\frac12(1/2-v)_+^2+O(B^{-1}).
$$
误差对 $v$ 一致。令 $M(\delta)$ 为主项关于 $v$ 的最小值，其中 $\delta=b_0/B$。按最佳阈值是否低于 $1/2$ 分段，有
$$
M(\delta)=
\begin{cases}
\delta-\delta^2,& 0\le\delta\le1/4,\\
3/8-(1-\delta)^2/3,&1/4\le\delta\le1.
\end{cases}
$$
该函数递增，且 $M(\delta)\le\delta$。

其余失活轨道满足 $d\le B/2$。在其中取高组 $d>T$。每行的活跃坐标由 $d$ 的倍数给出，支撑至多 $\lfloor B/d\rfloor\le B/T$。若
$(h+1)B/T\le u-b_0$，
择取高组在商空间中的一组基后，每个其他高行与基行的差仍不能是非零的消元行空间向量。否则其支撑大小违反上界。因此高组实际行秩至多 $h$。另一方面，每个高行自己的列 $m=d$ 是活跃坐标；取各行自己的列，以 $d$ 排序后恰得对角全为一的上三角子矩阵。故高组本身最多有 $h$ 行，其总权重至多 $Bh/2$。

令 $x=b_0/u$、$y=h/u$，设 $z_B=Z/B^2$、$\gamma_B=u/B$。取有理界使对充分大的 $B$ 有
$$
z_-\le Z/B^2\le z_+,\qquad u/B=\gamma+O(B^{-1}),\qquad
U/B^2\le U_+=z_+/4 .
$$
采用 $z_-=0.30396354,\ z_+=0.30396356$。记 $A_B(x)=z_Bx-M(\gamma_B x)$，由于 $\gamma<Z_*$，对充分大的 $B$，该函数递增且非负。用
$$
A_-(x)=z_-x-M(z_+x)\le A_B(x)
$$
统一作下界。若 $A_B(x)+z_B y\ge U_+$，直接用 $U$ 控制非零原分子上的失活轨道，连同零原分子的贡献，失活总量至多 $Z(x+y)+O(B)$。

否则令 $Y(x)=(U_+-A_-(x))/z_-$，此时 $0\le y<Y(x)$。核验得到 $A_-(23/25)>U_+$，由 $A_B$ 单调性知 $x<23/25$。取
$$
T=\left\lceil\frac{B(h+1)}{u-b_0}\right\rceil .
$$
它满足前述支撑条件，且 $T/B=y/(1-x)+O(1/B)$。低组权重用 $\sum_{d\le T}\varphi(d)\le z_+T^2+O(1)$ 控制，连同高组的 $Bh/2$，只需验证
$$
 z_+\frac{y^2}{(1-x)^2}
 \le A_B(x)+(z_--z_+/2)y\qquad(0\le y\le Y(x)).
$$
两侧之差在减去右侧后关于 $y$ 凸，所以只需在 $y=0,Y(x)$ 检查。前者由 $A_B(x)\ge0$ 得到。对后者用 $A_-$ 代替右侧的 $A_B$，所需四次不等式为
$$
 (A_-(x)+(z_--z_+/2)Y(x))(1-x)^2-z_+Y(x)^2\ge0 .
$$
配套核验器以 $M$ 的分段界划分 $[0,23/25]$，再在每段作有理细分，将相应多项式写成 Bernstein 基，所有系数都严格为正。由此原 Casoratian 所需的统一根权重界成立：
$$
Z-Z_{\rm active}\le Z(x+y)+O(B)\le (Z/u)(u-k)+O(B).
$$

## 余体积、固定跨度探针与常数

令 $\mathcal A=1+2\tau$，根方程行数 $F=(\mathcal A/2)nZ+O_s(1)$，偶次数上界 $D=2\lfloor(1+\eta)F/u\rfloor$，$\eta=Es/B^2$。上述失活界给移位余子式的度数预算
$d_*\le 2\eta F+O(nB)+O_s(1)$。
在 $B\asymp (s^2/\log s)^{1/3}$ 时，$O(nB)=o(ns)$，原来近满维的探针行列式比较因此仍成立。

整数根格的两项公因子仍适用：对同一约分分母，展开子式时不同根行要选不同的偶次数层；对 $n<p\le Bn$，按平方余数包分组。两项分别给出含 $W_*$ 的节省和辅助素数节省，因而在原固定跨度证明的极限高度公式中正确的剩余量为 $V_*=Z_*^2/\gamma-W_*$。这些步骤只要求轨道分母至多 $B$（本例比半格的 $2B$ 更小），不要求分母为偶数。 [最大子式与高度推导](https://github.com/janahesse580-star/odd-zeta-irrationality-count/blob/c5186ee897f1e274a68ceae923e64674bc6b94d5/followup/paper.pdf)

固定跨度探针的实指数只依赖于公共核、窗口比例及 $\xi=(1+2\tau)EZ_*/2$，因此对新的全分格仍使用其 $\pi^2/8$ 的极限预算。先选固定有限的窗口参数，再令 $s\to\infty$，可取任意
$\beta^3<3\pi^2/(16V_*)$。
在 $B=\lfloor\beta(s^2/\log s)^{1/3}\rfloor$ 上，反设 $N_s\le r_0$ 产生整数行列式矛盾，得 $N_s>r_0$。每个固定 $\gamma<Z_*$ 都给出相应的计数下界，故可在取完 $s$ 的极限后令 $\gamma\uparrow Z_*$。所得系数严格位于 $(1.57011,1.57012)$。 [精确核验](../checks/odd-zeta-count-all-full-grids-check.py)
