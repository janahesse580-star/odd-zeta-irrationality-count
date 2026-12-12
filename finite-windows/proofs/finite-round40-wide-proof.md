# 有限对数范数的素数尾项与欧拉权

取 \(P_0=\{2,3,5,7,11\}\)，\(\psi(d)=d\prod_{p\mid d,\ p\in P_0}(1-1/p)\)，\(\mathcal D_\gamma(T)=\{d\le T:\psi(d)\le\gamma T\}\)。本轮收紧的是有向实侧中使用的归一化素数对数费用

\[
L(T)=\frac1{T^2}\sum_{d\in\mathcal D_\gamma(T)}
\varphi(d)\sum_{p\mid d}\frac{\log p}{p-1}.
\]

对小素数用第 39 轮的传递矩直接给出条件权重上界。对大素数，先找一个对所有实尺度 \(S>0\) 同时有效的欧拉权上界。按模 \(2310\) 的整除型分开。设一型密度为 \(\rho\)，代理权为 \(\delta d\)，截断长度为 \(bS\)，计数误差的振幅为 \(\omega\)。分部求和给

\[
\sum_{d\le bS,\ d\ {\rm 在该型}}d
\le \frac{\rho b^2S^2}{2}+\omega b S.
\]

因 \(\varphi(d)\le\psi(d)\)，各型相加得到 \(Z(S)=\sum_{\mathcal D_\gamma(S)}\varphi(d)\le P_\gamma S^2+E_\gamma S\)，其中 \(P_\gamma=\sum\rho\delta b^2/2\)、\(E_\gamma=\sum\omega\delta b\)。这两个常数由实际的分母池截断计算。对 \(p\notin P_0\)，欧拉函数的一次矩缩放式给出

\[
\frac{1}{T^2}\sum_{\substack{d\in\mathcal D_\gamma(T)\\p\mid d}}\varphi(d)
=\frac{p-1}{T^2}\sum_{j\ge1}Z(T/p^j)
\le\frac{P_\gamma}{p+1}+\frac{E_\gamma}{T}.
\]

因此，素数 \(p>H\) 的总对数费用至多为

\[
P_\gamma\sum_{p>H}\frac{\log p}{p^2-1}
+\frac{E_\gamma(\log T_0+5)}{T_0}\quad(T\ge T_0).
\]

这里使用已有的 \(\sum_{p\le T}\log p/(p-1)\le\log T+5\) 与相应的递减性。以前尾项中的 \(1/2\) 现可替换为实际 \(P_\gamma\)。每个选定的小素数截点重新比较，最终取旧对数费用界与新界的较小值。第 21 轮旧尾项（finite-round21-periodic-pool-proof.md） · 第 39 轮条件矩算法（finite-round39-wide-proof.md） · 有限素数对数和（finite-dense-factorial-proof.md）

## 有理包住完整素数级数

由绝对收敛的欧拉积取对数导数，

\[
\sum_p\frac{\log p}{p^2-1}
=-\frac{\zeta'(2)}{\zeta(2)}
=\frac{\sum_{n\ge2}\log(n)/n^2}{\sum_{n\ge1}1/n^2}.
\]

两列在 \(N=1024\) 截断，逐项有向取整。分子余项用 \(\int_{N+1/2}^\infty \log(x)x^{-2}\,dx=(1+\log(N+1/2))/(N+1/2)\) 上估，这是凸性对每个整数中心的中点不等式。分母余项至少为 \(1/(N+1)\)。完整素数和上界减去各截点前已经核验的下界，给出所需的有理尾界。这里的无穷级数只用于显式尾项上估，区间计数仍逐个使用有限端点。[欧拉积](https://dlmf.nist.gov/25.2.iv) · 有理计算（finite-round40-wide-logcost.py）

三组整数审计对每个分母重建实际欧拉权和素数因子。\(T=500000\) 时，按 \(10^9\) 向上取整的归一化额度从 261,759,449 降至 236,986,468。在 \(T=10^{12}\)、\(\gamma=2/5\) 时，从 247,140,170 降至 240,280,452。阶数和有限区间的其余比较均独立重算。整数审计（finite-round40-wide-audit.log）

在 \(T_0=500000,5000000,10^{12}\) 的三个指定门槛处，分别以相同截断、形状和素数储备重做有向比较。旧对数费用在三处均未通过，新费用的实侧余量依次至少为 \(0.010044,0.039307,0.307933\)。七档的首尺度个数逐模 \(2310\) 余类独立核验。单变量费用对照（finite-round40-wide-control.log） · 七档首尺度（finite-round40-wide-count.log）

每档使用 \(q_T=\lceil\sqrt{T\ell_{\rm up}(T)}\rceil\)。若 \(B\ge(A-2)(cTq_T+2)\)，则
\[
N(A,B)\ge|\mathcal D_\gamma(T)|-\lfloor\alpha T\rfloor+1.
\]
以 \(A=3\) 为例，取 \(T=T_0=500000\)、\(\gamma=3/8\)、\(\alpha=137/500\)、\(c=17157/100000\)。此时 \(q_T=2562\)，门槛 \(cTq_T+2=219781172\) 的下一个奇数为 \(219781173\)。实际分母池有 \(337004\) 个元素，因此
\[
N(3,219781173)\ge337004-137000+1=200005.
\]
第 39 轮完整组合器在相同端点给出的下界为 \(198321\)。首尺度计数（finite-round40-wide-count.log） · 同端点比较（finite-round40-wide-prefix.log）

非前缀见证取 \(A=10^{40}+1\)、\(B=863969187760000002(A-2)+1\)。冻结完整组合器给出 403,227,368,830，同一有限窗的新下界为 403,752,886,000，增加 525,517,170。由于所有旧锚都在该左端以前，冻结程序以精确的反向容量闭包计算各锚距离。非前缀冻结比较（finite-round40-wide-nonprefix.log）

前缀 \([3,760940494160000003]\) 的下界从 369,970,701,139 提到 371,003,990,800，增加 1,033,289,661。它使用 \(T_0=10^{12},\gamma=3/8\)。同端点比较（finite-round40-wide-prefix.log）
