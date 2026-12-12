# 固定短窗的无限进位尾与有限有向核验

记偶清分母阶为 \(S=B+1\)，真实根行长度为 \(L=\tau+1/2\)。沿用反射奇核、有效阶乘列整除、固定端点修正和第 39 轮高素数的平方类积分。固定偶阶证书（finite-round23-fixed-prefix-proof.md） · 高素数逐秩平方类积分（finite-round39-fixed-proof.md）

## 将中素数尾合为有限表

令 \(t=n/p\)，写 \(t=k+s\) 且 \(0<s<1\)，根格全容量为 \(f\)，周期 \(D=\operatorname{lcm}(2,\operatorname{den}(L))\)。选头界 \(H\)。对每个剩余类选 \(H\le K<H+D\)，据第 35 轮的精确平移公式，以 \(c_K(s)\) 表示锚带中的真实容量，则

\[
c_{K+mD}(s)=\frac{(K+s)c_K(s)+mD f s}{K+mD+s}\geq\min(c_K(s),fs).
\]

在锚坐标 \(x=1/(K+s)\) 的一段上，\(c_K\) 仿射，\(fs=f(1/x-K)\) 为凸函数。取后者在该段中点的下切线，对前者和这条切线取最小，再取非负部。在两条线及零线的交点处分段，得到容量的有理分段仿射下界 \(l(x)\)。中素数按 \(\lambda=p/n\) 积分。从锚带坐标变换到第 \(m\) 段的雅可比满足

\[
\left|\frac{d(1/(K+mD+s))}{d(1/(K+s))}\right|
=\frac{(K+s)^2}{(K+mD+s)^2}\geq\frac{K^2}{(K+mD)^2}.
\]

对 \(m=0,\dots,23\) 精确求和；从 \(m=24\) 起，用凸函数的梯形不等式给出余量下界。具体地，对 \(M=24\)、\(w(t)=K^2/(K+Dt)^2\)，

\[
\sum_{m\ge M}w(m)\geq\int_M^\infty w(t)\,dt+\frac12w(M)
=\frac{K^2}{D(K+DM)}+\frac{K^2}{2(K+DM)^2}.
\]

向下舍入后用这一常数乘各锚格的宽。由于层正部 \(\sum_{j\ge1}(\rho-f+c-uj/2)_+\) 对容量 \(c\) 单调且非负，合并后仍为整个尾部的逐秩下界。固定有限个倒数带后，按原证书取辅助参数的极限。再依非负性取有限带积分的上确界。计算继续对仿射层用正部积分的原函数，次梯度向下、截距扣费向上舍入。原精确头与合并的尾覆盖互不相交的中素数带。第 35 轮平移公式（finite-round35-short-proof.md） · 本轮尾格实现（finite-round40-fixed-tail.py）

三个小池的审计以独立整数墙扫描重建前四个平移期，在 32,232 个按端点、中点、平移期组成的检查中逐项核验容量下界和测度比。最短已通过的固定前缀使用第 39 轮高素数逐秩积分。独立尾格审计（finite-round40-fixed-tail-audit.log）


## 已核对的固定证书

| 区间 | 偶清分母阶 \(S\) | 完整 R39 | R39 加 Davidson | 本轮下界 | 有向余量下界 |
| --- | ---: | ---: | ---: | ---: | ---: |
| \([3,245]\) | 246 | 14 | 14 | 15 | 9.45823 |
| \([3,277]\) | 278 | 15 | 15 | 16 | 32.60091 |
| \([3,287]\) | 288 | 16 | 16 | 17 | 5.87963 |

基线计算以 SHA256 `aa0580d5d8501e96ca8c31955b5e0558ff401212435a05d239248d69c356847e` 固定第 39 轮完整证书包。Davidson 附加基线使用同一冻结包的外部短窗开关。两条基线在本轮固定支线检查的 17 个候选右端一致。有向复算（finite-round40-fixed-initial-trial.log） · 冻结双基线（finite-round40-fixed-double-baseline.log）

冻结图中 \(1\) 到 \(3\) 到 \(5\) 的边各有权重 \(1\)，反向边各有权重 \(-1\)。因此把图的起点从 \(1\) 移到 \(3\) 或 \(5\) 后，到固定终点的最长路径权重分别精确减少 1 和 2。新前缀也可按左侧离开的奇点个数扣减。两次平移合计再给出六个严格同端点提升。九个固定窗的冻结比较（finite-round40-fixed-windows.log） · 冻结锚和平移交叉核验（finite-round40-fixed-verify.py）

```powershell
python -u finite-round39-fixed-capacity.py 15,246 16,278 17,288 --require-pass
python -u finite-round40-fixed-compare.py --both 245,15 277,16 287,17
python -u finite-round40-fixed-verify.py 245 277 287 --davidson
python -u finite-round40-fixed-tail.py --audit
```
