# 阶梯分母池与更多完整组的有限区间证书

设 \(A,B\) 是给定有限闭区间内首尾不小于 3 的奇数。取 \(0<\gamma_k<\cdots<\gamma_1\le\rho_1<\cdots<\rho_k=1\)。池为
\[
\mathcal P(T)=\bigcup_{i=1}^k \{d\le\rho_iT,\ \varphi(d)\le\gamma_iT\},\qquad
s_d=\min_i\max\!\bigl(\lceil d/\rho_i\rceil,\lceil\varphi(d)/\gamma_i\rceil\bigr).
\]
每层对 \(d,\varphi(d)\) 分别向下闭合，所以取因子时保持入池。由于 \(\varphi(d)\le d\) 且 \(\gamma_1\le\rho_1\)，严格有 \(d\le s_d\le\lceil d/\gamma_1\rceil\)。第 39 轮逐尺度费用证明中，首个真倍数与相邻支撑的结论只用到这两个坐标的单调性。例如 \(j\ge3\) 时 \(2d\le jd\) 且 \(\varphi(2d)\le\varphi(jd)\)，所以一旦任何真倍数入池，\(2d\) 已入池。三层筛的 800 个真整数尺度单独用最大公约数重建欧拉权与入池、质量和平方矩。第 39 轮两层筛及相邻支撑（finite-round39-pool-proof.md） · 阶梯筛审计（finite-round40-pool-stair-audit.log）

## 由真实缺席倍数延长的完整组

取 \(v>T/19\) 且 \(\gcd(v,2310)=1\)。若 \(13v\) 和 \(17v\) 均不在池，则 \(v\) 在池中的所有倍数均写作 \(jv\)，其中 \(1\le j\le18\) 且 \(j\) 只含素因子 \(2,3,5,7,11\)。若允许的 \(j\) 有素因子 13 或 17，则由于取因子封闭，对应的 \(13v\) 或 \(17v\) 也已入池。故不同 \(v\) 的组不交，组内元素在池中的任何倍数也在同组。各分母的欧拉权严格按 \(\varphi(jv)=\varphi(j)\varphi(v)\) 计算。原来只用 \(v>T/13\) 的组全部包含在这一条件中。

保持 \(v\) 固定后，整数范围以 \(19v-1,s_{13v}-1,s_{17v}-1\) 同时截取，再按各 \(s_{jv}\) 切分。组大小至多 16 时复用有理行空间的完整秩枚举。实际价格 \(p_T\) 下，按组取既有成对、相邻费用与完整组费用的较小值，两者之差的正部作为一次性扣除。入池墙、交点与削减都是整系数仿射事件。审计在 720 个有理尺度逐个重建 37,031 个实际组及旧局部预算，逐个比较真正的支撑和差分账本。新增的 3,030 组中，有 692 组出现正节省，521 个尺度的二阶收费严格降低。组内有理秩枚举（finite-round38-wide-proof.md） · 扩展组费用（finite-round40-pool-groups.py） · 直接重建审计（finite-round40-pool-group-audit.log）

## 有限证书与旧窗口对照

对每个入选的整数尺度 \(T\) 取显式 \(q_T=\lceil\sqrt{T\ell_{\rm up}(T)}\rceil\)。有向算术、支撑与实侧核验共同给出
\[
B\ge (A-2)(cTq_T+2)\quad\Longrightarrow\quad
N(A,B)\ge|\mathcal P(T)|-\lfloor\alpha T\rfloor+1.
\]
每个已证档位有连续覆盖且互不重叠的有理盒。浮点只侦察候选。严格提高表使用核对 SHA-256 后的第 39 轮完整组合器，并且同一行的首尾奇端点完全相同。核验入口（finite-round40-pool-stairs.py） · 冻结比较器（finite-round40-pool-compare.py）

| 整数尺度 | 门槛参数 \(c\) | 有理盒 | 标量余量下界 |
|---|---:|---:|---:|
| 3115–3185 | 53/200 | 5 | 0.009844 |
| 3120–3180 | 2483/10000 | 7 | 0.071426 |
| 5510–5670 | 2517/10000 | 4 | 0.033783 |
| 5525–5625 | 2069/10000 | 5 | 0.017010 |
| 5510–5630 | 2347/10000 | 5 | 0.020778 |
| 8780–8960 | 431/2000 | 6 | 0.000901 |

六个档位共覆盖 413 个不同整数尺度。32 个有理盒的容量和标量余量严格为正。同一档中所用的池与参数由核验日志逐条给出。六档有理核验（finite-round40-pool-final-replay.log）

| 奇数区间 | 第 39 轮完整下界 | 本轮分母池下界 | 提高 | 三层池给出严格提高 |
|---|---:|---:|---:|---|
| [3,125353] | 1372 | 1386 | 14 | 否 |
| [3,132641] | 1414 | 1440 | 26 | 是 |
| [3,137449] | 1443 | 1456 | 13 | 是 |
| [3,284201] | 2406 | 2424 | 18 | 是 |
| [3,304353] | 2526 | 2541 | 15 | 是 |
| [3,536001] | 3680 | 3718 | 38 | 是 |
| [3,560001] | 3782 | 3808 | 26 | 是 |

在 26 个固定的对照窗口中，表列的 7 个窗口有严格提高，其中 6 个有三层池的直接见证。各项提高由相应档位的完整有理核验给出。在六个档位的中点固定参数作对照，扩展组均节省了取整前的组费，取整后的二阶费用在扩展前后均为零。因此，上表的端点下界提升不能单独归因于扩展组。冻结基线（finite-round40-pool-baseline.log） · 同端点核对（finite-round40-pool-windows.log） · 组费对照（finite-round40-pool-group-control.log）

在冻结压缩包与本目录或其上一级同在时，可按下列命令重放。各运行保留断言。

```powershell
python -u finite-round40-pool-groups.py --audit > finite-round40-pool-group-audit.log
python -u finite-round40-pool-stairs.py --audit > finite-round40-pool-stair-audit.log
python -u finite-round40-pool-stairs.py > finite-round40-pool-final-replay.log
python -u finite-round40-pool-stairs.py --control > finite-round40-pool-group-control.log
python -u finite-round40-pool-compare.py --baseline-only --right 108903 116251 119027 122505 124557 125353 131179 132641 137449 139365 140089 146743 236517 250241 265813 270161 280145 284201 299201 304353 319645 485001 503001 516001 536001 560001 > finite-round40-pool-baseline.log
python -u finite-round40-pool-verify.py > finite-round40-pool-windows.log
```
