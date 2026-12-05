# 十五素数条件化的奇 ζ 无理值计数下界

令 $N_s$ 为 $\zeta(3),\zeta(5),\ldots,\zeta(s)$ 中无理值的个数。则

$$
\liminf_{\substack{s\to\infty\\s\text{ 为奇数}}}\frac{N_s(\log s)^{1/3}}{s^{2/3}}>1.72553601.
$$

在[十四素数条件化](odd-zeta-count-fourteen-prime.md)的截断和剩余欧拉积条件中加入 $47$。取 $c=4363/10000$ 和 $\gamma=34746519/100000000$。各整除型的密度、上下有向费用、网格 80 和固定支撑储备采用相同定义。对深度达到 18 且原判据尚未接受的矩形，用 $v_1\ge1/40$ 作额外的连续支撑反解。

全域检查接受 1,455 个有理矩形并排除 5 个。其中 65 个由额外截止关闭，最大已接受深度为 37，最小规范化余量超过 $1.24\cdot10^{-12}$。代入[全分格公式](odd-zeta-count-fixed-span-limit.md)，有理立方比较给出严格区间 $(1.72553601,1.72553622)$。

从仓库根目录运行 `python -B advances/checks/odd-zeta-count-fifteen-prime-check.py` 作完整核验。`--coefficient-only` 运行同一参数的最终有理比较。
