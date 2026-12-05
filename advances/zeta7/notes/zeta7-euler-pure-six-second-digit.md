# 纯六次高位修复的第二位与完整局部提升

对[高位薄带修复](zeta7-euler-pure-six-high-block.md)中两行满秩的素数 $q$，令已修复的 $X=Y=0$。此时有理头在 $q$ 处的深度至多七。再改变两个高位方向的下一位，可以把剩余第七层写成一个七次平面曲线。该曲线有一个光滑的有理无穷远点，因而对充分大的 $q$ 有光滑的仿射零点。这个点可继续提升到真实有理头在 $q$ 处完全整化。

## 按单位类计算的第七层

记 $\mathcal O_q=\mathbb Z_q[\omega]$、$w=\omega^q$。令 $U_\omega,V_\omega$ 是两个由高位变化产生的谱多项式，归一化为 $X(U)=1,Y(U)=0$ 和 $X(V)=0,Y(V)=1$ 模 $q$。实际高位变化可以带 $p^2$ 因子，因为 $p\ne q$。对整数参数 $s,t$ 改用
$$
 Q_\omega^{s,t}=Q_\omega+q(sU_\omega+tV_\omega),
 \qquad \phi_\omega(z)=Q_\omega^{s,t}(qz),
 \qquad J_\phi=[1/\phi_\omega]_{\le6}.
$$
这里 $Q_\omega^{s,t}(0)=1$ 精确保持。Frobenius 下界保证 $qU_\omega(qz),qV_\omega(qz)$ 都是 $\mathcal O_q$ 整系数，故 $\phi_\omega$ 为整。又 $q^3B$ 是整系数，对 $qz+k$ 代入后，$z^j$ 的系数至少含 $q^j$。所以 $\phi_\omega\bmod q$ 至多三次。两个方向的模 $q$ 增量为
$$
 b_1z+b_2z^2,
 \qquad b_1=s-(1+w^{-1})t,
 \qquad b_2=w^{-2}t .
$$

令 $M_{i,\omega}(Q)$ 表示只在单位类上对 $Q(s)/s^{7-i}$ 作带相位的 Abel 求和。在每个类 $s=b+qz$、$1\le b<q$、$z\ge0$ 中，先把分母展开到所需精度。例如模 $q^3$ 有
$$
 (b+qz)^{-h}\equiv b^{-h}
 \left(1-h qz/b+\binom{h+1}{2}q^2z^2/b^2\right).
$$
与 $q^2Q(b+qz)$ 的整系数多项式相乘，再用 Newton 基计算 Abel 值。任意固定精度只涉及多项式，且更高精度的结果相容。这里 $q^2Q(b+qz)$ 为整，是因为在 $q<a$ 的区间每个类至少保留一个根。Abel 泛函在 Newton 基的各值都整于 $q$，所以逐精度取值有效。

对任意同支撑的移位多项式，$q^2M_{i,\omega}(Q)\equiv0\pmod q$ 在取迹之前已成立。模 $q$ 时只剩单根类 $u\in T_q$。若 $b+k=u+\ell q$，则 $\ell=0,1$，而 $w^\ell(\ell w-1)=-1$。因此 Abel 相位和分母只取决于 $u$ 与 $u-k\pmod q$，同时 $c_k,c_{k+q}$ 互为相反数。这个论证对每个 $i$ 成立。给增量再乘 $q$ 后，$qM_{i,\omega}(Q^{s,t})\bmod q$ 与 $s,t$ 无关。

于是 $F(s,t)=q^7A(Q^{s,t})$ 是系数在 $\mathbb Z_q$ 的多项式。其模 $q$ 等于
$$
 -\operatorname{Tr}\left(
 \mathcal T_w\left(\frac{\phi_\omega J_\phi-1}{z^7}\right)
 +[z^6]J_\phi\cdot qM_{6,\omega}(Q)
 \right).
$$
单位类中 $i<6$ 的项因额外的 $q^{6-i}$ 而消失。第一项来自倍数类，第二项的次数至多六。更一般地，倍数类的逆截取各系数属于 $\mathcal O_q[s,t]$，单位类各 $qM_{i,\omega}$ 亦属于 $\mathcal O_q[s,t]$，所以这里的整性逐系数成立。

## 无穷远点与提升

$[z^i]J_\phi$ 关于 $s,t$ 的次数至多 $i$，其最高次部分来自 $(-b_1)^i$。因此 $F(s,t)\bmod q$ 的七次齐次部分为
$$
 (t-s)\operatorname{Tr}\bigl(w^2[s-(1+w^{-1})t]^6\bigr).
$$
这里使用 $\mathcal T_w(1)=w^2$、$\mathcal T_w(z)=-1$，以及 $b_2-w^2b_1=(t-s)w^2$。在齐次坐标 $[s:t:z]=[1:1:0]$，括号里的迹等于 $-1$，故此无穷远点光滑，且仅一个几何不可约分量通过它。该分量出现一次并在 Frobenius 下固定，因此在 $\mathbb F_q$ 上绝对不可约。

所选分量的次数至多七。对其光滑射影正规化用 Hasse–Weil 界得到 $q+O(\sqrt q)$ 个有理点。在无穷远点非零的整个齐次多项式的一个偏导，与所选分量没有共同分量。由 Bézout 界，去掉该偏导的零点和无穷远点只损失有界个数。故对充分大的 $q$，存在对整个仿射方程光滑的有理零点。

在该仿射点保持一个参数固定，并对另一个具有单位导数的参数做 Hensel 提升。求 $q^7A(Q^{s,t})\equiv0\pmod{q^7}$ 只需将这两个参数确定至模 $q^7$，亦即原移位多项式的高位系数至模 $q^8$。因此可使真实 $A$ 在这个局部完全整化。这是局部结论。不同素数的条件合并时，每增加一位也增加整数系数预算，这里没有声称额外的净指数节省。

[精确校验器](../checks/zeta7-euler-pure-six-second-digit-check.py) 在 $q=67$ 得到仿射光滑点 $(s,t)=(1,31)$，梯度为 $(19,16)$。从完整有理头的深度七出发，每一步直接复算完整有理值，得到深度依次六、五、四、三、二、一、零。另用四个方向核查了七次齐次部分。
