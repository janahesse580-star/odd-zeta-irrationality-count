# Moving-window bounds and early refinements of the Hankel method

Let $s$ be odd, let $h\ge0$ be even, and put $X=s/(h+1)$. Write $N(s,h)$ for the number of irrational values among $\zeta(h+3),\zeta(h+5),\ldots,\zeta(s)$ and set $c=\zeta(2)\zeta(3)/\zeta(6)$. All the window estimates below are uniform as $X$ tends to infinity. Taking $h=0$ recovers the corresponding whole-range estimates. The later [whole-range counting results](../README.md) give a larger order for $N(s,0)$.

## Moving lower endpoint

For every fixed $\varepsilon>0$, sufficiently large $X$ gives

$$
N(s,h)\ge (2\sqrt c-\varepsilon)\sqrt{\frac{X\log\log X}{\log X}}.
$$

For example, choosing a lower endpoint at $s^a+O(1)$ for fixed $0<a<1$ gives a lower bound of order $\sqrt{s^{1-a}\log\log s/\log s}$ for the count above that endpoint. The proof differentiates the entire kernel $h$ times, gives the fractional roots multiplicity $h+1$, and proves Hankel nonvanishing for the resulting derivative functional. The same construction gives an explicit second-order window estimate. [Proof and parameters](odd-zeta-count-moving-window.md) · [Exact checks of local identities](../checks/odd-zeta-count-moving-window-check.py)

## Optimal Taylor basis and the smaller-order terms

Let $d_n=\operatorname{lcm}(1,\ldots,n)$ and $a_p=v_p(d_n)$. For degree $i$, the least possible valuation of the leading coefficient under the conditions $d_n^j U^{[j]}(k)\in\mathbb Z$ for all $j\ge0$ and $k\in\mathbb Z$ is

$$
-\sum_{v=1}^{a_p}\left\lfloor\frac{i}{p^v}\right\rfloor.
$$

Normalized rising factorials attain the bound simultaneously at all primes. Interpolation also proves optimality from finite-order data at the pole centers in the degree range specified in the proof. Combining this basis with the real zeros of the Hankel test polynomials gives the third-order term in the counting bound. [Integral basis and third-order proof](odd-zeta-count-integral-basis.md) · [Finite interpolation checks](../checks/odd-zeta-count-integral-basis-check.py)

Write $L=\log X$, $u=\log L$, and $r=\gamma+\log 2-3/2$, where $\gamma$ is the Euler–Mascheroni constant. The implicit form gives

$$
\frac{N(s,h)^2 L}{4cX}\ge D_*(u)-2e^{-u/5},\qquad
D_*(u)=y+y^{-1}-r-3,\qquad y+\log(4yD_*(u))=u+r+1.
$$

The solution is the unique $y>1$ for which $D_*(u)>0$. Its expansion gives the second- and third-order terms and the explicit fourth-order term. The new window theorem and these estimates build on the Hankel method of Fischler, Lai, Sprang and Zudilin. [Implicit bound and proof](odd-zeta-count-implicit-bound.md) · [Numerical expansion check](../checks/odd-zeta-count-implicit-bound-check.py) · [Second-order bound](odd-zeta-count-refinement.md) · [Row estimates](odd-zeta-count-analytic.md) · [Source paper](https://arxiv.org/abs/2611.16156)

## Semiprime denominators

The intermediate semiprime construction gives $\liminf_{s\to\infty,\,s\text{ odd}} N(s,0)\log s/[s^{2/3}(\log\log s)^{2/3}]\ge 3/100$ by grouping shared roots over reduced denominators. [Semiprime proof](odd-zeta-count-semiprime-grid.md)
