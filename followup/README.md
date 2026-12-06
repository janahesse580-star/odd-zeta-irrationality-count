# Determinants of rational probes and an improved bound for irrational odd zeta values

This follow-up records rounds 21–23. The [revised full-grid paper](../advances/paper.pdf) gives the current counting bound, with coefficient strictly above $1.72553601$ on the same scale.

Let $N_s$ count the irrational values among $\zeta(3),\zeta(5),\ldots,\zeta(s)$, with $s$ odd. The [preprint](paper.pdf) proves

$$
\liminf_{\substack{s\to\infty\\s\ \mathrm{odd}}}
\frac{N_s(\log s)^{1/3}}{s^{2/3}}
\ge \frac{137514134039}{214375000000}.
$$

The three stages in the paper are the research rounds numbered 21, 22, and 23.

| Round | Refinement | Certified constant |
| --- | --- | ---: |
| 21 | [Maximal-minor divisibility from all reduced denominators](notes/odd-zeta-count-all-orbit-content.md) | 0.34985809584606… |
| 22 | [Average decay via integral probe determinants](notes/odd-zeta-count-average-probe.md) | 0.406696797593003… |
| 23 | [Even change of basis and Chebyshev approximation](notes/odd-zeta-count-even-probe-volume.md) | 0.6414653482868805… |

The manuscript uses the common kernel and the difference equation of the [first preprint](../paper.pdf). The Chinese companion notes give the [half-grid identity](notes/odd-zeta-count-half-step.md), the [paired rational tests](notes/odd-zeta-count-rational-tests.md), the [adaptive rank estimate](notes/odd-zeta-count-full-antichain.md), the [full-decay probes](notes/odd-zeta-count-full-decay.md), and the [four-band antichain](notes/odd-zeta-count-multiplier-antichain.md). The paired-test note derives its Hurwitz formula on the original full grids. For half-grid sampling use the formula $(2^i-1)m^i$ from the half-grid note.

## Exact arithmetic checks

Run from the repository root using Python 3.9 or later. The scripts use the standard library.

~~~sh
python followup/checks/odd-zeta-count-all-orbit-content-check.py
python followup/checks/odd-zeta-count-average-probe-check.py
python followup/checks/odd-zeta-count-chebyshev-probe-check.py
~~~

The certificate scripts bound the interval endpoints and the strict inequalities in the proof. The [LaTeX source](paper.tex) can be compiled by running the following command from the repository root.

~~~sh
tectonic -X compile --outdir followup followup/paper.tex
~~~
