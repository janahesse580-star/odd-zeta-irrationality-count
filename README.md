# A lower bound for irrational odd zeta values

**Full-grid counting and relative Smith factors · Revised 6 December 2026 · JanaHesse580**

The revised counting paper proves

$$
\liminf_{\substack{s\to\infty\\s\text{ odd}}}
\frac{N_s(\log s)^{1/3}}{s^{2/3}}>1.72553601,
$$

where $N_s$ counts the irrational numbers in $\zeta(3),\zeta(5),\ldots,\zeta(s)$. The proof uses fifteen cap primes through $47$. The revised companion paper includes exact fixed-prime Smith layers and a joint unit minor for a growing-prime family.

- [Current full-grid counting paper](advances/paper.pdf) · [LaTeX](advances/paper.tex)
- [Current relative Smith factor paper](advances/growth-order.pdf) · [LaTeX](advances/growth-order.tex)
- [Root-grid addenda on Smith layers, common prime bands, and dense elimination](advances/README.md#root-grid-addendum)
- [Historical milestones, proofs and Python checkers](advances/README.md)

## First follow-up, historical version

**5 December 2026 · JanaHesse580**

The follow-up improves the lower limit of $N_s(\log s)^{1/3}/s^{2/3}$ over odd $s$ to $137514134039/214375000000=0.6414653482868805\ldots$. It collects three refinements using the full reduced-denominator orbit set, integral probe determinants, and Chebyshev approximation in a squared variable.

- [Follow-up preprint](followup/paper.pdf)
- [Follow-up LaTeX source](followup/paper.tex)
- [Companion proofs and reproducible checks](followup/README.md)

## First preprint, historical version

**Preprint v1 · 5 December 2026 · JanaHesse580**

Let $N_s$ count the irrational numbers among $\zeta(3),\zeta(5),\ldots,\zeta(s)$ for odd $s$. This paper proves

$$
\liminf_{\substack{s\to\infty\\ s\ \mathrm{odd}}}
\frac{N_s(\log s)^{1/3}}{s^{2/3}}
\ge \frac{3964143}{100000000}=0.03964143 .
$$

The proof constructs auxiliary polynomials separately for different denominators. A difference equation supplies a nonzero linear form, shared grid zeros reduce its test degree, and arithmetic divisibility of the root-equation minors reduces coefficient height.

- [Read the preprint](paper.pdf)
- [LaTeX source](paper.tex)
- [Proof development and acknowledgments](PROVENANCE.md)

## Earlier bounds included in the paper

| Construction | Lower bound from the corresponding stage |
| --- | --- |
| Prime denominators and common shift zeros | $\liminf N_s\log s/s^{2/3}\ge 0.070965$ |
| Dense composite denominators | $\liminf N_s(\log s)^{1/3}/s^{2/3}\ge 0.002948$ |
| Dense composite denominators and two families of minor divisors | $\liminf N_s(\log s)^{1/3}/s^{2/3}\ge 0.03964143$ |

All limits are over odd $s$. A final section gives finite tests, including $N_{1\,000\,001}\ge166$ and $N_{10\,000\,001}\ge654$.

## Reproduce the exact arithmetic checks

The scripts use Python 3.9 or later and the standard library. Run them from the repository root.

```sh
python checks/odd-zeta-count-two-thirds-check.py
python checks/odd-zeta-count-dense-composite-check.py
python checks/odd-zeta-count-dense-height-check.py
python checks/odd-zeta-count-finite-check.py
```

The scripts check parameter inequalities, finite determinant divisibility and the finite-cutoff certificates. The general arguments and limit estimates are in the paper.

To rebuild the PDF with Tectonic, run `tectonic paper.tex`.
