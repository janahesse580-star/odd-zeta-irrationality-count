# Explicit finite-interval bounds for irrational odd zeta values

[Chinese paper (PDF)](paper.pdf) · [GitHub text](paper.md) · [HTML](paper.html) · [Endpoint table (TSV)](historical-window-bounds.tsv) · [SHA-256 checksums](SHA256SUMS.txt)

For odd integers $3 \le A \le B$, let $N(A,B)$ count the odd indices $j$ in $[A,B]$ for which $\zeta(j)$ is irrational. The paper proves two uniform bounds for odd $A \ge 5$. The last column gives the corresponding fixed-prefix result for $A=3$.

| Lower bound for $N(A,B)$ | Sufficient condition for odd $A \ge 5$ | Fixed prefix |
| ---: | --- | --- |
| 50 | $B \ge 1171(A-2)$ | $N(3,1221) \ge 50$ |
| 22 | $10B \ge 4049(A-2)$ | $N(3,413) \ge 22$ |

The short prefixes ending at 245, 277 and 287 contain at least 15, 16 and 17 irrational odd zeta values, respectively. The paper also gives explicit bounds for much larger intervals. Section 1 discusses the stronger algebraic independence result and the historical context for these finite certificates.

## Proof notes

- [Fixed-span probes](proofs/finite-github-fixed-span-proof.md) and [pools including the integer phase](proofs/finite-slide-integer-pools-proof.md)
- [Uniform thresholds](proofs/finite-round40-uniform-proof.md) and [short fixed intervals](proofs/finite-round40-fixed-proof.md)
- [Divisor pools](proofs/finite-round40-pool-proof.md) and [prime logarithm estimates for wide intervals](proofs/finite-round40-wide-proof.md)

## Comparisons and verification

The [table](historical-window-bounds.tsv) records 691 strict improvements at unchanged endpoints. Its `comparison` column identifies the historical baseline used for each row. The totals are 499 full-calculator comparisons (`full`), 36 direct-certificate comparisons (`direct`) and 156 historical sample comparisons (`sample`). The 24 rows from stage 40 compare against the stage 39 calculator. Read the endpoint columns as integers or text to retain every digit.

The final local arithmetic replay checked the 24 stage 40 improvements, seven wide-interval profiles and the two uniform thresholds. The following SHA-256 digest identifies the local archive `finite-zeta-window-round40-certificates.zip` used for the replay.

```text
03c8fb7a8c0c48668d26a5a29a1e8e03d7c6701985b3c9d52baacd2b8479391b
```

This directory contains the paper, table and six proof notes. The cumulative archive and the historical scripts, logs and baselines cited by filename in those notes remain in the research archive. The commands in the notes require those files. The arithmetic checks cover numerical certificates. A complete Lean verification of the finite-interval paper remains open.

To verify the 11 files listed in the public manifest, run `sha256sum -c SHA256SUMS.txt` from this directory.

## Related asymptotic result

The [round 50 supplement](../advances/round50/round50.md) gives the coefficient $1.730833924012$ under the normalization of the [full-grid paper](../advances/paper.tex).
