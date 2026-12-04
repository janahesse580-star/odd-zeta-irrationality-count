# Proof development and acknowledgments

The manuscript consolidates three successive bounds from the same project on ordinary Riemann zeta values at positive odd integers.

- Prime denominators and the shared zeros of shifted polynomial minors raised the growth order to $s^{2/3}/\log s$.
- Dense composite denominators raised it to $s^{2/3}/(\log s)^{1/3}$. The new step was to bound the losses from overlapping grids by the rank of the corresponding incidence rows.
- Divisibility of maximal minors and a weighted choice of denominators raised the constant at the new order to $0.03964143$.

The study grew out of earlier work on $\zeta(7)$. Two techniques carried forward: the positive-root proof of generalized Vandermonde invertibility and local Taylor expansions organized by square residue classes. The original $\zeta(7)$ problem and the present counting theorem concern different conclusions.

The proof uses the integerization and shift ideas from [Fischler, Lai, Sprang and Zudilin](https://arxiv.org/abs/2611.16156) and the refined [Siegel lemma of Bombieri and Vaaler](https://doi.org/10.1007/BF01393823). A previously verified explicit prime estimate in the [Goldbach workbench](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/fd33419e03def610484010776c3d8edcdedfb029/lean/Conjectures/Cuts/Task6cbdaf9711f03fb9f6b25767.lean#L17105) was also used during development to give an explicit starting point for one prime interval estimate. The manuscript uses the ordinary prime number theorem for its asymptotic estimates.

The research and manuscript preparation used AI assistance. The preprint is released for review, with the mathematical arguments and exact-arithmetic checks provided separately.
