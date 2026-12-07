import OddZetaCount

/-!
# Kernel Axiom Audit for `OddZetaCount`

Verifies that every single declaration in namespace `OddZetaCount` depends exclusively
on Lean's three standard foundational axioms `[propext, Classical.choice, Quot.sound]`,
with zero `sorryAx`, zero custom axioms, and zero compiler-trust axioms
(`Lean.ofReduceBool`, `Lean.trustCompiler`).
-/

audit_project_axioms OddZetaCount

-- Direct `#print axioms` on flagship theorems
#print axioms OddZetaCount.oddZetaIrrationalCount_1001_ge_4
#print axioms OddZetaCount.oddZetaIrrationalCount_10001_ge_12
#print axioms OddZetaCount.oddZetaIrrationalCount_100001_ge_43
#print axioms OddZetaCount.oddZetaIrrationalCount_1000001_ge_166
#print axioms OddZetaCount.oddZetaIrrationalCount_10000001_ge_654
#print axioms OddZetaCount.oddZetaIrrationalCount_all_five_cutoffs
#print axioms OddZetaCount.oddZetaIrrationalCount_prime_two_thirds_over_log
#print axioms OddZetaCount.fixedSpanF_tendsto_pi_sq_div_eight
#print axioms OddZetaCount.fifteenPrime_counting_constant_gt_172553601
#print axioms OddZetaCount.fifteenPrime_within_point_seven_percent_of_ceiling
#print axioms OddZetaCount.fixedSpan_budget_implies_MainCountingStatement
#print axioms OddZetaCount.fifteenPrime_MainCountingStatement_of_fixedSpan
#print axioms OddZetaCount.limiting_arithmetic_ceiling_interval
#print axioms OddZetaCount.bombieri_vaaler_int
#print axioms OddZetaCount.capScales15_card_div_tendsto
#print axioms OddZetaCount.fullGrid_bernstein_64_intervals_pos
#print axioms OddZetaCount.Smith.fiveScale_smith_bounds
#print axioms OddZetaCount.Smith.thm6_limiting_ratios
#print axioms OddZetaCount.Smith.isolated_band_unit_minor_rank
