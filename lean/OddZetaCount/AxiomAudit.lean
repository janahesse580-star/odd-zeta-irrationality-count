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
#print axioms OddZetaCount.capScales_card_div_tendsto
#print axioms OddZetaCount.zetaNat_three_round50_sharp
#print axioms OddZetaCount.Round50.eightPrime_correction_bound
#print axioms OddZetaCount.tailZ15_eulerProduct
#print axioms OddZetaCount.Round50.tailZ8_eulerProduct
#print axioms OddZetaCount.tailWPartial_tendsto
#print axioms OddZetaCount.W15Lower_le_actual
#print axioms OddZetaCount.W15Actual_lt
#print axioms OddZetaCount.fifteenPrime_actual_counting_constant_gt_172553601
#print axioms OddZetaCount.fifteenPrime_MainCountingStatement_of_actualFixedSpan
#print axioms OddZetaCount.Round50.capScales8_card_div_tendsto
#print axioms OddZetaCount.Round50.W8Lower_le_actual
#print axioms OddZetaCount.Round50.W8Actual_lt
#print axioms OddZetaCount.Round50.cap8_strict
#print axioms OddZetaCount.Round50.actual_constant_gt
#print axioms OddZetaCount.Round50.MainCountingStatement_of_actualFixedSpan
#print axioms OddZetaCount.RankAllocation.cap_rank_loss
#print axioms OddZetaCount.RankAllocation.allocation_family
#print axioms OddZetaCount.FixedSpan.feasibleBound_implies_step
#print axioms OddZetaCount.fifteenPrime_counting_of_feasibleBound
#print axioms OddZetaCount.Round50.counting_of_feasibleBound
#print axioms OddZetaCount.cap15_strict
#print axioms OddZetaCount.RankAllocation.elimination_min_support
#print axioms OddZetaCount.RankAllocation.combined_rank_le
#print axioms OddZetaCount.RankAllocation.cap_rank_loss_of_eliminates
#print axioms OddZetaCount.Round50.mask_multiples_pow_div_tendsto
#print axioms OddZetaCount.RankAllocation.cap_direct_allocation
