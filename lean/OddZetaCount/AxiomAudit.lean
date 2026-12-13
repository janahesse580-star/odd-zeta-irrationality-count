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
#print axioms OddZetaCount.RankAllocation.greedy_allocation
#print axioms OddZetaCount.RankAllocation.cap_rank_loss_of_prices
#print axioms OddZetaCount.RankAllocation.interpolation_bounds
#print axioms OddZetaCount.RankAllocation.round50_rank_loss
#print axioms OddZetaCount.Round50.cappedMask_factorization
#print axioms OddZetaCount.Round50.capScales_finiteMask_div_tendsto
#print axioms OddZetaCount.totient_moment_tail_normalized
#print axioms OddZetaCount.totient_moment_tendsto_of_mask
#print axioms OddZetaCount.totient_sum_tendsto15
#print axioms OddZetaCount.totient_sq_sum_tendsto15
#print axioms OddZetaCount.Round50.totient_sum_tendsto8
#print axioms OddZetaCount.Round50.totient_sq_sum_tendsto8
#print axioms OddZetaCount.fifteenPrime_scale_parameters
#print axioms OddZetaCount.Round50.eightPrime_scale_parameters
#print axioms OddZetaCount.exists_probe_completion
#print axioms OddZetaCount.probe_budget_exp
#print axioms OddZetaCount.FixedSpan.shiftK_tendsto
#print axioms OddZetaCount.FixedSpan.eventual_span
#print axioms OddZetaCount.FixedSpan.Probe.not_injective
#print axioms OddZetaCount.FixedSpan.counting8_of_probes
#print axioms OddZetaCount.FixedSpan.counting15_of_probes
#print axioms OddZetaCount.FixedSpan.eventual_cutoff_le
#print axioms OddZetaCount.exists_exception_padding
#print axioms OddZetaCount.Round50.eventual_cover
#print axioms OddZetaCount.Round50.eventual_loss
#print axioms OddZetaCount.Round50.counting_of_prices_and_probes
#print axioms OddZetaCount.exists_exception_padding_denominator
#print axioms OddZetaCount.RankAllocation.finiteMask_round50
#print axioms OddZetaCount.RankAllocation.large_support_point
#print axioms OddZetaCount.RankAllocation.strong_support_point
#print axioms OddZetaCount.Round50.smallWeight_bound
#print axioms OddZetaCount.Round50.capScales8_sdiff_card_bound
#print axioms OddZetaCount.Round50.scaled_loss_le
#print axioms OddZetaCount.Round50.eventual_large_support
#print axioms OddZetaCount.Round50.PriceLimits.eventual_prices
#print axioms OddZetaCount.Round50.counting_of_priceLimits_and_probes
#print axioms OddZetaCount.Round50.support_half
#print axioms OddZetaCount.Round50.Layers.bill_limit
#print axioms OddZetaCount.Round50.Layers.clipped_le_bill
#print axioms OddZetaCount.Round50.Layers.valid9
#print axioms OddZetaCount.Round50.eventual_all_clipped
#print axioms OddZetaCount.Round50.counting_of_allocations_and_probes
#print axioms OddZetaCount.Round50.Direct.directBudget_lower
#print axioms OddZetaCount.Round50.Direct.eval_price
#print axioms OddZetaCount.Round50.Direct.eventual_direct
#print axioms OddZetaCount.PriceCubic.interpolation_moment_bounds
#print axioms OddZetaCount.PriceCubic.interpolation_weightedTable_above_half
#print axioms OddZetaCount.PriceCubic.barePrice_recurrence
#print axioms OddZetaCount.PriceCubic.greedy_of_price_model
#print axioms OddZetaCount.FixedSpan.ProbeNumerators.exists_nonzero_row
#print axioms OddZetaCount.FixedSpan.factorial_row_injective
#print axioms OddZetaCount.PriceCubic.Cells.model_faithful
#print axioms OddZetaCount.PriceCubic.Cells.ten_integrals
#print axioms OddZetaCount.PriceCubic.Cells.eventual_greedy
#print axioms OddZetaCount.Round50.all_prices
#print axioms OddZetaCount.Round50.loss_unconditional
#print axioms OddZetaCount.Round50.counting_from_probes
#print axioms OddZetaCount.Round50.rank_window
#print axioms OddZetaCount.FixedSpan.fullGrid_integer_matrix
#print axioms OddZetaCount.FixedSpan.kernel_exists_probe
#print axioms OddZetaCount.FixedSpan.windowChange_budget
#print axioms OddZetaCount.FixedSpan.window_sum
#print axioms OddZetaCount.FixedSpan.gridGain_limit
#print axioms OddZetaCount.FixedSpan.integer_span
#print axioms OddZetaCount.FixedSpan.kernel_rows_eventually
#print axioms OddZetaCount.Round50.loss_grid
#print axioms OddZetaCount.Round50.counting_of_pi_budget
#print axioms OddZetaCount.FixedSpan.eventual_height_kernel
#print axioms OddZetaCount.Round50.degree_choice
#print axioms OddZetaCount.FixedSpan.kernel_extra_eventually
#print axioms OddZetaCount.Round50.actual_probes
#print axioms OddZetaCount.Round50.finite_bound_of_pi_budget
#print axioms OddZetaCount.Round50.original_counting
#print axioms OddZetaCount.Round50.original_counting_le
#print axioms OddZetaCount.Round50.original_counting_172553601
#print axioms OddZetaCount.kernel_strips
#print axioms OddZetaCount.semicircle_mean
#print axioms OddZetaCount.fixedSpanF_lt_pi_sq_div_eight
#print axioms OddZetaCount.FixedSpan.spanGain_limit
#print axioms OddZetaCount.FixedSpan.dominant_window
#print axioms OddZetaCount.Round50.realizes_probes
#print axioms OddZetaCount.Round50.original_probe_construction
#print axioms OddZetaCount.Round50.original_feasible
#print axioms OddZetaCount.Round50.counting_via_full_probes
#print axioms OddZetaCount.Round50.odd_cutoff_explicit
