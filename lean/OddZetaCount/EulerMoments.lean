import OddZetaCount.EulerList
import OddZetaCount.PriceFactors

/-!
# Directed Euler moments for the finite interpolation mask

All comparisons use products of natural numbers. No transcendental
approximation or rounding is required. The balanced trees run through
the complete prime set with 19 < p ≤ 100000.
-/

set_option autoImplicit false

namespace OddZetaCount.PriceCubic

open Finset

set_option maxRecDepth 4096
set_option maxHeartbeats 5000000

theorem extra_product_A :
    1000000 * (∏ p ∈ extraPrimes, numA p) ≤ 989734 * (∏ p ∈ extraPrimes, den p) := by
  rw [listedProduct_eq, listedProduct_eq]
  decide +kernel

theorem extra_product_B :
    10106295 * (∏ p ∈ extraPrimes, den p) ≤ 10000000 * (∏ p ∈ extraPrimes, numB p) := by
  rw [listedProduct_eq, listedProduct_eq]
  decide +kernel

theorem extra_product_C :
    10000000 * (∏ p ∈ extraPrimes, numC p) ≤ 10216408 * (∏ p ∈ extraPrimes, den p) := by
  rw [listedProduct_eq, listedProduct_eq]
  decide +kernel


/-- Directed bounds for the true finite Euler moments. -/
theorem interpolation_moment_bounds :
    eulerMoment extraPrimes 1 ≤ 989734 / 1000000 ∧
    10106295 / 10000000 ≤ eulerMoment extraPrimes (-1) ∧
    eulerMoment extraPrimes (-2) ≤ 10216408 / 10000000 :=
  moment_bounds_of_integer extra_product_A extra_product_B extra_product_C

/-- The normalized finite interpolation expectation clears one half. -/
theorem interpolation_weightedTable_above_half :
    1 / 2 < weightedTable extraPrimes / eulerMoment extraPrimes 1 :=
  weightedTable_above_half_of_integer extra_product_A extra_product_B extra_product_C

end OddZetaCount.PriceCubic
