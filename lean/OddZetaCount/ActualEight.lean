import OddZetaCount.Round50
import OddZetaCount.ActualMoment

/-!
# Actual moments of the eight-prime cap

The Euler factors here are the original factors, without truncation.
The coefficient comparison and the strict cap inequality are unconditional.
The final transfer to irrationality counting explicitly states the remaining
fixed-span hypothesis.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000

namespace OddZetaCount.Round50

open Finset Filter Real

theorem capScales8_card_div_tendsto :
    Tendsto (fun B : ℕ => ((capScales capPrimes8 capVal8 B).card : ℝ) / (B : ℝ))
      atTop (nhds K8) := by
  exact capScales_card_div_tendsto _ _ (by decide) (by decide) (by norm_num [capVal8])

def W8Actual : ℝ :=
  (1 / 3 : ℝ) * tailWActual capPrimes8 * (rawMomentSum 2 capPrimes8 1 capVal8 : ℝ)

theorem W8Lower_le_actual : W8Lower ≤ W8Actual := by
  have hb := tailW8Lower_eulerProduct.const_mul
    (1000000532872520988585 / 1000000000000000000000 : ℝ)
  have htail : (1000000532872520988585 / 1000000000000000000000 : ℝ) * tailW8Lower ≤
      tailWActual capPrimes8 := by
    apply le_of_tendsto_of_tendsto hb (tailWPartial_tendsto capPrimes8)
    filter_upwards [eventually_ge_atTop 1300] with N hN
    exact eightPrime_correction_bound N hN
  have hraw : (0 : ℝ) ≤ (rawMomentSum 2 capPrimes8 1 capVal8 : ℝ) := by
    have h : (0 : ℚ) ≤ rawMomentSum 2 capPrimes8 1 capVal8 :=
      le_trans (by norm_num) cap8_rawMoment_bounds.2.2.2.2.1
    exact_mod_cast h
  unfold W8Lower W8Actual
  rw [mul_assoc (1 / 3 : ℝ) (1000000532872520988585 / 1000000000000000000000)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htail (by norm_num)) hraw

/-- A lower enclosure for Z keeps the strict cap condition despite its small margin. -/
theorem Z8_lower : (130922118954 / 1000000000000 : ℝ) ≤ Z8 := by
  have hnd : capPrimes8.Nodup := by decide
  have hp : 0 < ∏ p ∈ capPrimes8.toFinset, (1 - 1 / (p : ℝ) ^ 2) := by
    rw [List.prod_toFinset _ hnd]
    norm_num [capPrimes8]
  have hq : ∏ p ∈ capPrimes8.toFinset, (1 - 1 / (p : ℝ) ^ 2) ≤
      614233541119018455473 / 1000000000000000000000 := by
    rw [List.prod_toFinset _ hnd]
    norm_num [capPrimes8]
  have hpi : Real.pi < (314159265358979323847 / 100000000000000000000 : ℝ) :=
    by linarith [Real.pi_lt_d20]
  have hpi2 := pow_lt_pow_left₀ hpi Real.pi_pos.le (show (2 : ℕ) ≠ 0 by norm_num)
  have htail : (9897328315000469108 / 10000000000000000000 : ℝ) ≤ tailZ8 := by
    unfold tailZ8
    rw [le_div_iff₀ hp, le_div_iff₀ (pow_pos Real.pi_pos 2)]
    nlinarith
  have hz : (264560525401489219777 / 1000000000000000000000 : ℝ) ≤
      (rawMomentSum 1 capPrimes8 1 capVal8 : ℝ) := by
    simpa using (Rat.cast_le (K := ℝ)).mpr cap8_rawMoment_bounds.2.2.1
  unfold Z8
  nlinarith

theorem cap8_strict : (capVal8 : ℝ) * (gammaVal8 : ℝ) < Z8 := by
  refine lt_of_lt_of_le ?_ Z8_lower
  norm_num [capVal8, gammaVal8]

theorem W8Actual_lt : W8Actual < Z8 ^ 2 / (gammaVal8 : ℝ) := by
  have hw : (rawMomentSum 2 capPrimes8 1 capVal8 : ℝ) ≤
      100065155055054350635 / 1000000000000000000000 := by
    simpa using (Rat.cast_le (K := ℝ)).mpr cap8_rawMoment_bounds.2.2.2.2.2
  have ht := tailWActual_le_one capPrimes8
  have ht0 := tailWActual_nonneg capPrimes8
  have hw' : W8Actual ≤ (34 / 1000 : ℝ) := by
    unfold W8Actual
    nlinarith
  have hz := pow_le_pow_left₀ (by norm_num) Z8_lower 2
  have hg : (gammaVal8 : ℝ) = 330480387709 / 1000000000000 := by
    norm_num [gammaVal8]
  rw [hg, lt_div_iff₀ (by norm_num)]
  linarith

theorem actual_constant_gt :
    (1730833924012 / 1000000000000 : ℝ) <
      (K8 - (gammaVal8 : ℝ)) *
        (3 * Real.pi ^ 2 / (16 * (Z8 ^ 2 / (gammaVal8 : ℝ) - W8Actual))) ^ ((1 : ℝ) / 3) :=
  counting_constant_gt W8Lower_le_actual W8Actual_lt

theorem MainCountingStatement_of_actualFixedSpan
    (hstep : ∀ r β : ℝ, 0 < r → r < 1 → 0 < β →
      (2 * (Z8 ^ 2 / (gammaVal8 : ℝ) - W8Actual) / 3) * β ^ 3 < fixedSpanF r →
      ∀ᶠ k : ℕ in atTop, (K8 - (gammaVal8 : ℝ)) * β ≤ normalizedCountRatio (2 * k + 3)) :
    MainCountingStatement (1730833924012 / 1000000000000 : ℝ) :=
  MainCountingStatement_of_fixedSpan W8Lower_le_actual W8Actual_lt hstep

end OddZetaCount.Round50
