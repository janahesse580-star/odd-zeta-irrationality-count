import OddZetaCount.DirectGates
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace OddZetaCount.Round50.Direct
open AffineTree Finset RankAllocation Layers

def gross (B m : ℕ) :=
  directPrice (scales B) B (maskedWeight capPrimes8 B)
    (discount (scales B) capVal8 3) (ceiling:ℝ) m

lemma eval_price {B m : ℕ} (hB : 0 < B) (hm : m ∈ scales B) :
    (tree (pattern m)).eval ((m:ℝ)/B) = gross B m := by
  have hm' := (mem_Icc.mp (mem_filter.mp hm).1).1
  have hb : (0:ℝ) < B := by exact_mod_cast hB
  have he : (m:ℝ)/B ≤ ((1/6:ℚ):ℝ) ↔ 6*m ≤ B := by
    rw [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, div_le_div_iff₀ hb (by norm_num : (0:ℝ)<6),
      one_mul, mul_comm]
    exact_mod_cast Iff.rfl
  rw [tree, price, eval, gross, directPrice]
  by_cases hx : B < 6*m
  · rw [ite_eq_right (he.not.mpr (not_le_of_gt hx)), ite_eq_left hx,
      eval_test (mult_gate (j:=2) hB hm' (by decide)),
      eval_test (mult_gate (j:=3) hB hm' (by decide)),
      eval_test (mult_gate (j:=4) hB hm' (by decide)),
      eval_test (mult_gate (j:=5) hB hm' (by decide)), eval_block]
    have hf : (factor (pattern m):ℝ) * ((m:ℝ)/B) = maskedWeight capPrimes8 B m := by
      rw [factor_pattern, maskedWeight]
      ring
    simp only [hf, stop_eq, ← discount_three hx hm, target_late hx (j:=3) le_rfl,
      target_late hx (j:=5) (by decide)]
    have h₂ :
        (if live B m 2 then discount (scales B) capVal8 3 m +
          ((mult (pattern m) 2:ℝ)*((m:ℝ)/B) -
            (memo (mult (pattern m) 2) (mult (pattern m) 4)
              (live B m 4)).eval ((m:ℝ)/B)) else (ceiling:ℝ)) =
        targetBound (scales B) (maskedWeight capPrimes8 B)
          (discount (scales B) capVal8 3) ceiling m 2 := by
      rw [targetBound, ← masked_mult]
      simp only [live_iff]
      split_ifs with h
      · rw [reserve_double hx h]
      · rfl
    rw [h₂]
  · rw [ite_eq_left (he.mpr (not_lt.mp hx)), ite_eq_right hx, eval_const, Rat.cast_zero]

theorem direct_deficit {B m : ℕ} (hm : m ∈ scales B) :
    maskedWeight capPrimes8 B m - capDirectPrice capPrimes8 capVal8 B 3 m ≤
    maskedWeight capPrimes8 B m - gross B m +
      (maskedWeight capPrimes8 B m - (Nat.totient m:ℝ)/B) := by
  have hp : 0 < m := lt_of_lt_of_le (by decide) (mem_Icc.mp (mem_filter.mp hm).1).1
  have hP : ∀ p ∈ capPrimes8, p.Prime := by decide
  have hY : (outsideMask capPrimes8 m:ℝ) ≤ 1 := by
    exact_mod_cast (outsideMask_unit hP hp).2
  have hYv : (outsideMask capPrimes8 m:ℝ) * maskedWeight capPrimes8 B m =
      (Nat.totient m:ℝ)/B := by
    rw [maskedWeight, ← mul_div_assoc]
    exact congrArg (fun z : ℝ => z / B) (by exact_mod_cast outsideMask_mul hP hp)
  have hv : 0 ≤ maskedWeight capPrimes8 B m := by
    have hf : (0:ℝ) < maskFactor capPrimes8 m := by
      exact_mod_cast maskFactor_pos (P:=capPrimes8) (by decide) m
    unfold maskedWeight
    positivity
  have hg : gross B m ≤ maskedWeight capPrimes8 B m := by
    rw [gross, directPrice]
    split
    · exact (min_le_left ..).trans (min_le_left ..)
    · exact hv
  have he : capDirectPrice capPrimes8 capVal8 B 3 m =
      (outsideMask capPrimes8 m:ℝ) * gross B m := by
    simp only [capDirectPrice, gross, top_eq, scales, Nat.cast_ofNat]
  rw [he, ← hYv]
  linarith only [mul_nonneg (sub_nonneg.mpr hY) (sub_nonneg.mpr hg)]

end OddZetaCount.Round50.Direct
