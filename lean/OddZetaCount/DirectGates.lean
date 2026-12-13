import OddZetaCount.DirectCost
import OddZetaCount.ShortMultiples

/-!
# Identification of the four gates with actual selected multiples
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace OddZetaCount.Round50.Direct
open AffineTree Finset RankAllocation Layers

lemma mult_pattern (m j : ℕ) :
    mult (pattern m) j = (j:ℚ) * maskFactor capPrimes8 (j*m) := by
  have he : pattern m ∪ pattern j = pattern (j*m) := by
    ext p
    simp only [pattern, mem_union, mem_filter]
    by_cases hp : p ∈ primes
    · simp [hp, (primes_prime p hp).dvd_mul, or_comm]
    · simp [hp]
  rw [mult, he, factor_pattern]

theorem masked_mult (B m j : ℕ) :
    maskedWeight capPrimes8 B (j*m) =
      (mult (pattern m) j:ℝ) * ((m:ℝ) / B) := by
  rw [mult_pattern, maskedWeight]
  push_cast
  ring

lemma mult_gate {B m j : ℕ} (hb : 0 < B) (hm : 2 ≤ m) (hj : 0 < j) :
    (m:ℝ) / B ≤ (gate j (mult (pattern m) j):ℝ) ↔ live B m j = true := by
  have hb' : (0:ℝ) < B := by exact_mod_cast hb
  have hj' : (0:ℝ) < j := by exact_mod_cast hj
  have hp : 0 < mult (pattern m) j := by
    rw [mult_pattern]
    exact mul_pos (by positivity) (maskFactor_pos (by decide) _)
  have hp' : (0:ℝ) < mult (pattern m) j := by exact_mod_cast hp
  have h2 : 2 ≤ j*m := hm.trans (Nat.le_mul_of_pos_left _ hj)
  rw [live_iff, gate, Rat.cast_min, Rat.cast_div, Rat.cast_one, Rat.cast_natCast,
      Rat.cast_div, le_min_iff, div_le_div_iff₀ hb' hj', div_le_div_iff₀ hb' hp', one_mul]
  simp only [scales, capScales, mem_filter, mem_Icc, h2, true_and]
  constructor
  · rintro ⟨h₁,h₂⟩
    constructor
    · rw [mul_comm] at h₁
      exact_mod_cast h₁
    · rw [mult_pattern, Rat.cast_mul, Rat.cast_natCast, ← mul_assoc, mul_comm (m:ℝ)] at h₂
      exact_mod_cast h₂
  · rintro ⟨h₁,h₂⟩
    constructor
    · rw [mul_comm]
      exact_mod_cast h₁
    · rw [mult_pattern, Rat.cast_mul, Rat.cast_natCast, ← mul_assoc, mul_comm (m:ℝ)]
      exact_mod_cast h₂

lemma stop_eq (B m : ℕ) :
    stop (decide (2 ∈ pattern m)) (decide (3 ∈ pattern m)) (live B m 3) (live B m 5) = true ↔
      stopShort (scales B) m := by
  have h2 : 2 ∈ primes := by decide
  have h3 : 3 ∈ primes := by decide
  simp [stop, stopShort, pattern, h2, h3]

lemma top_eq : (ceiling:ℝ) = (capVal8:ℝ) * (1 - 1 / (3:ℝ)) := by
  unfold ceiling
  norm_num

lemma reserve_double {B m : ℕ} (hx : B < 6*m) (h2 : 2*m ∈ scales B) :
    reserve (scales B) (maskedWeight capPrimes8 B)
      (discount (scales B) capVal8 3) ceiling (2*m) =
    (memo (mult (pattern m) 2) (mult (pattern m) 4) (live B m 4)).eval ((m:ℝ)/B) := by
  rw [reserve, eval_memo, ← mul_assoc, show 2*2 = (4:ℕ) by decide, ← masked_mult, ← masked_mult]
  by_cases h : 4*m ∈ scales B
  · simp only [live_iff, h, ite_true, discount_double hx h2 h]
  · simp only [live_iff, h, ite_false]

lemma reserve_late {B m j : ℕ} (hx : B < 6*m) (hj : 3 ≤ j) :
    reserve (scales B) (maskedWeight capPrimes8 B)
      (discount (scales B) capVal8 3) ceiling (j*m) =
      min (maskedWeight capPrimes8 B (j*m)) ceiling := by
  have h : 2*(j*m) ∉ scales B := by
    intro hh
    have h₁ := (mem_Icc.mp (mem_filter.mp hh).1).2
    have h₂ := Nat.mul_le_mul_right m hj
    omega
  rw [reserve, ite_eq_right h]

lemma target_late {B m j : ℕ} (hx : B < 6*m) (hj : 3 ≤ j) :
    targetBound (scales B) (maskedWeight capPrimes8 B)
      (discount (scales B) capVal8 3) ceiling m j =
    if live B m j then discount (scales B) capVal8 3 m +
      max ((mult (pattern m) j:ℝ) * ((m:ℝ)/B) - ceiling) 0 else ceiling := by
  rw [targetBound, reserve_late hx hj, masked_mult]
  simp only [live_iff]
  split
  · congr 1
    rcases le_total ((mult (pattern m) j:ℝ) * ((m:ℝ)/B)) (ceiling:ℝ) with h | h
    · rw [min_eq_left h, sub_self, max_eq_right (sub_nonpos.mpr h)]
    · rw [min_eq_right h, max_eq_left (sub_nonneg.mpr h)]
  · rfl

end OddZetaCount.Round50.Direct
