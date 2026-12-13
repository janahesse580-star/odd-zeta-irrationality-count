import OddZetaCount.DirectGates

/-!
# The gate at 9m/2

If 4 divides m, then 3m and 9m/2 have exactly the same prime divisors.
Thus the additional gate uses only the factor already computed at 3m.
-/

noncomputable section
set_option autoImplicit false
namespace OddZetaCount.PriceCubic

open Finset RankAllocation Round50

private lemma mask_nine {m : ℕ} (h4 : 4 ∣ m) :
    maskFactor capPrimes8 (9*m/2) = maskFactor capPrimes8 (3*m) := by
  obtain ⟨n, rfl⟩ := h4
  have he : capPrimes8.toFinset.filter (fun p => p ∣ 9*(4*n)/2) =
      capPrimes8.toFinset.filter (fun p => p ∣ 3*(4*n)) := by
    ext p
    rw [mem_filter, mem_filter]
    refine and_congr_right (fun hp => ?_)
    have htable : ∀ q ∈ capPrimes8, Nat.Prime q ∧ (q ∣ 18 ↔ q ∣ 12) := by decide
    obtain ⟨hpr, hdiv⟩ := htable p (List.mem_toFinset.mp hp)
    rw [show 9*(4*n)/2 = 18*n by omega, show 3*(4*n) = 12*n by omega,
      hpr.dvd_mul, hpr.dvd_mul, hdiv]
  rw [maskFactor, maskFactor, he]

theorem nine_gate {B m : ℕ} (hB : 0 < B) (hm : m ∈ scales B) (h4 : 4 ∣ m) :
    9*m/2 ∈ scales B ↔ (m : ℝ) / B ≤ min (2/9)
      ((capVal8 : ℝ) / ((3/2 : ℝ) * (Direct.mult (Layers.pattern m) 3 : ℝ))) := by
  have hm2 : 2 ≤ m := (mem_Icc.mp (mem_filter.mp hm).1).1
  have hb : (0 : ℝ) < B := by exact_mod_cast hB
  have hf : (0 : ℝ) < (maskFactor capPrimes8 (3*m) : ℝ) := by
    exact_mod_cast maskFactor_pos (P := capPrimes8) (by decide) (3*m)
  have hmult : (Direct.mult (Layers.pattern m) 3 : ℝ) =
      3 * (maskFactor capPrimes8 (3*m) : ℝ) := by
    rw [Direct.mult_pattern]
    push_cast
    rfl
  have hs : ((9*m/2 : ℕ) : ℝ) * 2 = 9 * (m : ℝ) := by
    exact_mod_cast (show 9*m/2 * 2 = 9*m by omega)
  have hcap : (9*m/2 : ℕ) ∈ scales B ↔
      9*m/2 ≤ B ∧ ((9*m/2 : ℕ) : ℝ) * (maskFactor capPrimes8 (3*m) : ℝ) ≤
        (capVal8 : ℝ) * B := by
    have hpos : 2 ≤ 9*m/2 := by omega
    simp only [scales, capScales, mem_filter, mem_Icc, hpos, true_and, mask_nine h4]
    apply and_congr_right'
    constructor <;> intro h <;> exact_mod_cast h
  rw [hcap, hmult, le_min_iff, div_le_div_iff₀ hb (by norm_num),
    div_le_div_iff₀ hb (by positivity)]
  have htop : 9*m/2 ≤ B ↔ (m : ℝ) * 9 ≤ 2 * B := by
    exact_mod_cast (show 9*m/2 ≤ B ↔ m*9 ≤ 2*B by omega)
  rw [htop]
  apply and_congr_right'
  rw [show ((9*m/2 : ℕ) : ℝ) = 9 * (m : ℝ) / 2 by linarith]
  constructor <;> intro h <;> linarith

/-- A multiple of 3 keeps its mask factor when multiplied by 3.
Multiplication by 2 can only decrease that factor. -/
lemma masked_weight_two_le_three {m : ℕ} (B : ℕ) (h3 : 3 ∣ m) :
    maskedWeight capPrimes8 B (2*m) ≤ maskedWeight capPrimes8 B (3*m) := by
  have hf : maskFactor capPrimes8 (2*m) ≤ maskFactor capPrimes8 (3*m) := by
    rw [maskFactor, maskFactor, prod_filter, prod_filter]
    refine prod_le_prod₀ (fun p hp => ?_) (fun p hp => ?_)
    · split
      · have hall : ∀ p ∈ capPrimes8, 2 ≤ p := by decide
        have hp2 : (2 : ℚ) ≤ p := by exact_mod_cast hall p (List.mem_toFinset.mp hp)
        exact sub_nonneg.mpr ((div_le_one (by linarith)).mpr (by linarith))
      · exact zero_le_one
    · by_cases h : p ∣ 3*m
      · have hall : ∀ p ∈ capPrimes8, Nat.Prime p := by decide
        have hd := ((hall p (List.mem_toFinset.mp hp)).dvd_mul.mp h).elim (fun e => e.trans h3) id
        rw [ite_eq_left h, ite_eq_left (dvd_mul_of_dvd_right hd 2)]
      · rw [ite_eq_right h]
        split
        · exact sub_le_self _ (by positivity)
        · exact le_rfl
  unfold maskedWeight
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg B)
  have h0 : 0 ≤ (maskFactor capPrimes8 (2*m) : ℝ) := by
    exact_mod_cast (maskFactor_pos (P := capPrimes8) (by decide) (2*m)).le
  exact mul_le_mul (by exact_mod_cast (show 2*m ≤ 3*m by omega))
    (by exact_mod_cast hf) h0 (by positivity)

end OddZetaCount.PriceCubic
