import OddZetaCount.GreedyLeaves

/-!
# Vanishing of the five-thirds predecessor

For an odd n with triple selected, v(n) ≤ v(3n)/2 ≤ L. Its double
has the same weight. Once 4n exceeds B the double spends all that
weight, so nothing is left at n.
-/

noncomputable section
set_option autoImplicit false

namespace OddZetaCount.PriceCubic

open Finset RankAllocation Round50

lemma mask_triple_ge (B m : ℕ) :
    2 * maskedWeight capPrimes8 B m ≤ maskedWeight capPrimes8 B (3*m) := by
  have hf : (0 : ℝ) < maskFactor capPrimes8 m := by
    exact_mod_cast maskFactor_pos (P := capPrimes8) (by decide) m
  unfold maskedWeight
  rw [mask_mul_prime Nat.prime_three (by decide), ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  split <;> push_cast <;> nlinarith [mul_nonneg (Nat.cast_nonneg m) hf.le]

lemma mask_double_odd {m : ℕ} (ho : ¬2 ∣ m) :
    ((2*m : ℕ) : ℚ) * maskFactor capPrimes8 (2*m) =
      m * maskFactor capPrimes8 m := by
  rw [mask_mul_prime Nat.prime_two (by decide), ite_eq_right ho]
  push_cast
  ring

lemma barePrice_nonneg {B m : ℕ} (i : priceNodes) (hm : m ∈ scales B) :
    0 ≤ barePrice B i m := by
  have hc : 0 ≤ (capVal8 : ℝ) := by norm_num [capVal8]
  exact ((greedy_feasible (scales B) B (nodePrice_nonneg hc i)
    (fun n _ => masked_nonneg B n)).bounds m hm).1

theorem barePrice_odd_triple {B n : ℕ} (i : priceNodes) (hn : n ∈ scales B)
    (hx : B < 4*n) (h3 : 3*n ∈ scales B) (ho : ¬2 ∣ n) :
    barePrice B i n = 0 := by
  have h2 : 2*n ∈ scales B := by
    obtain ⟨hI,hc⟩ := mem_filter.mp hn
    have hl := (mem_Icc.mp hI).1
    have hu := (mem_Icc.mp (mem_filter.mp h3).1).2
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,(mask_double_odd ho).trans_le hc⟩
  have hval : maskedWeight capPrimes8 B (2*n) = maskedWeight capPrimes8 B n := by
    have h := congrArg (fun x : ℚ => (x : ℝ)) (mask_double_odd ho)
    push_cast at h
    unfold maskedWeight
    push_cast
    rw [h]
  have hle : maskedWeight capPrimes8 B (2*n) ≤ nodePrice capVal8 i := by
    rw [hval]
    linarith only [mask_triple_ge B n, masked_le_node_twice i h3]
  have hterm := barePrice_terminal i h2 (by omega)
  rw [min_eq_left hle] at hterm
  refine le_antisymm ?_ (barePrice_nonneg i hn)
  rw [barePrice_recurrence i hn (by omega), ite_eq_left h2, hterm, sub_self]
  exact (min_le_right _ _).trans (min_le_left _ _)

theorem barePrice_five_thirds {B m : ℕ} (i : priceNodes) (hm : m ∈ scales B)
    (hx : B < 6*m) (h5 : 5*m ∈ scales B) (ho : ¬2 ∣ m) (h3 : 3 ∣ m) :
    barePrice B i (5*m/3) = 0 := by
  let n := 5*m/3
  have he : 3*n = 5*m := Nat.mul_div_cancel' (dvd_mul_of_dvd_right h3 _)
  have ht : 3*n ∈ scales B := he.symm ▸ h5
  have hm2 : 2 ≤ m := (mem_Icc.mp (mem_filter.mp hm).1).1
  have hn : n ∈ scales B :=
    capScales_divisor_closed (P := capPrimes8) (by decide) ht (dvd_mul_left _ _) (by omega)
  exact barePrice_odd_triple i hn (by omega) ht (by omega)

end OddZetaCount.PriceCubic
