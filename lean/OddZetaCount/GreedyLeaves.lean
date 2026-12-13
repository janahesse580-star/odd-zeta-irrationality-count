import OddZetaCount.GreedyRecurrence

/-!
# The terminal rows of the greedy traversal

Above B/3 only a double can constrain the price. When the double is
present it has no further target and leaves slack (v(2m)-L)₊. This
slack already meets the price and single-row bounds at m.
-/

noncomputable section
set_option autoImplicit false

namespace OddZetaCount.PriceCubic

open Finset RankAllocation Round50

lemma mask_mul_prime {p : ℕ} (hp : p.Prime) (hP : p ∈ capPrimes8) (m : ℕ) :
    maskFactor capPrimes8 (p*m) =
      if p ∣ m then maskFactor capPrimes8 m
      else (1 - 1 / (p : ℚ)) * maskFactor capPrimes8 m := by
  have hpr : ∀ q ∈ capPrimes8, Nat.Prime q := by decide
  have he : capPrimes8.toFinset.filter (fun q => q ∣ p*m) =
      insert p (capPrimes8.toFinset.filter (fun q => q ∣ m)) := by
    ext q
    rw [mem_filter,mem_insert,mem_filter,List.mem_toFinset]
    constructor
    · rintro ⟨h,hdiv⟩
      have hq := hpr _ h
      rcases hq.dvd_mul.mp hdiv with h|h'
      · exact .inl ((Nat.prime_dvd_prime_iff_eq hq hp).mp h)
      · exact .inr ⟨h,h'⟩
    · rintro (rfl|⟨h,hdiv⟩)
      · exact ⟨hP,dvd_mul_right _ _⟩
      · exact ⟨h,dvd_mul_of_dvd_right hdiv _⟩
  unfold maskFactor
  rw [he]
  split
  · rename_i hd
    rw [insert_eq_of_mem (mem_filter.mpr ⟨List.mem_toFinset.mpr hP,hd⟩)]
  · rename_i hd
    rw [prod_insert (by simp [hd])]

lemma masked_nonneg (B m : ℕ) : 0 ≤ maskedWeight capPrimes8 B m := by
  have hf : (0 : ℝ) < maskFactor capPrimes8 m := by
    exact_mod_cast maskFactor_pos (P := capPrimes8) (by decide) m
  unfold maskedWeight
  positivity

lemma masked_le_node_twice {B m : ℕ} (i : priceNodes) (hm : m ∈ scales B) :
    maskedWeight capPrimes8 B m ≤ 2 * nodePrice capVal8 i := by
  have hB : 0 < B := by
    have h := mem_Icc.mp (mem_filter.mp hm).1
    omega
  have hcap := (Rat.cast_le (K := ℝ)).mpr (mem_filter.mp hm).2
  push_cast at hcap
  have hh : maskedWeight capPrimes8 B m ≤ (capVal8 : ℝ) :=
    (div_le_iff₀ (by positivity : 0 < (B : ℝ))).mpr hcap
  have hi : 0 ≤ (i.val : ℝ) := by exact_mod_cast priceNodes_nonneg i
  have hc : 0 ≤ (capVal8 : ℝ) := by norm_num [capVal8]
  unfold nodePrice
  linarith only [hh,mul_nonneg hi hc]

lemma mask_double_le (B m : ℕ) :
    maskedWeight capPrimes8 B (2*m) ≤ 2 * maskedWeight capPrimes8 B m := by
  have hf : (0 : ℝ) < maskFactor capPrimes8 m := by
    exact_mod_cast maskFactor_pos (P := capPrimes8) (by decide) m
  unfold maskedWeight
  rw [mask_mul_prime Nat.prime_two (by decide), ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  split <;> push_cast <;> nlinarith [mul_nonneg (Nat.cast_nonneg m) hf.le]

lemma double_spare_bounds {B m : ℕ} (i : priceNodes) (hd : 2*m ∈ scales B) :
    max (maskedWeight capPrimes8 B (2*m) - nodePrice capVal8 i) 0 ≤
      min (maskedWeight capPrimes8 B m) (nodePrice capVal8 i) := by
  have hc := masked_le_node_twice i hd
  have hm := mask_double_le B m
  have hn := masked_nonneg B (2*m)
  exact max_le (le_min (by linarith) (by linarith))
    (le_min (masked_nonneg _ _) (by linarith))

lemma barePrice_late {B m : ℕ} (i : priceNodes) (hm : m ∈ scales B)
    (hx : B < 3*m) (hd : 2*m ∉ scales B) :
    barePrice B i m = min (maskedWeight capPrimes8 B m) (nodePrice capVal8 i) := by
  have hx' : ∀ d ∈ scales B, d ≤ B := fun _ h => (mem_Icc.mp (mem_filter.mp h).1).2
  have h3 : 3*m ∉ scales B := fun h => (not_le_of_gt hx) (hx' _ h)
  have h5 : 5*m ∉ scales B := by intro h; have := hx' _ h; omega
  rw [barePrice_recurrence i hm (by omega), ite_eq_right hd, ite_eq_right h3,
    ite_eq_right h5, min_self, min_self, min_eq_left (min_le_right _ _)]

lemma barePrice_terminal {B m : ℕ} (i : priceNodes) (hm : m ∈ scales B)
    (hx : B < 2*m) :
    barePrice B i m = min (maskedWeight capPrimes8 B m) (nodePrice capVal8 i) :=
  barePrice_late i hm (by omega)
    (fun hd => not_le_of_gt hx (mem_Icc.mp (mem_filter.mp hd).1).2)

theorem barePrice_double {B m : ℕ} (i : priceNodes) (hm : m ∈ scales B)
    (hx : B < 3*m) (hd : 2*m ∈ scales B) :
    barePrice B i m = max (maskedWeight capPrimes8 B (2*m) - nodePrice capVal8 i) 0 := by
  have hx' : ∀ d ∈ scales B, d ≤ B := fun _ h => (mem_Icc.mp (mem_filter.mp h).1).2
  have h3 : 3*m ∉ scales B := fun h => (not_le_of_gt hx) (hx' _ h)
  have h5 : 5*m ∉ scales B := by intro h; have := hx' _ h; omega
  have he (v L : ℝ) : v - min v L = max (v - L) 0 := by
    rcases le_total v L with h|h
    · rw [min_eq_left h, sub_self, max_eq_right (sub_nonpos.mpr h)]
    · rw [min_eq_right h, max_eq_left (sub_nonneg.mpr h)]
  have hb := double_spare_bounds i hd
  rw [barePrice_recurrence i hm (by omega), ite_eq_left hd, ite_eq_right h3,
    ite_eq_right h5, min_self, barePrice_terminal i hd (by omega), he,
    min_eq_left (hb.trans (min_le_right _ _)), min_eq_right hb]

end OddZetaCount.PriceCubic
