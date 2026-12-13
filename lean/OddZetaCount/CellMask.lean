import OddZetaCount.GreedyCells
import OddZetaCount.GreedyFold
import OddZetaCount.PriceChild

/-!
# Types and boundaries for the finite greedy cells

At level two the type determines both the full eight-prime mask and the
extra divisibility test by four. The positive short-range identity only
needs checking on selected scales above B/6.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace OddZetaCount.PriceCubic.Cells

open Finset Round50 AffineTree Direct Layers RankAllocation

lemma mask_eq_pattern {z : PriceType 2} {m : ℕ} (h : Matches z m) :
    mask z = pattern m := by
  have h2 : 0 < z.1.val ↔ 2 ∣ m := by
    have h' := exact_dvd_iff h.1 (show 1 ≤ 2 by decide)
    rw [pow_one] at h'
    rw [h']
    omega
  have h3 : 0 < z.2.1.val ↔ 3 ∣ m := by
    have h' := exact_dvd_iff h.2.1 (show 1 ≤ 2 by decide)
    rw [pow_one] at h'
    rw [h']
    omega
  have hc : primes = ({2} ∪ {3} ∪ sixPrimes : Finset ℕ) := by decide
  rw [mask, pattern, hc, filter_union, filter_union, h.2.2]
  simp only [h2, h3, filter_singleton]

lemma four_iff {z : PriceType 2} {m : ℕ} (h : Matches z m) :
    2 ≤ z.1.val ↔ 4 ∣ m := by
  simpa only [show (2 : ℕ)^2 = 4 by decide] using
    (exact_dvd_iff h.1 (show 2 ≤ 2 by decide)).symm

lemma selected_of_endpoint {B m : ℕ} (hB : 0 < B) (hm : 2 ≤ m) (hmB : m ≤ B)
    (h : (m : ℝ) / B ≤ (endpoint (pattern m) : ℝ)) : m ∈ scales B := by
  have hbr : 0 < (B : ℝ) := by exact_mod_cast hB
  have hfr : 0 < (factor (pattern m) : ℝ) := by
    exact_mod_cast factor_pos (mem_powerset.mp (pattern_mem m)) primes_prime
  rw [endpoint, Rat.cast_min, Rat.cast_div, le_min_iff, div_le_div_iff₀ hbr hfr] at h
  have hh := h.2
  rw [factor_pattern] at hh
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hm,hmB⟩,by exact_mod_cast hh⟩

theorem modelsPrices_of_short
    (hshort : ∀ {B m : ℕ}, m ∈ scales B → B < 6*m → ∀ i : priceNodes,
      (shortTree (pattern m) (decide (4 ∣ m)) (threshold i.val)).eval ((m : ℝ) / B) =
        barePrice B i m) :
    ModelsPrices model := by
  filter_upwards [Filter.eventually_ge_atTop (6 : ℕ)] with B hB
  intro m hm z hz i
  have hb : 0 < B := by omega
  have hbr : 0 < (B : ℝ) := by exact_mod_cast hb
  have hx : (m : ℝ) / B ≤ ((1/6 : ℚ) : ℝ) ↔ 6*m ≤ B := by
    rw [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,
      div_le_div_iff₀ hbr (by norm_num : (0 : ℝ) < 6),one_mul,mul_comm]
    exact_mod_cast Iff.rfl
  have htest : decide (2 ≤ z.1.val) = decide (4 ∣ m) := by simp only [four_iff hz]
  rw [model, mask_eq_pattern hz, htest]
  by_cases hs : 6*m ≤ B
  · rw [shortTree, eval, ite_eq_left (hx.mpr hs), eval_const, Rat.cast_zero]
    split
    · rename_i hmem
      exact (barePrice_small i hmem hs).symm
    · rfl
  by_cases hmem : m ∈ scales B
  · rw [ite_eq_left hmem]
    exact hshort hmem (not_le.mp hs) i
  · have hh : ¬(m : ℝ) / B ≤ (endpoint (pattern m) : ℝ) :=
      fun h => hmem (selected_of_endpoint hb (by omega) (mem_Icc.mp hm).2 h)
    rw [shortTree, eval, ite_eq_right (hx.not.mpr hs), eval, ite_eq_right hh,
      eval_const, Rat.cast_zero, ite_eq_right hmem]

end OddZetaCount.PriceCubic.Cells
