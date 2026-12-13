import OddZetaCount.NineGate
import OddZetaCount.GreedyLeaves

/-!
# The price at three halves of a selected even index

For n = 3m/2 only 2n and 3n can constrain the initial threshold.
The row 2n leaves its positive spare amount. If n is even and 3n
is selected, the index 3n/2 has already taken the spare amount of
that row. Otherwise the constraint from 3n cannot reduce the price.
-/

noncomputable section
set_option autoImplicit false
namespace OddZetaCount.PriceCubic

open Finset RankAllocation Round50

private lemma spare (v L : ℝ) : v - min v L = max (v - L) 0 := by
  rcases le_total v L with h | h
  · rw [min_eq_left h, sub_self, max_eq_right (sub_nonpos.mpr h)]
  · rw [min_eq_right h, max_eq_left (sub_nonneg.mpr h)]

private theorem barePrice_middle {B n : ℕ} (i : priceNodes) (hn : n ∈ scales B)
    (hb : B < 4*n) (hdiv : 3 ∣ n) (hd : 2*n ∈ scales B) :
    barePrice B i n = if 2 ∣ n ∧ 3*n ∈ scales B then 0
      else max (maskedWeight capPrimes8 B (2*n) - nodePrice capVal8 i) 0 := by
  have hn2 := (mem_Icc.mp (mem_filter.mp hn).1).1
  have h5 : 5*n ∉ scales B := by
    intro h
    have := (mem_Icc.mp (mem_filter.mp h).1).2
    omega
  have hbound := double_spare_bounds i hd
  have hL := hbound.trans (min_le_right _ _)
  rw [barePrice_recurrence i hn (by omega), ite_eq_left hd, ite_eq_right h5,
    barePrice_terminal i hd (by omega), spare]
  by_cases ht : 3*n ∈ scales B
  · rw [ite_eq_left ht, barePrice_terminal i ht (by omega)]
    by_cases he : 2 ∣ n
    · have hmul : 2*(3*n/2) = 3*n := by omega
      have hmem : 3*n/2 ∈ scales B :=
        capScales_divisor_closed (P := capPrimes8) (by decide) ht
          (show 3*n/2 ∣ 3*n from ⟨2, by omega⟩) (by omega)
      have hdouble := barePrice_double i hmem (by omega) (by rw [hmul]; exact ht)
      rw [hmul] at hdouble
      have hz (v L : ℝ) : v - (min v L + max (v - L) 0) = 0 := by
        linarith [spare v L]
      have h0 := (le_max_right _ 0).trans hbound
      rw [ite_eq_left he, hdouble, hz, ite_eq_left (And.intro he ht),
        min_eq_left (h0.trans (min_le_right _ _)), min_eq_right (le_max_right _ _),
        min_eq_right h0]
    · have hmono : max (maskedWeight capPrimes8 B (2*n) - nodePrice capVal8 i) 0 ≤
          max (maskedWeight capPrimes8 B (3*n) - nodePrice capVal8 i) 0 := by
        exact max_le_max (sub_le_sub (masked_weight_two_le_three B hdiv) le_rfl) le_rfl
      rw [ite_eq_right he, add_zero, spare, ite_eq_right (show ¬(2 ∣ n ∧ 3*n ∈ scales B)
        from fun h => he h.1), min_eq_left (le_min hmono hL), min_eq_right hbound]
  · rw [ite_eq_right ht, ite_eq_right (show ¬(2 ∣ n ∧ 3*n ∈ scales B) from fun h => ht h.2),
      min_self, min_eq_left hL, min_eq_right hbound]

theorem barePrice_three_half {B m : ℕ} (i : priceNodes) (hm : m ∈ scales B)
    (hb : B < 6*m) (he : 2 ∣ m) (h3 : 3*m ∈ scales B) :
    barePrice B i (3*m/2) = if 4 ∣ m ∧ 9*m/2 ∈ scales B then 0
      else max (maskedWeight capPrimes8 B (3*m) - nodePrice capVal8 i) 0 := by
  have hm2 := (mem_Icc.mp (mem_filter.mp hm).1).1
  have hmem : 3*m/2 ∈ scales B :=
    capScales_divisor_closed (P := capPrimes8) (by decide) h3
      (show 3*m/2 ∣ 3*m from ⟨2, by omega⟩) (by omega)
  have hmul : 2*(3*m/2) = 3*m := by omega
  have hdiv : 3 ∣ 3*m/2 := by omega
  have h2 : 2 ∣ 3*m/2 ↔ 4 ∣ m := by omega
  rw [barePrice_middle i hmem (by omega) hdiv (by rw [hmul]; exact h3), hmul]
  simp only [h2, show 3*(3*m/2) = 9*m/2 by omega]

end OddZetaCount.PriceCubic
