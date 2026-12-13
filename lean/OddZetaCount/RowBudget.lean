import OddZetaCount.LimitGain

/-!
# From the logarithmic row sum to a normalized exponent

All quantities are finite here. The common denominator is (s n τ)^2.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
namespace OddZetaCount.FixedSpan
open Real Finset

def rowTotal (n s H : ℕ) (τ C R : ℝ) : ℝ :=
  ∑ i : Fin (H*s), (log 2 + (log R + log (windowD n s τ C i) -
    log (chebDiag (windowA n s τ) i)))

theorem row_budget {n s H : ℕ} (hn : 0 < n) (hs : 0 < s) {τ C R r ε : ℝ}
    (ht : 1 ≤ τ) (hc : 0 < C) (hr : 0 ≤ r) (hr1 : r < 1)
    (ht' : shiftParam τ r ≤ 1/2) (h : (H:ℝ)*(τ*n)⁻¹ = r)
    (hsize : log 2 + log R + log C + 2*(s:ℝ)*log τ - log (poleFloor r) ≤ 5*n*s)
    (hg : gridGain r τ 0 - ε ≤ gridGain r τ (τ*n)⁻¹) :
    rowTotal n s H τ C R ≤ ((s:ℝ)*n*τ)^2 * (ε - (gridGain r τ 0 - 5/τ)) := by
  let d := (τ*n)⁻¹
  have ht0 := zero_lt_one.trans_le ht
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hd : 0 < d := by unfold d; positivity
  let f := fun i => log (windowD n s τ C i) - log (chebDiag (windowA n s τ) i)
  have he : rowTotal n s H τ C R = (H*s:ℝ)*(log 2 + log R) + ∑ i ∈ range (H*s), f i := by
    unfold rowTotal
    rw [← Finset.sum_range (fun i => log 2 + (log R + log (windowD n s τ C i) -
      log (chebDiag (windowA n s τ) i)))]
    simp only [f, sum_add_distrib, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul,
      Nat.cast_mul]
    ring
  have hw := window_sum hn hs ht hc hr hr1 ht' h
  change d^2 * (∑ i ∈ range (H*s), f i) ≤ d^2 * (H*s:ℝ) *
    (log C + 2*(s:ℝ)*log τ - log (poleFloor r)) - (s:ℝ)^2 * gridGain r τ d at hw
  have hh : (H:ℝ) ≤ τ*n := by
    have := h.trans_lt hr1
    rw [← div_eq_mul_inv, div_lt_one (by positivity : 0 < τ*n)] at this
    exact this.le
  have hx : d^2 * ((H:ℝ)*s) * (5*n*s) ≤ (s:ℝ)^2 * (5/τ) := by
    calc
      _ ≤ d^2 * (τ*n*s) * (5*n*s) := by gcongr
      _ = _ := by unfold d; field_simp
  have hy : d^2 * ((s:ℝ)*n*τ)^2 = (s:ℝ)^2 := by unfold d; field_simp
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hd)
  rw [he, ← mul_assoc (d^2) (((s:ℝ)*n*τ)^2), hy]
  change gridGain r τ 0 - ε ≤ gridGain r τ d at hg
  linarith only [hw, hx, mul_le_mul_of_nonneg_left hsize
    (show 0 ≤ d^2 * ((H:ℝ)*s) by positivity), mul_le_mul_of_nonneg_left hg (sq_nonneg (s:ℝ))]

end OddZetaCount.FixedSpan
