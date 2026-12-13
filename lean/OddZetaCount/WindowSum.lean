import OddZetaCount.DiagSymmetry
import OddZetaCount.ShiftGrid
import OddZetaCount.LogPrefix
import OddZetaCount.LogTelescope

/-!
# A finite estimate for the sum of all logarithmic row scales

The mesh is d = 1/(τn). Each of the H grid points occurs s times.
The error from a partially completed block and the diagonal of the
symmetric sum is included explicitly.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace OddZetaCount.FixedSpan
open Finset Real

def gridGain (r τ d : ℝ) :=
  shiftK r (shiftParam τ r) -
    (primitive (τ⁻¹ + 2*r + 2*d) - primitive (τ⁻¹ + 2*d)) / 2 +
    r * logPrimitive (τ⁻¹ + d)

def poleFloor (r : ℝ) := semicircleU ((1+r)/2)

lemma windowU (n s : ℕ) (τ : ℝ) (i : ℕ) :
    poleU (windowA n s τ i) = semicircleU (coord n τ (i/s)) := rfl

lemma grid_floor {n s H : ℕ} (hn : 0 < n) (hs : 0 < s) {τ r : ℝ}
    (ht : 0 < τ) (hr : 0 ≤ r) (hr1 : r < 1) (ht' : shiftParam τ r ≤ 1/2)
    (h : (H:ℝ)*(τ*n)⁻¹ = r) {i : ℕ} (hi : i < H*s) :
    0 < poleFloor r ∧ poleFloor r ≤ poleU (windowA n s τ i) := by
  have hz := coord_band hn ht hr hr1 ht' h (i/s) ((Nat.div_lt_iff_lt_mul hs).mpr hi)
  exact uniform_pole hr hr1 hz.1 hz.2.2

theorem diagonal_lower {n s H : ℕ} (hn : 0 < n) (hs : 0 < s) {τ r : ℝ}
    (ht : 0 < τ) (hr : 0 ≤ r) (hr1 : r < 1) (ht' : shiftParam τ r ≤ 1/2)
    (h : (H:ℝ)*(τ*n)⁻¹ = r) :
    (s:ℝ)^2 * shiftK r (shiftParam τ r) + ((τ*n)⁻¹)^2 * (H*s:ℝ) * log (poleFloor r) ≤
      ((τ*n)⁻¹)^2 * ∑ i ∈ range (H*s), log (chebDiag (windowA n s τ) i) := by
  let z := coord n τ
  let u := fun j => semicircleU (z j)
  let g := fun i j => log (u i + u j)
  let d := (τ*n)⁻¹
  have hd : 0 < d := by unfold d; positivity
  have hh : 0 < shiftParam τ r := by unfold shiftParam; exact div_pos (by norm_num) (mul_pos ht (sub_pos.mpr hr1))
  have hg : shiftK r (shiftParam τ r) ≤ d^2 * ∑ i ∈ range H, ∑ j ∈ range H, g i j := by
    refine log_grid_lower hd hr hr1 h hh.le (by linarith) z (fun j hj => ?_)
    have hs' := coord_band hn ht hr hr1 ht' h j hj
    exact ⟨hs'.1, hs'.2.1⟩
  have hsum : (∑ i ∈ range (H*s), ∑ j ∈ range (H*s),
      log (poleU (windowA n s τ i) + poleU (windowA n s τ j))) =
      (s:ℝ)^2 * ∑ i ∈ range H, ∑ j ∈ range H, g i j := by
    change (∑ i ∈ range (H*s), ∑ j ∈ range (H*s), g (i/s) (j/s)) = _
    simp_rw [sum_blocks hs (g _) H]
    rw [← mul_sum, sum_blocks hs (fun i => ∑ j ∈ range H, g i j) H, sq, mul_assoc]
  have hm : (H*s:ℝ) * log (poleFloor r) ≤
      ∑ i ∈ range (H*s), log (poleU (windowA n s τ i)) := by
    rw [show (H*s:ℝ) * log (poleFloor r) =
      ∑ _ ∈ range (H*s), log (poleFloor r) by rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_mul]]
    refine sum_le_sum (fun i hi => ?_)
    have hf := grid_floor hn hs ht hr hr1 ht' h (mem_range.mp hi)
    exact log_le_log hf.1 hf.2
  have hp (i : ℕ) (hi : i < H*s) : 0 < poleU (windowA n s τ i) := by
    have hf := grid_floor hn hs ht hr hr1 ht' h hi
    exact hf.1.trans_le hf.2
  rw [log_diag_eq _ _ hp, hsum]
  unfold d at hg hd
  linarith only [mul_le_mul_of_nonneg_left hg (sq_nonneg (s:ℝ)),
    mul_le_mul_of_nonneg_left hm (sq_nonneg (τ*n)⁻¹)]

theorem prefix_upper {n s H : ℕ} (hn : 0 < n) (hs : 0 < s) {τ C r : ℝ}
    (ht : 1 ≤ τ) (hc : 0 < C) (h : (H:ℝ)*(τ*n)⁻¹ = r) :
    let d := (τ*n)⁻¹
    d^2 * (∑ i ∈ range (H*s), log (windowD n s τ C i)) ≤
      d^2 * (H*s:ℝ) * (log C + 2*(s:ℝ)*log τ) +
      (s:ℝ)^2 * ((primitive (τ⁻¹ + 2*r + 2*d) - primitive (τ⁻¹ + 2*d))/2 -
        r*logPrimitive (τ⁻¹ + d)) := by
  intro d
  let f := fun j : ℕ =>
    ∑ k ∈ range (2*(j+1)), log (τ⁻¹ + (k+1:ℝ)*d)
  have ht0 := lt_of_lt_of_le zero_lt_one ht
  have h1 : (∑ i ∈ range (H*s), log (windowD n s τ C i)) ≤
      ∑ i ∈ range (H*s), (log C + 2*(s:ℝ)*log τ + (s:ℝ)*f (i/s)) :=
    sum_le_sum (fun i _ => windowD_log hn hs ht hc i)
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, Nat.cast_mul, ← mul_sum, sum_blocks hs f] at h1
  have hd : 0 < d := by unfold d; positivity
  have h2 := diagonal_log_sum (inv_pos.mpr ht0) hd H
  have hx : τ⁻¹ + (2*H+2:ℝ)*d = τ⁻¹ + 2*r+2*d := by
    change (H:ℝ)*d = r at h
    rw [← h]
    ring
  rw [hx, show 2*d*H = 2*r by rw [← h]; unfold d; ring] at h2
  unfold f at h1
  linarith only [mul_le_mul_of_nonneg_left h1 (sq_nonneg d),
    mul_le_mul_of_nonneg_left h2 (sq_nonneg (s:ℝ))]

theorem window_sum {n s H : ℕ} (hn : 0 < n) (hs : 0 < s) {τ C r : ℝ}
    (ht : 1 ≤ τ) (hc : 0 < C) (hr : 0 ≤ r) (hr1 : r < 1)
    (ht' : shiftParam τ r ≤ 1/2) (h : (H:ℝ)*(τ*n)⁻¹ = r) :
    let d := (τ*n)⁻¹
    d^2 * (∑ i ∈ range (H*s), (log (windowD n s τ C i) - log (chebDiag (windowA n s τ) i))) ≤
      d^2 * (H*s:ℝ) * (log C + 2*(s:ℝ)*log τ - log (poleFloor r)) -
      (s:ℝ)^2 * gridGain r τ d := by
  intro d
  rw [sum_sub_distrib, gridGain]
  have h1 := prefix_upper hn hs ht hc h
  have h2 := diagonal_lower hn hs (zero_lt_one.trans_le ht) hr hr1 ht' h
  dsimp only at h1
  unfold d
  linarith only [h1,h2]

end OddZetaCount.FixedSpan
