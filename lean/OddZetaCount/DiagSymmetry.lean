import OddZetaCount.WindowScales
import OddZetaCount.ShiftedIntegral

/-!
# Symmetrization of the prescribed-pole diagonal
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
namespace OddZetaCount.FixedSpan
open Real Finset

theorem symmetric_triangle (g : ℕ → ℕ → ℝ) (hs : ∀ i j, g i j = g j i) (N : ℕ) :
    (∑ i ∈ range N, 2 * ∑ j ∈ range (i+1), g i j) =
      (∑ i ∈ range N, ∑ j ∈ range N, g i j) + ∑ i ∈ range N, g i i := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ
        (fun i => ∑ j ∈ range (N+1), g i j),
      Finset.sum_range_succ (fun i => g i i)]
    have he : (∑ i ∈ range N, ∑ j ∈ range (N+1), g i j) =
        (∑ i ∈ range N, ∑ j ∈ range N, g i j) + ∑ i ∈ range N, g N i := by
      rw [← sum_add_distrib]
      refine sum_congr rfl (fun i _ => ?_)
      rw [Finset.sum_range_succ, hs i N]
    rw [he, Finset.sum_range_succ (g N)]
    ring

theorem log_diag_eq (a : ℕ → ℝ) (p : ℕ)
    (ha : ∀ i < p, 0 < poleU (a i)) :
    (∑ i ∈ range p, log (chebDiag a i)) =
      (∑ i ∈ range p, ∑ j ∈ range p, log (poleU (a i) + poleU (a j))) +
        ∑ i ∈ range p, log (poleU (a i)) := by
  let g := fun i j => log (poleU (a i) + poleU (a j))
  have hs (i j) : g i j = g j i := by unfold g; rw [add_comm]
  have he (i : ℕ) (hi : i ∈ range p) : log (chebDiag a i) =
      (2 * ∑ j ∈ range (i+1), g i j) - log 2 := by
    have hp (j : ℕ) (hj : j ∈ range (i+1)) : 0 < (poleU (a i) + poleU (a j))^2 := by
      have h1 := ha i (mem_range.mp hi)
      have h2 := ha j ((Nat.le_of_lt_succ (mem_range.mp hj)).trans_lt (mem_range.mp hi))
      positivity
    rw [chebDiag, log_div (prod_pos hp).ne' (by norm_num), log_prod (fun j h => (hp j h).ne')]
    simp only [log_pow, Nat.cast_ofNat, g, mul_sum]
  rw [sum_congr rfl he, sum_sub_distrib, symmetric_triangle g hs]
  have hx : (∑ i ∈ range p, g i i) =
      (∑ i ∈ range p, log (poleU (a i))) + ∑ _ ∈ range p, log 2 := by
    rw [← sum_add_distrib]
    refine sum_congr rfl (fun i hi => ?_)
    rw [show g i i = log (poleU (a i)*2) by unfold g; rw [mul_two],
      log_mul (ha i (mem_range.mp hi)).ne' (by norm_num)]
  rw [hx, ← add_assoc, add_sub_cancel_right]

def coord (n : ℕ) (τ : ℝ) (j : ℕ) := (1/2 + ((j:ℝ)+1)/n)/(τ+1/2)

def shiftParam (τ r : ℝ) := 2 / (τ*(1-r))

lemma coord_band {n H : ℕ} (hn : 0 < n) {τ r : ℝ} (ht : 0 < τ)
    (hr : 0 ≤ r) (hr1 : r < 1) (hs : shiftParam τ r ≤ 1/2)
    (h : (H:ℝ)*(τ*n)⁻¹ = r) (j : ℕ) (hj : j < H) :
    0 ≤ coord n τ j ∧ coord n τ j ≤ (j:ℝ)*(τ*n)⁻¹+(1-r)*shiftParam τ r ∧
      coord n τ j ≤ (1+r)/2 := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hm : (0:ℝ) < n := by exact_mod_cast hn
  have hrd : 0 < 1-r := sub_pos.mpr hr1
  have hjr : (j:ℝ)*(τ*n)⁻¹ ≤ r :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj.le) (by positivity)).trans_eq h
  have he : (1-r)*shiftParam τ r = 2/τ := by
    unfold shiftParam
    field_simp
  have hu : coord n τ j ≤ (j:ℝ)*(τ*n)⁻¹+(1-r)*shiftParam τ r := by
    rw [he]
    unfold coord
    refine le_trans (div_le_div_of_nonneg_left (by positivity) ht
      (show τ ≤ τ+1/2 by linarith)) ?_
    field_simp
    <;> linarith only [hn']
  refine ⟨by unfold coord; positivity, hu, hu.trans ?_⟩
  linarith only [hjr, mul_le_mul_of_nonneg_left hs hrd.le]

lemma uniform_pole {r z : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) (hz : 0 ≤ z) (hu : z ≤ (1+r)/2) :
    0 < semicircleU ((1+r)/2) ∧ semicircleU ((1+r)/2) ≤ semicircleU z := by
  constructor
  · apply Real.sqrt_pos.mpr
    nlinarith [mul_pos (sub_pos.mpr hr1) (show 0 < 3+r by linarith)]
  · exact Real.sqrt_le_sqrt (sub_le_sub_left (pow_le_pow_left₀ hz hu 2) _)

end OddZetaCount.FixedSpan
