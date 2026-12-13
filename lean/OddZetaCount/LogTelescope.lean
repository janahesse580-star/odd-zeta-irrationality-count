import OddZetaCount.WindowLimit

/-!
# An upper sum for the logarithms of the two prefix diagonals

The first primitive has an increasing derivative. The second primitive
bounds midpoint sums of the first primitive. Both comparisons telescope,
so the estimate is finite and does not need a uniform Stirling expansion.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace OddZetaCount.FixedSpan
open Real Finset Set

def logPrimitive (x : ℝ) := x * log x - x

lemma log_tangent {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    logPrimitive x + (y-x)*log x ≤ logPrimitive y := by
  have h := Real.log_le_sub_one_of_pos (div_pos hx hy)
  rw [Real.log_div hx.ne' hy.ne'] at h
  have hh := mul_le_mul_of_nonneg_right h hy.le
  rw [sub_mul, sub_mul, div_mul_cancel₀ _ hy.ne'] at hh
  unfold logPrimitive
  linarith only [hh]

lemma deriv_primitive {x : ℝ} (hx : 0 < x) :
    HasDerivAt primitive (logPrimitive x) x := by
  have h := ((hasDerivAt_id' x).pow 2).mul
    (((Real.hasDerivAt_log hx.ne').div_const 2).sub_const (3/4))
  unfold primitive logPrimitive
  simp only [Pi.pow_apply] at h
  convert h using 1 <;> first | rfl | (field_simp; ring)

lemma primitive_midpoint {x d : ℝ} (hd : 0 < d) (hx : d < x) :
    2*d*logPrimitive x ≤ primitive (x+d) - primitive (x-d) := by
  let F := fun t => primitive t - (t-x)*logPrimitive x - (t-x)^2/2 * log x
  have pos : 0 < x := hd.trans hx
  have derivF : ∀ t ∈ Ioi (0:ℝ),
      HasDerivAt F (logPrimitive t - logPrimitive x - (t-x)*log x) t := by
    intro t ht
    have h1 := (hasDerivAt_id' t).sub_const x
    have h := ((deriv_primitive ht).sub (h1.mul_const (logPrimitive x))).sub
      (((h1.pow 2).div_const 2).mul_const (log x))
    convert h using 1 <;> first | rfl | ring
  have hmono : MonotoneOn F (Ioi 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioi 0)
    · exact fun x hx => (derivF x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (derivF x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' := interior_subset ht
      rw [(derivF t ht').deriv]
      linarith only [log_tangent pos (show 0 < t from ht')]
  have he := hmono (show x-d ∈ Ioi (0:ℝ) from sub_pos.mpr hx)
      (show x+d ∈ Ioi (0:ℝ) from add_pos pos hd) (by linarith)
  dsimp only [F] at he
  linarith only [he]

lemma upper_first {a d : ℝ} (ha : 0 < a) (hd : 0 < d) (N : ℕ) :
    d * (∑ k ∈ Finset.range N, log (a + (k+1:ℝ)*d)) ≤
      logPrimitive (a + (N+1:ℝ)*d) - logPrimitive (a+d) := by
  let w := fun k : ℕ => (a + (k+1:ℝ)*d)
  let g := fun k => logPrimitive (w k)
  rw [mul_sum]
  calc
    _ ≤ ∑ k ∈ Finset.range N, (g (k+1) - g k) := by
      refine sum_le_sum (fun k _ => ?_)
      have hw (k : ℕ) : 0 < w k := by unfold w; positivity
      have h := log_tangent (hw k) (hw (k+1))
      rw [show w (k+1) - w k = d by unfold w; push_cast; ring] at h
      exact le_sub_iff_add_le'.mpr h
    _ = _ := by rw [sum_range_sub]; simp [g, w]

theorem diagonal_log_sum {a d : ℝ} (ha : 0 < a) (hd : 0 < d) (H : ℕ) :
    2*d^2 * (∑ j ∈ Finset.range H, ∑ k ∈ Finset.range (2*(j+1)),
        log (a + (k+1:ℝ)*d)) ≤
      primitive (a+(2*H+2:ℝ)*d) - primitive (a+2*d)
        - 2*d*H*logPrimitive (a+d) := by
  let g := fun j : ℕ => primitive (a + (2*j+2:ℝ)*d)
  have hg (j : ℕ) : 2*d^2 * (∑ k ∈ Finset.range (2*(j+1)), log (a + (k+1:ℝ)*d)) ≤
      g (j+1) - g j - 2*d*logPrimitive (a+d) := by
    let x := a+((↑(2*(j+1):ℕ):ℝ)+1)*d
    have hx : d < x := by
      unfold x
      linarith only [ha, mul_nonneg (Nat.cast_nonneg (2*(j+1)) (α:=ℝ)) hd.le]
    have h₁ := primitive_midpoint hd hx
    have h₂ := mul_le_mul_of_nonneg_left (upper_first ha hd (2*(j+1))) (show 0 ≤ 2*d by positivity)
    rw [show g (j+1) = primitive (x+d) by unfold g x; push_cast; ring_nf,
        show g j = primitive (x-d) by unfold g x; push_cast; ring_nf]
    unfold x at *
    linarith only [h₁, h₂]
  rw [mul_sum]
  refine (sum_le_sum (s:=Finset.range H) (fun j _ => hg j)).trans_eq ?_
  rw [sum_sub_distrib, sum_range_sub, sum_const, card_range, nsmul_eq_mul]
  simp only [g, Nat.cast_zero, mul_zero, zero_add]
  ring

end OddZetaCount.FixedSpan
