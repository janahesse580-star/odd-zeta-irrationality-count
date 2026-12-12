import OddZetaCount.ClosedIntegral

/-!
# The shifted quarter-circle integral near zero

For x in [0,r] and |t| ≤ 1/2, the shifted coordinate x + (1-x)t
stays in [-1/2,(1+r)/2], a compact subinterval of (-1,1).
Clipping outside this interval gives a globally continuous extension
of the integrand without changing the integral near zero.
-/

noncomputable section
set_option autoImplicit false

namespace OddZetaCount.FixedSpan

open Filter MeasureTheory
open scoped Topology

/-- The two-variable logarithmic term after the affine displacement by t. -/
def shiftK (r t : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..r, ∫ y in (0 : ℝ)..r,
    Real.log (semicircleU (x + (1 - x) * t) + semicircleU (y + (1 - y) * t))

@[simp] lemma shiftK_zero (r : ℝ) : shiftK r 0 = fixedSpanK r := by
  simp [shiftK, fixedSpanK]

/-- The shifted integral tends to the original fixed-span term from both sides. -/
theorem shiftK_tendsto (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) :
    Tendsto (shiftK r) (𝓝 0) (𝓝 (fixedSpanK r)) := by
  let clip (z : ℝ) := max (-1 / 2 : ℝ) (min ((1 + r) / 2) z)
  let U := semicircleU ∘ clip
  have hU : Continuous U := continuous_semicircleU.comp (by unfold clip; fun_prop)
  have hpos (z : ℝ) : 0 < U z := by
    have hlo : (-1 / 2 : ℝ) ≤ clip z := le_max_left _ _
    have hhi : clip z ≤ (1 + r) / 2 := max_le (by linarith) (min_le_left _ _)
    change 0 < Real.sqrt (1 - clip z ^ 2)
    apply Real.sqrt_pos.mpr
    nlinarith [mul_pos (show 0 < 1 - clip z by linarith) (show 0 < 1 + clip z by linarith)]
  have heq (t : ℝ) (ht : t ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2)) (x : ℝ)
      (hx : x ∈ Set.uIcc (0 : ℝ) r) :
      U (x + (1 - x) * t) = semicircleU (x + (1 - x) * t) := by
    rw [Set.uIcc_of_le hr0.le] at hx
    have hx1 : 0 ≤ 1 - x := by linarith [hx.2]
    have hlo : -1 / 2 ≤ x + (1 - x) * t := by
      linarith [hx.1, mul_le_mul_of_nonneg_left ht.1.le hx1]
    have hhi : x + (1 - x) * t ≤ (1 + r) / 2 := by
      linarith [hx.2, mul_le_mul_of_nonneg_left ht.2.le hx1]
    simp only [U, Function.comp_apply, clip, min_eq_right hhi, max_eq_right hlo]
  let F (p : ℝ × ℝ) (y : ℝ) := Real.log
    (U (p.2 + (1 - p.2) * p.1) + U (y + (1 - y) * p.1))
  have hF : Continuous F.uncurry := by
    unfold Function.uncurry F
    exact ((hU.comp (by fun_prop)).add (hU.comp (by fun_prop))).log
      (fun _ => (add_pos (hpos _) (hpos _)).ne')
  let inner (t x : ℝ) := ∫ y in (0 : ℝ)..r, F (t, x) y
  have hinner : Continuous inner.uncurry :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := volume) (f := F) hF 0 r
  let J (t : ℝ) := ∫ x in (0 : ℝ)..r, inner t x
  have hJ : Continuous J :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := volume) (f := inner) hinner 0 r
  have hnear : J =ᶠ[𝓝 0] shiftK r := by
    filter_upwards [Ioo_mem_nhds (show (-1 / 2 : ℝ) < 0 by norm_num)
      (show (0 : ℝ) < 1 / 2 by norm_num)] with t ht
    apply intervalIntegral.integral_congr
    intro x hx
    apply intervalIntegral.integral_congr
    intro y hy
    simp only [F, heq t ht x hx, heq t ht y hy]
  have hlim : Tendsto J (𝓝 0) (𝓝 (J 0)) := hJ.continuousAt
  rw [hnear.eq_of_nhds, shiftK_zero] at hlim
  exact hlim.congr' hnear

end OddZetaCount.FixedSpan
