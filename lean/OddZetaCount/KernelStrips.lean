import OddZetaCount.ClosedIntegral

/-!
# Extending the quarter-circle integral by two strips

The increment of the double integral is the sum over [0,r] × [r,t]
and [r,t] × [0,t]. On each rectangle dropping one of the two positive
summands inside the logarithm gives a one-variable lower bound.
-/

noncomputable section
set_option autoImplicit false
namespace OddZetaCount
open MeasureTheory

private lemma positive_kernel_strips {r t : ℝ} (hr : 0 < r) (hrt : r < t)
    {U : ℝ → ℝ} (hU : Continuous U) (hpos : ∀ x, 0 < U x) :
    (t-r)*((∫ x in (0:ℝ)..r, Real.log (U x)) + (∫ x in (0:ℝ)..t, Real.log (U x))) ≤
      (∫ x in (0:ℝ)..t, ∫ y in (0:ℝ)..t, Real.log (U x + U y)) -
      (∫ x in (0:ℝ)..r, ∫ y in (0:ℝ)..r, Real.log (U x + U y)) := by
  let f (x y : ℝ) := Real.log (U x + U y)
  let I (s x : ℝ) := ∫ y in (0:ℝ)..s, f x y
  have hf : Continuous f.uncurry := by
    unfold Function.uncurry f
    exact ((hU.comp continuous_fst).add (hU.comp continuous_snd)).log
      (fun _ => (add_pos (hpos _) (hpos _)).ne')
  have hf' (x : ℝ) : Continuous (f x) :=
    (continuous_const.add hU).log (fun _ => (add_pos (hpos x) (hpos _)).ne')
  have hI (s : ℝ) : Continuous (I s) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := volume) (f := f) hf 0 s
  have hlog : Continuous (fun x => Real.log (U x)) := hU.log (fun x => (hpos x).ne')
  have hleft (x : ℝ) : I r x + (t-r)*Real.log (U x) ≤ I t x := by
    have hle := intervalIntegral.integral_mono_on (μ := volume) hrt.le
      (intervalIntegrable_const (c := Real.log (U x)))
      ((hf' x).intervalIntegrable r t) (fun y _ =>
        Real.log_le_log (hpos x) (le_add_of_nonneg_right (hpos y).le))
    rw [intervalIntegral.integral_const, smul_eq_mul] at hle
    unfold I
    rw [← intervalIntegral.integral_add_adjacent_intervals
      ((hf' x).intervalIntegrable 0 r) ((hf' x).intervalIntegrable r t)]
    exact add_le_add_right hle _
  have hright (x : ℝ) : (∫ y in (0:ℝ)..t, Real.log (U y)) ≤ I t x :=
    intervalIntegral.integral_mono_on (μ := volume) (hr.trans hrt).le
      (hlog.intervalIntegrable 0 t) ((hf' x).intervalIntegrable 0 t)
      (fun y _ => Real.log_le_log (hpos y) (le_add_of_nonneg_left (hpos x).le))
  have hmul : Continuous (fun x => (t-r)*Real.log (U x)) := (continuous_const (y := t-r)).mul hlog
  have h₁ := intervalIntegral.integral_mono_on (μ := volume) hr.le
    ((show Continuous (fun x => I r x + (t-r)*Real.log (U x)) from (hI r).add hmul).intervalIntegrable 0 r) ((hI t).intervalIntegrable 0 r)
    (fun x _ => hleft x)
  rw [intervalIntegral.integral_add ((hI r).intervalIntegrable 0 r)
    (hmul.intervalIntegrable 0 r), intervalIntegral.integral_const_mul] at h₁
  have h₂ := intervalIntegral.integral_mono_on (μ := volume) hrt.le
    (intervalIntegrable_const (c := ∫ y in (0:ℝ)..t, Real.log (U y)))
    ((hI t).intervalIntegrable r t) (fun x _ => hright x)
  rw [intervalIntegral.integral_const, smul_eq_mul] at h₂
  change _ ≤ (∫ x in (0:ℝ)..t, I t x) - (∫ x in (0:ℝ)..r, I r x)
  rw [← intervalIntegral.integral_add_adjacent_intervals
    ((hI t).intervalIntegrable 0 r) ((hI t).intervalIntegrable r t)]
  linarith only [h₁, h₂]

theorem kernel_strips {r t : ℝ} (hr : 0 < r) (hrt : r < t) (ht : t < 1) :
    (t-r)*((∫ x in (0:ℝ)..r, Real.log (semicircleU x)) +
      (∫ x in (0:ℝ)..t, Real.log (semicircleU x))) ≤ fixedSpanK t - fixedSpanK r := by
  let clip (x : ℝ) := max 0 (min x t)
  let U := semicircleU ∘ clip
  have ht₀ := (hr.trans hrt).le
  have hU : Continuous U := continuous_semicircleU.comp (by unfold clip; fun_prop)
  have hpos (x : ℝ) : 0 < U x := semicircleU_pos_of_mem_Icc ht
    ⟨le_max_left _ _, max_le ht₀ (min_le_right _ _)⟩
  have heq {s : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (x : ℝ) (hx : x ∈ Set.uIcc 0 s) :
      U x = semicircleU x := by
    rw [Set.uIcc_of_le hs] at hx
    simp only [U, Function.comp_apply, clip, min_eq_left (hx.2.trans hst), max_eq_right hx.1]
  have hlog {s : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
      (∫ x in (0:ℝ)..s, Real.log (U x)) = (∫ x in (0:ℝ)..s, Real.log (semicircleU x)) := by
    apply intervalIntegral.integral_congr
    intro x hx
    simp only [heq hs hst x hx]
  have hK {s : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
      (∫ x in (0:ℝ)..s, ∫ y in (0:ℝ)..s, Real.log (U x + U y)) = fixedSpanK s := by
    apply intervalIntegral.integral_congr
    intro x hx
    apply intervalIntegral.integral_congr
    intro y hy
    simp only [heq hs hst x hx, heq hs hst y hy]
  have h := positive_kernel_strips hr hrt hU hpos
  rwa [hlog hr.le hrt.le, hlog ht₀ le_rfl, hK ht₀ le_rfl, hK hr.le hrt.le] at h

end OddZetaCount

#print axioms OddZetaCount.kernel_strips
