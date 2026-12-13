import OddZetaCount.ClosedIntegral

/-!
# Mean logarithm of the semicircle profile

The mean on an initial interval dominates that on every longer
interval. The endpoint is taken only after this comparison.
-/

noncomputable section
set_option autoImplicit false
namespace OddZetaCount
open Real Filter MeasureTheory intervalIntegral Topology

private lemma semicircle_average_compare {r t : ℝ} (hr : 0 < r) (hrt : r < t)
    (ht : t < 1) :
    r * (∫ x in (0:ℝ)..t, Real.log (semicircleU x)) ≤
      t * (∫ x in (0:ℝ)..r, Real.log (semicircleU x)) := by
  let f (x : ℝ) := Real.log (semicircleU x)
  have hi {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ t) :
      IntervalIntegrable f volume a b := by
    apply ContinuousOn.intervalIntegrable
    intro y hy
    rw [Set.uIcc_of_le hab] at hy
    have hp := semicircleU_pos_of_mem_Icc ht ⟨ha.trans hy.1,hy.2.trans hb⟩
    exact (continuous_semicircleU.continuousAt.log hp.ne').continuousWithinAt
  have hm {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ t) : f b ≤ f a := by
    apply Real.log_le_log (semicircleU_pos_of_mem_Icc ht ⟨ha.trans hab,hb⟩)
    exact Real.sqrt_le_sqrt (sub_le_sub_left (pow_le_pow_left₀ ha hab 2) _)
  have h₁ := hi hr.le hrt.le le_rfl
  have h₀ := hi le_rfl hr.le hrt.le
  have hleft : r * f r ≤ ∫ x in (0:ℝ)..r, f x := by
    have h := intervalIntegral.integral_mono_on hr.le
      (intervalIntegrable_const (c := f r)) h₀
      (fun x hx => hm hx.1 hx.2 hrt.le)
    simpa [intervalIntegral.integral_const] using h
  have hright : (∫ x in r..t, f x) ≤ (t-r)*f r := by
    have h := intervalIntegral.integral_mono_on hrt.le h₁
      (intervalIntegrable_const (c := f r))
      (fun x hx => hm hr.le hx.1 hx.2)
    simpa [intervalIntegral.integral_const] using h
  change r * (∫ x in (0:ℝ)..t, f x) ≤ t * (∫ x in (0:ℝ)..r, f x)
  rw [← integral_add_adjacent_intervals h₀ h₁]
  linarith only [mul_le_mul_of_nonneg_left hleft (sub_nonneg.mpr hrt.le),
    mul_le_mul_of_nonneg_left hright hr.le]

theorem semicircle_mean {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    r*(Real.log 2 - 1) ≤ ∫ x in (0:ℝ)..r, Real.log (semicircleU x) := by
  let g (t : ℝ) := ((1+t)*Real.log (1+t) - (1-t)*Real.log (1-t) - 2*t)/2
  have hg : Continuous g := by
    have h₁ := Real.continuous_mul_log.comp (show Continuous (fun t : ℝ => 1+t) by fun_prop)
    have h₂ := Real.continuous_mul_log.comp (show Continuous (fun t : ℝ => 1-t) by fun_prop)
    exact ((h₁.sub h₂).sub (continuous_const.mul continuous_id)).div_const _
  have hlim : Tendsto g (𝓝[<] 1) (𝓝 (Real.log 2 - 1)) := by
    have he : g 1 = Real.log 2 - 1 := by
      unfold g
      rw [show (1:ℝ)+1=2 by norm_num,sub_self,zero_mul]
      ring
    rw [← he]
    exact (hg.tendsto 1).mono_left nhdsWithin_le_nhds
  let v := ∫ x in (0:ℝ)..r, Real.log (semicircleU x)
  have hright : Tendsto (fun t : ℝ => t*v) (𝓝[<] 1) (𝓝 v) := by
    simpa using (tendsto_id.mono_left (nhdsWithin_le_nhds (a := (1:ℝ)) (s := Set.Iio 1))).mul_const v
  refine le_of_tendsto_of_tendsto (hlim.const_mul r) hright ?_
  filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Ioi_mem_nhds hr1)] with t ht hrt
  change t < 1 at ht
  change r < t at hrt
  have h := semicircle_average_compare hr hrt ht
  rw [integral_log_semicircleU_lt_one (hr.trans hrt).le ht] at h
  exact h

end OddZetaCount

#print axioms OddZetaCount.semicircle_mean
