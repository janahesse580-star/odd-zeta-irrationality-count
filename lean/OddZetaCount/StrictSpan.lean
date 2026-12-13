import OddZetaCount.KernelStrips
import OddZetaCount.SemicircleMean

/-!
# Strict increase of the limiting fixed-span gain

Two strips of the integration square contribute at least
(t²-r²)(log 2 - 1). The elementary term more than compensates
for this possible decrease.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
namespace OddZetaCount
open Real Filter Topology

private lemma first_part {r t : ℝ} (hr : 0 < r) (hrt : r < t) (ht : t < 1) :
    r^2 * (3/2 - log (2*r)) <
      t^2 * (3/2 - log (2*t)) + (t^2-r^2)*(log 2 - 1) := by
  have ht0 := hr.trans hrt
  have h := Real.log_le_sub_one_of_pos (show 0 < t^2 / r^2 by positivity)
  rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow] at h
  have h₁ := mul_le_mul_of_nonneg_right h (sq_nonneg r)
  rw [sub_mul (t^2/r^2), div_mul_cancel₀ _ (by positivity : r^2 ≠ 0)] at h₁
  push_cast at h₁
  rw [Real.log_mul (by norm_num) hr.ne', Real.log_mul (by norm_num) ht0.ne']
  have h₂ := mul_neg_of_pos_of_neg (sub_pos.mpr (pow_lt_pow_left₀ hrt hr.le (by decide : 2 ≠ 0)))
    (Real.log_neg ht0 ht)
  linarith only [h₁,h₂]

theorem fixedSpanF_strict {r t : ℝ} (hr : 0 < r) (hrt : r < t) (ht : t < 1) :
    fixedSpanF r < fixedSpanF t := by
  have h := mul_le_mul_of_nonneg_left (add_le_add (semicircle_mean hr (hrt.trans ht))
    (semicircle_mean (hr.trans hrt) ht)) (sub_nonneg.mpr hrt.le)
  have hK := h.trans (kernel_strips hr hrt ht)
  unfold fixedSpanF
  linarith only [hK, first_part hr hrt ht]

theorem fixedSpanF_lt_pi_sq_div_eight {r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    fixedSpanF r < π^2/8 := by
  obtain ⟨t, hrt, ht⟩ := exists_between hr'
  refine (fixedSpanF_strict hr hrt ht).trans_le ?_
  apply ge_of_tendsto fixedSpanF_tendsto_pi_sq_div_eight
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds ht)] with x hx hx'
  exact (fixedSpanF_strict (hr.trans hrt) hx' hx).le

end OddZetaCount
