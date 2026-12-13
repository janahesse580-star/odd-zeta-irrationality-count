import OddZetaCount.WindowLimit

/-!
# Exact limiting gain of the finite-span windows

For τ ≥ 1 the difference from the continuous lower estimate is between
zero and 1/(4τ). This controls both sides of the limit.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace OddZetaCount.FixedSpan

open Filter Real Topology

lemma spanGain_sub_lower {r τ : ℝ} (hr : 0 < r) (ht : 0 < τ) :
    spanGain r τ - gainLower r τ⁻¹ = (τ - log τ) / (4 * τ ^ 2) := by
  have h1 : log (1 + τ) = log τ + log (1 + τ⁻¹) := by
    rw [← Real.log_mul ht.ne' (by positivity)]
    congr 1
    field_simp
    ring
  have h2 : log (1 + 2*r*τ) = log τ + log (τ⁻¹ + 2*r) := by
    rw [← Real.log_mul ht.ne' (by positivity)]
    congr 1
    field_simp
  have h3 : log (τ + 1 / 2) = log τ + log (1 + τ⁻¹ / 2) := by
    rw [← Real.log_mul ht.ne' (by positivity)]
    congr 1
    field_simp
  have h4 : 1 / (2 * τ + 1) = τ⁻¹ / (2 + τ⁻¹) := by
    field_simp
  unfold spanGain gainLower primitive
  rw [h1, h2, h3, h4, Real.log_one]
  field_simp
  ring

lemma spanGain_error {r τ : ℝ} (hr : 0 < r) (ht : 1 ≤ τ) :
    0 ≤ spanGain r τ - gainLower r τ⁻¹ ∧
    spanGain r τ - gainLower r τ⁻¹ ≤ τ⁻¹ / 4 := by
  have ht' := zero_lt_one.trans_le ht
  refine ⟨sub_nonneg.mpr (gainLower_le hr ht'), ?_⟩
  rw [spanGain_sub_lower hr ht']
  calc
    _ ≤ τ / (4 * τ ^ 2) :=
      div_le_div_of_nonneg_right (sub_le_self _ (Real.log_nonneg ht)) (by positivity)
    _ = τ⁻¹ / 4 := by field_simp

theorem spanGain_limit {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    Tendsto (fun t : ℕ => spanGain r t) atTop (𝓝 (fixedSpanF r)) := by
  have hi : Tendsto (fun t : ℕ => (t : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.inv_tendsto_atTop
  have hu := hi.div_const 4
  rw [zero_div] at hu
  have he : Tendsto (fun t : ℕ => spanGain r t - gainLower r (t : ℝ)⁻¹)
      atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ hu
    · filter_upwards [eventually_ge_atTop (1:ℕ)] with t ht
      exact (spanGain_error hr (by exact_mod_cast ht : 1 ≤ (t:ℝ))).1
    · filter_upwards [eventually_ge_atTop (1:ℕ)] with t ht
      exact (spanGain_error hr (by exact_mod_cast ht : 1 ≤ (t:ℝ))).2
  have h := he.add ((gainLower_tendsto hr hr1).comp hi)
  rw [zero_add] at h
  exact h.congr fun _ => sub_add_cancel _ _

end OddZetaCount.FixedSpan

#print axioms OddZetaCount.FixedSpan.spanGain_limit
