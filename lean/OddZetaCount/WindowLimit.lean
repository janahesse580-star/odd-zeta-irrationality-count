import OddZetaCount.ShiftedIntegral

/-!
# Finite windows for a strict limiting budget

The double integral is in variables scaled by τ. The tiny residual logarithm
in the Stirling expression is bounded from below using log τ ≤ τ.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace OddZetaCount.FixedSpan

open Filter Real Topology

def primitive (x : ℝ) : ℝ := x ^ 2 * (log x / 2 - 3 / 4)

def spanGain (r τ : ℝ) : ℝ :=
  r / τ * ((1 + τ) * log (1 + τ) - τ * log τ - 2 -
    (primitive (1 + 2 * r * τ) - primitive 1) / (2 * r * τ) +
    r * τ * log (τ + 1 / 2)) + shiftK r (1 / (2 * τ + 1))

def spanCost (V β τ : ℝ) : ℝ :=
  (2 + τ⁻¹) ^ 2 / 6 * V * β ^ 3

def gainLower (r a : ℝ) : ℝ :=
  r * ((1 + a) * log (1 + a) - 2 * a) +
    (a + 2 * r) ^ 2 * (3 / 8 - log (a + 2 * r) / 4) - 3 * a ^ 2 / 8 +
    r ^ 2 * log (1 + a / 2) - a / 4 + shiftK r (a / (2 + a))

theorem gainLower_le {r τ : ℝ} (hr : 0 < r) (ht : 0 < τ) :
    gainLower r τ⁻¹ ≤ spanGain r τ := by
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
  have hdiff : spanGain r τ - gainLower r τ⁻¹ = (τ - log τ) / (4 * τ ^ 2) := by
    unfold spanGain gainLower primitive
    rw [h1, h2, h3, h4, Real.log_one]
    field_simp
    ring
  rw [← sub_nonneg, hdiff]
  exact div_nonneg (sub_nonneg.mpr (Real.log_le_self ht.le)) (by positivity)

theorem gainLower_tendsto {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    Tendsto (gainLower r) (𝓝 0) (𝓝 (fixedSpanF r)) := by
  let f : ℝ → ℝ := fun a =>
    r * ((1 + a) * log (1 + a) - 2 * a) +
      (a + 2 * r) ^ 2 * (3 / 8 - log (a + 2 * r) / 4) - 3 * a ^ 2 / 8 +
      r ^ 2 * log (1 + a / 2) - a / 4
  have hc : ContinuousAt f 0 := by
    unfold f
    fun_prop (disch := positivity)
  have ht : Tendsto (fun a : ℝ => a / (2 + a)) (𝓝 0) (𝓝 0) := by
    have h : ContinuousAt (fun a : ℝ => a / (2 + a)) 0 := by fun_prop (disch := norm_num)
    simpa using h.tendsto
  have h := hc.tendsto.add ((shiftK_tendsto r hr hr1).comp ht)
  have he : f 0 + fixedSpanK r = fixedSpanF r := by
    simp [f, fixedSpanF]
    ring
  rw [he] at h
  exact h

theorem eventual_span {r V β : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (h : (2 * V / 3) * β ^ 3 < fixedSpanF r) :
    ∀ᶠ τ : ℕ in atTop, spanCost V β τ < spanGain r τ := by
  have hτ : Tendsto (fun τ : ℕ => (τ : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.inv_tendsto_atTop
  have hcost : Tendsto (fun τ : ℕ => spanCost V β τ) atTop (𝓝 ((2 * V / 3) * β ^ 3)) := by
    have hc : Continuous (fun a : ℝ => (2 + a) ^ 2 / 6 * V * β ^ 3) := by fun_prop
    have hl := (hc.tendsto 0).comp hτ
    rw [show (2 + (0:ℝ)) ^ 2 / 6 * V * β ^ 3 = (2 * V / 3) * β ^ 3 by ring] at hl
    exact hl
  have hl := (gainLower_tendsto hr hr1).comp hτ
  filter_upwards [hcost.eventually_lt hl h, eventually_gt_atTop 0] with τ hlt ht
  exact hlt.trans_le (gainLower_le hr (by exact_mod_cast ht))

end OddZetaCount.FixedSpan
