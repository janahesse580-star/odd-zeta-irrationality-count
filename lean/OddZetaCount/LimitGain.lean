import OddZetaCount.WindowSum

/-!
# Two limits of the finite logarithmic estimate

First shrink the mesh with τ fixed. Only afterwards is the cost of the
two endpoint errors made small by choosing a sufficiently long span.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace OddZetaCount.FixedSpan
open Real Filter Topology

@[fun_prop] lemma primitive_continuous : Continuous primitive := by
  have h : primitive = (fun x : ℝ => x * (x * log x) / 2 - 3*x^2/4) := by
    funext x
    unfold primitive
    ring
  rw [h]
  exact ((continuous_id.mul Real.continuous_mul_log).div_const _).sub (by fun_prop)

@[fun_prop] lemma logPrimitive_continuous : Continuous logPrimitive :=
  Real.continuous_mul_log.sub continuous_id

theorem gridGain_mesh (r τ : ℝ) :
    Tendsto (fun n : ℕ => gridGain r τ (τ*n)⁻¹) atTop (𝓝 (gridGain r τ 0)) := by
  have h : Continuous (gridGain r τ) := by
    unfold gridGain
    fun_prop
  have hd : Tendsto (fun n : ℕ => (τ*(n:ℝ))⁻¹) atTop (𝓝 0) := by
    have ht : Tendsto (fun t : ℕ => (t:ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_natCast_atTop_atTop.inv_tendsto_atTop
    simpa only [mul_inv_rev, zero_mul] using ht.mul_const τ⁻¹
  exact (h.tendsto 0).comp hd

theorem shiftParam_limit (r : ℝ) :
    Tendsto (fun t : ℕ => shiftParam t r) atTop (𝓝 0) := by
  have ht : Tendsto (fun t : ℕ => (t:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.inv_tendsto_atTop
  simpa only [shiftParam, div_eq_mul_inv, mul_inv_rev, ← mul_assoc, mul_zero] using
    ht.const_mul (2 * (1-r)⁻¹)

theorem gridGain_limit {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    Tendsto (fun t : ℕ => gridGain r t 0) atTop (𝓝 (fixedSpanF r)) := by
  have ht : Tendsto (fun t : ℕ => (t:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.inv_tendsto_atTop
  have h := ((shiftK_tendsto r hr hr1).comp (shiftParam_limit r)).sub
    ((((primitive_continuous.tendsto (0+2*r)).comp (ht.add_const (2*r))).sub
      ((primitive_continuous.tendsto 0).comp ht)).div_const 2)
  have hp := h.add (((logPrimitive_continuous.tendsto 0).comp ht).const_mul r)
  have he : fixedSpanK r - (primitive (0+2*r) - primitive 0)/2 + r * logPrimitive 0 =
      fixedSpanF r := by
    simp [fixedSpanF, primitive, logPrimitive]
    ring
  rw [he] at hp
  simpa only [gridGain, Function.comp_def, mul_zero, add_zero] using hp

theorem gridGain_gap {r V β : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (h : (2 * V / 3) * β ^ 3 < fixedSpanF r) :
    ∀ᶠ t : ℕ in atTop, shiftParam t r ≤ 1/2 ∧
      spanCost V β t + 5/(t:ℝ) < gridGain r t 0 := by
  have ht : Tendsto (fun t : ℕ => (t:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.inv_tendsto_atTop
  have hc : Continuous (fun a : ℝ => (2 + a) ^ 2 / 6 * V * β ^ 3 + 5*a) := by fun_prop
  have hl := (hc.tendsto 0).comp ht
  rw [show (2 + (0:ℝ)) ^ 2 / 6 * V * β ^ 3 + 5*0 = (2 * V / 3) * β ^ 3 by ring] at hl
  filter_upwards [(shiftParam_limit r).eventually_le_const (show (0:ℝ) < 1/2 by norm_num),
    hl.eventually_lt (gridGain_limit hr hr1) h] with t h₁ h₂
  exact ⟨h₁, by simpa only [spanCost, Function.comp_def, div_eq_mul_inv] using h₂⟩

end OddZetaCount.FixedSpan
