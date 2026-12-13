import OddZetaCount.PNTBridge

/-!
# Lower order logarithmic costs at fixed s and span
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
namespace OddZetaCount.FixedSpan
open Real Filter Topology

/-- A tangent to log at a sufficiently large constant suffices. -/
lemma log_linear_eventually (a : ℝ) {b ε : ℝ} (hb : 0 < b) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, a + b * log (n+1:ℝ) ≤ n*ε := by
  let t := 2*b/ε
  have ht : 0 < t := by unfold t; positivity
  have hn : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hn.eventually (eventually_ge_atTop ((a + b * log t + ε/2)*2/ε))] with n h
  have h' := (div_le_iff₀ he).mp h
  have hx := Real.log_le_self (show 0 ≤ ((n:ℝ)+1)/t by positivity)
  rw [Real.log_div (by positivity) ht.ne'] at hx
  have h₁ := mul_le_mul_of_nonneg_left hx hb.le
  rw [show b * (((n:ℝ)+1)/t) = (n+1)*ε/2 by unfold t; field_simp] at h₁
  linarith only [h',h₁]

lemma lcm_linear_eventually :
    ∀ᶠ n : ℕ in atTop, log (lcmUpTo (n+1) : ℝ) ≤ 2*n := by
  have h := log_lcmUpTo_div_tendsto_one.eventually_le_const (show (1:ℝ) < 3/2 by norm_num)
  filter_upwards [(tendsto_add_atTop_nat 1).eventually h, eventually_ge_atTop 3] with n h₁ h₂
  have h₃ : (3:ℝ) ≤ n := by exact_mod_cast h₂
  have hl := (div_le_iff₀ (by positivity : (0:ℝ) < ((n+1 : ℕ) : ℝ))).mp h₁
  push_cast at hl
  linarith

lemma log_factorial_upper {p : ℕ} (hp : 0 < p) :
    log (p.factorial:ℝ) ≤ (p:ℝ)*log p := by
  have h : (p.factorial:ℝ) ≤ (p:ℝ)^p := by exact_mod_cast Nat.factorial_le_pow p
  simpa only [Real.log_pow] using Real.log_le_log
    (show 0 < (p.factorial:ℝ) by exact_mod_cast Nat.factorial_pos p) h

end OddZetaCount.FixedSpan
