import OddZetaCount.SlowLog
import OddZetaCount.RowBudget
import OddZetaCount.KernelExistence

/-!
# Growth of the two arithmetical factors of an actual probe

The quotient columns, integer clearing factor and set of orbits are
fixed before n grows. The degree bound is uniform in n.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace OddZetaCount.FixedSpan
open Real Filter Topology

lemma kernel_factor_upper (B : Finset ℕ) (u : ℕ) {D s n : ℕ} {C : ℝ}
    (hc : 0 ≤ C) (hd : D ≤ n*s) :
    kernelRowFactor B u D C ≤ kernelRowFactor B u s C * ((n:ℝ)+1) := by
  let N : ℝ := ∑ b ∈ B, ((fullOrbit b).card:ℝ)
  have hN : 0 ≤ N := by unfold N; positivity
  have hh : (D:ℝ)+1 ≤ ((s:ℝ)+1)*(n+1) := by
    have he : (D:ℝ) ≤ (n:ℝ)*s := by exact_mod_cast hd
    nlinarith
  unfold kernelRowFactor
  push_cast
  change 1 + 8*((u:ℝ)*(D+1))*C*N ≤ (1+8*((u:ℝ)*(s+1))*C*N)*((n:ℝ)+1)
  linarith only [Nat.cast_nonneg (α := ℝ) n, mul_le_mul_of_nonneg_left hh
    (show 0 ≤ 8 * (u:ℝ) * C * N by positivity)]

theorem row_size_eventually (B : Finset ℕ) (u : ℕ) {s A : ℕ} {C : ℝ}
    (hs : 0 < s) (hA : 0 < A) (hc : 0 ≤ C) (τ r : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ D : ℕ, D ≤ n*s →
      log 2 + log (kernelRowFactor B u D C) + log (kernelWindowScale n s A) +
        2*(s:ℝ)*log τ - log (poleFloor r) ≤ 5*n*s := by
  let a := log 2 + log (kernelRowFactor B u s C) + log A + 2*(s:ℝ)*log τ - log (poleFloor r)
  have he := log_linear_eventually a (by positivity : 0 < (s:ℝ)+1) (by positivity : 0 < 3*(s:ℝ))
  filter_upwards [he, lcm_linear_eventually] with n hn hl
  intro D hd
  have hh := Real.log_le_log (zero_lt_one.trans_le (kernelRowFactor_ge_one B u D hc))
    (kernel_factor_upper B u hc hd)
  rw [Real.log_mul (zero_lt_one.trans_le (kernelRowFactor_ge_one B u s hc)).ne'
    (by positivity)] at hh
  have hL : (0:ℝ) < lcmUpTo (n+1) := by exact_mod_cast lcmUpTo_pos _
  unfold kernelWindowScale
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow]
  unfold a at hn
  linarith only [hh,hn,mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) s)]

theorem kernel_rows_eventually (B : Finset ℕ) (u : ℕ) {s A : ℕ} {C τ r ε : ℝ}
    (hs : 0 < s) (hA : 0 < A) (hc : 0 ≤ C) (ht : 1 ≤ τ) (hr : 0 ≤ r) (hr1 : r < 1)
    (ht' : shiftParam τ r ≤ 1/2) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ D H : ℕ, D ≤ n*s → (H:ℝ)*(τ*n)⁻¹ = r →
      rowTotal n s H τ (kernelWindowScale n s A) (kernelRowFactor B u D C) ≤
        ((s:ℝ)*n*τ)^2 * (ε - (gridGain r τ 0 - 5/τ)) := by
  filter_upwards [eventually_gt_atTop 0, row_size_eventually B u hs hA hc τ r,
    (gridGain_mesh r τ).eventually_const_le (sub_lt_self _ he)] with n hn hsz hg
  intro D H hd hh
  exact row_budget hn hs ht (lt_of_lt_of_le (by positivity : (0:ℝ) < n)
    (kernelWindowScale_ge hs hA)) hr hr1 ht' hh (hsz D hd) hg

end OddZetaCount.FixedSpan
