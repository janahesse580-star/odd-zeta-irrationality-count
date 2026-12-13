import OddZetaCount.SlowLog
import OddZetaCount.ProbeTransfer

/-!
# The determinant loss at fixed span

A defect of at most 3 B (n + 2 τ n) is affordable since B/s tends
to zero. The additional cost of log(p!) is taken after fixing s.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
namespace OddZetaCount.FixedSpan
open Filter Real

def defectRate (τ : ℕ) (g : ℝ) := 6 * |g| * (1 + 2*(τ:ℝ))

lemma factorial_cost {s τ : ℕ} {ε : ℝ} (hs : 0 < s) (ht : 0 < τ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ p : ℕ, 0 < p → p ≤ s*n*τ →
      log (p.factorial:ℝ) ≤ (p:ℝ)*(n*(ε/2)) := by
  have hh := log_linear_eventually (log ((s:ℝ)*τ)) zero_lt_one (half_pos he)
  filter_upwards [hh] with n hn
  intro p hp hp'
  refine (log_factorial_upper hp).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hx : (p:ℝ) ≤ (s:ℝ)*τ*(n+1) := by
    have h : (p:ℝ) ≤ (s:ℝ)*n*τ := by exact_mod_cast hp'
    linarith only [h, show 0 ≤ (s:ℝ)*τ by positivity]
  have h := Real.log_le_log (by positivity) hx
  rw [Real.log_mul (by positivity) (by positivity)] at h
  linarith only [h, hn]

theorem kernel_extra_eventually {s τ B : ℕ} {ε g : ℝ} (hs : 0 < s) (ht : 0 < τ)
    (he : 0 < ε) (hb : defectRate τ g * B ≤ s*(ε/2)) :
    ∀ᶠ n : ℕ in atTop, ∀ w : Probe, 0 < w.p → w.p ≤ s*n*τ →
      w.p - w.m ≤ 3*B*(n+2*(τ*n)) → w.L = (w.p:ℝ) * g →
      w.extra ≤ ((s:ℝ)*n*τ)^2 * ε := by
  filter_upwards [factorial_cost hs ht he] with n hn
  intro w hp hp' hm hl
  have hδ : ((w.p - w.m : ℕ):ℝ) ≤ 3*B*(n+2*((τ:ℝ)*n)) := by exact_mod_cast hm
  have hloss : 2 * w.L * ((w.p - w.m : ℕ):ℝ) ≤ (w.p:ℝ)*n*s*(ε/2) := by
    rw [hl]
    calc
      _ ≤ 2 * (w.p*|g|) * (3*B*(n+2*((τ:ℝ)*n))) := by
        apply mul_le_mul _ hδ (by positivity) (by positivity)
        gcongr
        exact le_abs_self _
      _ = ((w.p:ℝ)*n) * (defectRate τ g * B) := by unfold defectRate; ring
      _ ≤ _ := by rw [mul_assoc _ (s:ℝ)]; gcongr
  have ha : (w.p:ℝ)*n*s ≤ ((s:ℝ)*n*τ)^2 := by
    have h₁ : (w.p:ℝ) ≤ (s:ℝ)*n*τ := by exact_mod_cast hp'
    have h₂ : (n:ℝ)*s ≤ (s:ℝ)*n*τ := by
      rw [mul_comm (n:ℝ)]
      exact le_mul_of_one_le_right (by positivity) (by exact_mod_cast ht)
    rw [mul_assoc, sq]
    gcongr
  have hfac : log (w.p.factorial:ℝ) ≤ (w.p:ℝ)*n*s*(ε/2) := by
    refine (hn w.p hp hp').trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity)
      (show (1:ℝ) ≤ s by exact_mod_cast hs)) (half_pos he).le
  unfold Probe.extra
  linarith only [hloss,hfac,mul_le_mul_of_nonneg_right ha he.le]

end OddZetaCount.FixedSpan
