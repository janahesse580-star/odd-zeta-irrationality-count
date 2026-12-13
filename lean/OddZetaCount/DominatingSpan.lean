import OddZetaCount.StrictSpan
import OddZetaCount.SpanExactLimit
import OddZetaCount.RationalChoice

/-!
# Matching the original fixed-span exponents

The target gain of any fixed ratio below one stays strictly below
π²/8 for sufficiently long spans. A longer span with an integer
ratio can meet that target while decreasing the cost.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
namespace OddZetaCount.FixedSpan
open Real Filter Topology

lemma spanCost_decreasing {V β : ℝ} (hV : 0 < V) (hβ : 0 < β) {u t : ℕ}
    (hu : 0 < u) (ht : u ≤ t) : spanCost V β t ≤ spanCost V β u := by
  have hi := one_div_le_one_div_of_le (by positivity : (0:ℝ) < u)
    (show (u:ℝ) ≤ t by exact_mod_cast ht)
  rw [one_div, one_div] at hi
  unfold spanCost
  gcongr

theorem dominant_window {G : ℝ} (h : G < π^2/8) (u : ℕ) :
    ∃ a t : ℕ, 0 < a ∧ a < t ∧ ∃ r : ℝ, 0 < r ∧ r < 1 ∧
      (∀ n : ℕ, 0 < n → ((a*n : ℕ):ℝ)*((t:ℝ)*n)⁻¹ = r) ∧
      shiftParam t r ≤ 1/2 ∧ u ≤ t ∧ G ≤ gridGain r t 0 - 5/(t:ℝ) := by
  have hh := (fixedSpanF_tendsto_pi_sq_div_eight.comp ratio_limit).eventually_const_lt h
  obtain ⟨j, hj, hF⟩ := ((eventually_gt_atTop (0:ℕ)).and hh).exists
  let r := (j:ℝ)/(j+1)
  have hr : 0 < r := by unfold r; positivity
  have hr' : r < 1 := (div_lt_iff₀ (by positivity : (0:ℝ) < j+1)).mpr (by linarith)
  have ht : Tendsto (fun i : ℕ => (j+1)*i) atTop atTop :=
    tendsto_atTop_mono (fun i => Nat.le_mul_of_pos_left i (Nat.succ_pos j)) tendsto_id
  have hl : Tendsto (fun t : ℕ => 5/(t:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hg := (gridGain_limit hr hr').sub hl
  rw [sub_zero] at hg
  have hs := (shiftParam_limit r).eventually_le_const (show (0:ℝ) < 1/2 by norm_num)
  obtain ⟨i, hi, hshift, hu, hgap⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (ht.eventually (hs.and ((eventually_ge_atTop u).and (hg.eventually_const_le hF))))).exists
  refine ⟨j*i, (j+1)*i, by positivity, Nat.mul_lt_mul_of_pos_right (by omega) hi,
    r, hr, hr', ?_, hshift, hu, hgap⟩
  intro n hn
  unfold r
  push_cast
  field_simp

theorem original_span_budget {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    ∀ᶠ t : ℕ in atTop, spanGain r t < π^2/8 :=
  (spanGain_limit hr hr1).eventually_lt_const (fixedSpanF_lt_pi_sq_div_eight hr hr1)

end OddZetaCount.FixedSpan
