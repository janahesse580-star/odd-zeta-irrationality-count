import OddZetaCount.SmallWeight
import OddZetaCount.StrongPoint
import OddZetaCount.ScaleDifference

/-!
# An error-free large-support bound

Only a fixed additive error in the number of scales in a terminal band
is needed. Multiplication by q leaves this error independent of q. The
strict moment margin absorbs it once B is sufficiently large.
-/

noncomputable section
set_option autoImplicit false
namespace OddZetaCount.Round50

open Finset Filter RankAllocation

def totalWeight (B : ℕ) : ℝ := ∑ m ∈ scales B, (Nat.totient m : ℝ) / B

def clippedLoss (B q : ℕ) : ℝ :=
  ∑ m ∈ scales B, max ((Nat.totient m : ℝ) / B - discount (scales B) capVal8 q m) 0

theorem weight_ratio :
    Tendsto (fun B : ℕ => totalWeight B / B) atTop (nhds Z8) := by
  refine totient_sum_tendsto8.congr (fun B => ?_)
  unfold totalWeight scales
  rw [← Finset.sum_div, div_div, sq]

theorem weight_margin (C : ℝ) :
    ∀ᶠ B : ℕ in atTop, 9 * (B : ℝ) / 76 + 2 + C ≤ totalWeight B := by
  have hgap : (1 : ℝ) / 8 < Z8 := lt_of_lt_of_le (by norm_num) Z8_lower
  have hB : Tendsto (fun B : ℕ => (B : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [weight_ratio.eventually_const_lt hgap, hB.eventually
    (eventually_ge_atTop (152 * (2 + C))), eventually_gt_atTop (0 : ℕ)] with B h1 h2 h3
  have ht := (lt_div_iff₀ (show (0 : ℝ) < B by exact_mod_cast h3)).mp h1
  linarith

lemma terminal_cutoff (B : ℕ) {q : ℕ} (hq : 19 ≤ q) :
    ⌊(1 - 2 / (q : ℝ)) * B⌋₊ ≤ B ∧
      (B : ℝ) - (⌊(1 - 2 / (q : ℝ)) * B⌋₊ : ℝ) ≤ 2 * B / (q : ℝ) + 1 := by
  have hq' : (19 : ℝ) ≤ q := by exact_mod_cast hq
  have hp : 0 < (q : ℝ) := by linarith
  have hlow : 0 ≤ 1 - 2 / (q : ℝ) := sub_nonneg.mpr ((div_le_iff₀ hp).mpr (by linarith))
  constructor
  · have hf := Nat.floor_le (mul_nonneg hlow (Nat.cast_nonneg B (α := ℝ)))
    have hu : (1 - 2 / (q : ℝ)) * B ≤ B :=
      mul_le_of_le_one_left (by positivity) (sub_le_self _ (by positivity))
    exact_mod_cast hf.trans hu
  · have h := Nat.lt_floor_add_one ((1 - 2 / (q : ℝ)) * B)
    have he : 2 * (B : ℝ) / q = 2 / (q : ℝ) * B := by ring
    rw [he]
    linarith

/-- After multiplication by q the fixed error is independent of q.
The leading coefficient is 13/20 + 8/5 = 9/4, divided by q. -/
theorem scaled_loss_le {B q : ℕ} {C : ℝ} (hB : 0 < B) (hq : 19 ≤ q) (hc : 0 ≤ C)
    (hband : ∀ T : ℕ, T ≤ B → ((scales B \ scales T).card : ℝ) ≤ (B : ℝ) - T + C) :
    clippedLoss B q * q ≤ 9 * B / (76 : ℝ) + 2 + C := by
  let T := ⌊(1 - 2 / (q : ℝ)) * B⌋₊
  let small : ℕ → ℝ := fun m => if (m:ℝ) ≤ 9 * (B:ℝ) / (8*q) then (m:ℝ) / B else 0
  have hq' : (19 : ℝ) ≤ q := by exact_mod_cast hq
  have hp : 0 < (q : ℝ) := by linarith
  have hs : clippedLoss B q ≤
      (∑ m ∈ scales B, small m) + ((scales B \ scales T).card : ℝ) * (4 / (5 * (q : ℝ))) := by
    refine (Finset.sum_le_sum (s := scales B) (fun m hm => strong_support_point hB hq hm)).trans_eq ?_
    rw [Finset.sum_add_distrib]
    congr 1
    · have he : (scales B).filter (fun m => m ∉ scales T) = scales B \ scales T := by
        ext m; simp
      have hite : ∀ m : ℕ, (if m ∈ scales T then (0 : ℝ) else 4 / (5*q)) =
          (if m ∉ scales T then (4 : ℝ) / (5*q) else 0) := by
        intro m
        by_cases hm : m ∈ scales T <;> simp [hm]
      change (∑ m ∈ scales B, if m ∈ scales T then (0 : ℝ) else 4 / (5*q)) = _
      simp_rw [hite]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, he]
  have hcut := terminal_cutoff B hq
  have hb : ((scales B \ scales T).card : ℝ) ≤ 2 * B / (q : ℝ) + 1 + C :=
    (hband T hcut.1).trans (add_le_add hcut.2 le_rfl)
  have ha : (∑ m ∈ scales B, small m) * q ≤ (13/20:ℝ) * B / q + 1 :=
    smallWeight_bound hB hq
  have hmul := mul_le_mul_of_nonneg_right hs hp.le
  have hid : ((scales B \ scales T).card : ℝ) * (4 / (5 * (q : ℝ))) * q =
      (4 / 5 : ℝ) * ((scales B \ scales T).card : ℝ) := by field_simp
  rw [add_mul, hid] at hmul
  have hdiv := div_le_div_of_nonneg_left (Nat.cast_nonneg B (α := ℝ)) (by norm_num) hq'
  rw [show (13 / 20 : ℝ) * B / q = (13 / 20 : ℝ) * ((B : ℝ) / q) by ring] at ha
  rw [show 2 * (B : ℝ) / q = 2 * ((B : ℝ) / q) by ring] at hb
  linarith only [hmul, ha, hb, hdiv, hc]

end OddZetaCount.Round50
