import OddZetaCount.DirectedEuler

/-!
# A rational lower bound for ζ(3) in the eight-prime coefficient

The corrected finite sums increase to ζ(3). The correction is chosen so
the one-step difference has a positive polynomial numerator for n ≥ 256.
Only the first 256 summands are evaluated, with integer division rounded
down at scale 10^21.
-/

noncomputable section
set_option autoImplicit false

namespace OddZetaCount

open Finset Filter

private def zeta3Tail50 (x : ℝ) : ℝ :=
  1 / (2 * x * (x + 1)) - 1 / (4 * x ^ 2 * (x + 1) ^ 2) +
    8333 / (50000 * x ^ 3 * (x + 1) ^ 3)

set_option maxHeartbeats 800000 in
private lemma zeta3Tail50_step (x : ℝ) (hx : 256 ≤ x) :
    zeta3Tail50 x ≤ 1 / (x + 1) ^ 3 + zeta3Tail50 (x + 1) := by
  have hx0 : 0 < x := by linarith
  have hnum : 0 ≤ (x + 1) ^ 2 - 33333 := by
    nlinarith [sq_nonneg (x - 256)]
  have heq : 1 / (x + 1) ^ 3 + zeta3Tail50 (x + 1) - zeta3Tail50 x =
      ((x + 1) ^ 2 - 33333) / (25000 * x ^ 3 * (x + 1) ^ 3 * (x + 2) ^ 3) := by
    unfold zeta3Tail50
    rw [show x + 1 + 1 = x + 2 by ring]
    field_simp
    ring
  apply sub_nonneg.mp
  rw [heq]
  exact div_nonneg hnum (by positivity)

private lemma zeta3Tail50_upper (x : ℝ) (hx : 256 ≤ x) :
    zeta3Tail50 x ≤ 1 / (2 * x ^ 2) := by
  have hx0 : 0 < x := by linarith
  unfold zeta3Tail50
  have hcorr : 8333 / (50000 * x ^ 3 * (x + 1) ^ 3) ≤
      1 / (4 * x ^ 2 * (x + 1) ^ 2) := by
    field_simp
    nlinarith [sq_nonneg x]
  have hmain : 1 / (2 * x * (x + 1)) ≤ 1 / (2 * x ^ 2) :=
    one_div_le_one_div_of_le (by positivity) (by nlinarith)
  linarith

private def zeta3Approx50 (n : ℕ) : ℝ :=
  (∑ k ∈ range n, 1 / ((k : ℝ) + 1) ^ 3) + zeta3Tail50 n

private lemma zeta3Approx50_le (N : ℕ) (hN : 256 ≤ N) :
    zeta3Approx50 N ≤ zetaNat 3 := by
  have hmono : ∀ n : ℕ, N ≤ n → zeta3Approx50 N ≤ zeta3Approx50 n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact le_rfl
    | succ n hn ih =>
      refine ih.trans ?_
      unfold zeta3Approx50
      rw [sum_range_succ, add_assoc, Nat.cast_succ]
      refine add_le_add le_rfl ?_
      exact zeta3Tail50_step n (by exact_mod_cast hN.trans hn)
  have hzero : Tendsto (fun n : ℕ => 1 / (2 * (n : ℝ) ^ 2)) atTop (nhds 0) := by
    refine tendsto_const_nhds.div_atTop ?_
    exact Tendsto.const_mul_atTop two_pos
      ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop)
  have hlim : Tendsto (fun n : ℕ => zetaNat 3 + 1 / (2 * (n : ℝ) ^ 2))
      atTop (nhds (zetaNat 3)) := by
    have hc : Tendsto (fun _ : ℕ => zetaNat 3) atTop (nhds (zetaNat 3)) := tendsto_const_nhds
    simpa using hc.add hzero
  apply le_of_tendsto_of_tendsto tendsto_const_nhds hlim
  filter_upwards [eventually_ge_atTop N] with n hn
  refine (hmono n hn).trans ?_
  unfold zeta3Approx50
  apply add_le_add
  · refine le_trans ?_ (zetaNat_three_bounds n (by omega)).1
    exact le_add_of_nonneg_right (by positivity)
  · exact zeta3Tail50_upper n (by exact_mod_cast hN.trans hn)

private lemma zeta3Tree50_le (S : ℕ) (hS : 0 < S) :
    (zeta3Tree S 8 0 256 : ℝ) / S + zeta3Tail50 256 ≤ zetaNat 3 := by
  have hSR : (0 : ℝ) < S := Nat.cast_pos.mpr hS
  refine le_trans ?_ (zeta3Approx50_le 256 le_rfl)
  unfold zeta3Approx50
  rw [zeta3Tree_eq_sum S 8 0 256 (by norm_num), zero_add, Nat.Ico_zero_eq_range,
      Nat.cast_sum, Finset.sum_div]
  apply add_le_add
  · refine sum_le_sum (fun k _ => ?_)
    rw [div_le_div_iff₀ hSR (by positivity), one_mul]
    have hcast : (((S / (k + 1) ^ 3) * (k + 1) ^ 3 : ℕ) : ℝ) ≤ (S : ℝ) :=
      by exact_mod_cast Nat.div_mul_le_self S ((k + 1) ^ 3)
    push_cast at hcast
    exact hcast
  · norm_num

/-- The 256-term lower certificate for ζ(3), to 19 decimal places. -/
theorem zetaNat_three_round50_sharp :
    (12020569031595942852 / 10000000000000000000 : ℝ) ≤ zetaNat 3 := by
  have htree : zeta3Tree 1000000000000000000000 8 0 256 = 1202049303509178058119 := by
    decide
  have h := zeta3Tree50_le 1000000000000000000000 (by norm_num)
  rw [htree] at h
  refine le_trans ?_ h
  norm_num [zeta3Tail50]

/-- A convenient weakening for directed rational arithmetic. -/
theorem zetaNat_three_round50 :
    (1202056903159592 / 1000000000000000 : ℝ) ≤ zetaNat 3 := by
  refine le_trans ?_ zetaNat_three_round50_sharp
  norm_num

end OddZetaCount
