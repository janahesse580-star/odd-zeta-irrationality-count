import OddZetaCount.FullGridTransfer

/-!
# Small-scale weight estimate

A linear cutoff reduces the weighted sum to a triangular number.
For a cutoff of 9 B / (8 q), the resulting coefficients are 81/128
for B/q and 9/16 for the constant term.
-/

noncomputable section
set_option autoImplicit false

namespace OddZetaCount.Round50

open Finset

private lemma sum_first_weights (n : ℕ) :
    (∑ m ∈ range (n + 1), (m : ℝ)) = n * ((n : ℝ) + 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- Upper bound for the small scales in any finite selection. -/
theorem smallWeight_linear_bound (S : Finset ℕ) {B q : ℕ}
    (hB : 0 < B) (hq : 0 < q) {a : ℝ} (ha : 0 ≤ a) :
    (∑ m ∈ S, if (m : ℝ) ≤ a * B / q then (m : ℝ) / B else 0) * q ≤
      a ^ 2 / 2 * B / q + a / 2 := by
  let t := a * B / q
  have ht : 0 ≤ t := by unfold t; positivity
  have hsub : S.filter (fun m : ℕ => (m : ℝ) ≤ t) ⊆ range (⌊t⌋₊ + 1) := by
    intro m hm
    exact mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_floor_iff ht).mpr (mem_filter.mp hm).2))
  have hfloor : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le ht
  rw [← sum_filter]
  calc
    _ ≤ (∑ m ∈ range (⌊t⌋₊ + 1), (m : ℝ) / B) * q :=
      mul_le_mul_of_nonneg_right
        (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)) (by positivity)
    _ = ((⌊t⌋₊ : ℝ) * ((⌊t⌋₊ : ℝ) + 1) / 2 / B) * q := by
      rw [← sum_div, sum_first_weights]
    _ ≤ (t * (t + 1) / 2 / B) * q := by gcongr
    _ = a ^ 2 / 2 * B / q + a / 2 := by
      unfold t
      field_simp

/-- The small-scale contribution for the price bound with q at least 19. -/
theorem smallWeight_bound {B q : ℕ} (hB : 0 < B) (hq : 19 ≤ q) :
    (∑ m ∈ scales B, if (m : ℝ) ≤ 9 * (B : ℝ) / (8 * q) then (m : ℝ) / B else 0) * q ≤
      (13 / 20 : ℝ) * B / q + 1 := by
  have heq : 9 * (B : ℝ) / (8 * q) = (9 / 8 : ℝ) * B / q := by ring
  simp_rw [heq]
  refine (smallWeight_linear_bound (scales B) hB (show 0 < q by omega)
    (show (0 : ℝ) ≤ 9 / 8 by norm_num)).trans ?_
  exact add_le_add (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) (by positivity)) (by norm_num)

end OddZetaCount.Round50
