import OddZetaCount.ChebEval

/-!
# The normalized unitriangular Chebyshev transformation
-/
noncomputable section
set_option autoImplicit false
namespace OddZetaCount.FixedSpan

open Finset Matrix

def chebChange (a D : ℕ → ℝ) (p : ℕ) : Matrix (Fin p) (Fin p) ℝ :=
  fun i j => D i / D j * chebCoeff a i j / chebDiag a i

theorem chebChange_lower (a D : ℕ → ℝ) (p : ℕ) : (chebChange a D p).IsLowerTriangular := by
  intro i j h
  change D i / D j * chebCoeff a i j / chebDiag a i = 0
  rw [chebCoeff_upper a (show i.val < j.val from h), mul_zero, zero_div]

theorem chebChange_diag (a D : ℕ → ℝ) {p : ℕ} (i : Fin p)
    (ha : ∀ l ≤ i.val, a l < 1) (hD : D i ≠ 0) :
    chebChange a D p i i = 1 := by
  unfold chebChange
  rw [chebCoeff_diag, div_self hD, one_mul, div_self (chebDiag_pos a _ ha).ne']

theorem chebChange_det (a D : ℕ → ℝ) (p : ℕ)
    (ha : ∀ l < p, a l < 1) (hD : ∀ l < p, D l ≠ 0) :
    (chebChange a D p).det = 1 := by
  rw [det_of_isLowerTriangular _ (chebChange_lower _ _ _)]
  exact prod_eq_one fun i _ => chebChange_diag _ _ _ (fun l hl => ha l (hl.trans_lt i.isLt))
    (hD i i.isLt)

theorem chebChange_bound (a D : ℕ → ℝ) {p : ℕ} (i j : Fin p)
    (ha : ∀ l ≤ i.val, 0 < a l ∧ a l < 1) :
    |chebChange a D p i j| ≤ |D i / D j| * 8 ^ (i.val+1) / chebDiag a i := by
  have hd := chebDiag_pos a _ (fun l hl => (ha l hl).2)
  unfold chebChange
  rw [abs_div, abs_mul, abs_of_pos hd]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (chebCoeff_bound a _ _ (fun l hl => (ha l hl).1)) (abs_nonneg _)) hd.le

theorem chebChange_row (a D : ℕ → ℝ) {p : ℕ} (i : Fin p)
    (ha : ∀ l ≤ i.val, 0 < a l ∧ a l < 1) (hD : ∀ l < p, D l ≠ 0)
    {y : ℝ} (hy : 0 ≤ y) (hy1 : y ≤ 1) :
    |∑ j : Fin p, chebChange a D p i j * (D j * squarePrefix a (j.val+1) y)| ≤
      2 * |D i| / chebDiag a i := by
  have he :
      (∑ j : Fin p, chebChange a D p i j * (D j * squarePrefix a (j.val+1) y)) =
      D i / chebDiag a i * (∑ j ∈ range p, chebCoeff a i j * squarePrefix a (j+1) y) := by
    rw [← Fin.sum_univ_eq_sum_range, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    unfold chebChange
    have hj := hD j j.isLt
    field_simp
  have hd := chebDiag_pos a _ (fun l hl => (ha l hl).2)
  rw [he, abs_mul]
  refine (mul_le_mul_of_nonneg_left (chebCoeff_sum_bound a i.isLt ha hy hy1)
    (abs_nonneg _)).trans_eq ?_
  rw [abs_div, abs_of_pos hd]
  ring

end OddZetaCount.FixedSpan
