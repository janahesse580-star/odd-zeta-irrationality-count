import OddZetaCount.Nonvanishing

/-! # Independence and parity of the even binomial-block basis -/

noncomputable section
set_option autoImplicit false
namespace OddZetaCount.FixedSpan
open Polynomial

-- As in the Taylor calculation in Integerization.
private lemma coeff_comp_neg_X_eq (f : ℚ[X]) (m : ℕ) :
    (f.comp (-Polynomial.X)).coeff m = (-1 : ℚ) ^ m * f.coeff m := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.add_comp, Polynomial.coeff_add, Polynomial.coeff_add, hp, hq, mul_add]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
        Polynomial.pow_comp, Polynomial.X_comp, neg_pow,
        show (-1 : ℚ[X]) ^ n = Polynomial.C ((-1 : ℚ) ^ n) by simp,
        ← mul_assoc, ← Polynomial.C_mul, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X_pow]
    split_ifs with h
    · subst h; ring
    · ring

lemma basisE_degree_le {n : ℕ} (hn : 0 < n) (j : ℕ) : (basisE n j).natDegree ≤ j := by
  unfold basisE
  refine (natDegree_add_le _ _).trans ?_
  rw [natDegree_comp, natDegree_neg, natDegree_X, mul_one, natDegree_basisV hn, max_self]

lemma basisE_coeff_odd (n j : ℕ) {i : ℕ} (hi : Odd i) : (basisE n j).coeff i = 0 := by
  rw [basisE, coeff_add, coeff_comp_neg_X_eq, hi.neg_one_pow, neg_one_mul, add_neg_cancel]

lemma basisE_top {n : ℕ} (hn : 0 < n) (j : ℕ) : (basisE n (2*j)).coeff (2*j) ≠ 0 := by
  have hv : basisV n (2*j) ≠ 0 := by
    by_cases hj : j = 0
    · simp [hj, basisV, hn.ne', choosePolyQ, fallingPolyQ]
    · intro hz
      have hd := natDegree_basisV hn (2*j)
      rw [hz, natDegree_zero] at hd
      omega
  have hc := leadingCoeff_ne_zero.mpr hv
  rw [leadingCoeff, natDegree_basisV hn] at hc
  have he : Even (2*j) := ⟨j, by omega⟩
  rw [basisE, coeff_add, coeff_comp_neg_X_eq, he.neg_one_pow, one_mul, ← two_mul]
  exact mul_ne_zero (by norm_num) hc

lemma basisE_degree_even {n : ℕ} (hn : 0 < n) (j : ℕ) :
    (basisE n (2*j)).natDegree = 2*j := by
  refine le_antisymm (basisE_degree_le hn _) (le_of_not_gt fun h => ?_)
  exact basisE_top hn j (coeff_eq_zero_of_natDegree_lt h)

lemma basisE_coefficients_zero {n D : ℕ} (hn : 0 < n) (c : Fin (D+1) → ℚ)
    (hc : ∑ i, C (c i) * basisE n (2*i.val) = 0) : ∀ i, c i = 0 := by
  by_contra! hne
  let A := Finset.univ.filter (fun i => c i ≠ 0)
  have ha : A.Nonempty := by simpa [A, Finset.Nonempty] using hne
  let j := A.max' ha
  have hj : c j ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem A ha)).2
  have h := congrArg (fun p : ℚ[X] => p.coeff (2*j.val)) hc
  rw [Polynomial.finsetSum_coeff, coeff_zero, Finset.sum_eq_single j] at h
  · rw [coeff_C_mul] at h
    exact (mul_ne_zero hj (basisE_top hn j.val)) h
  · intro i _ hij
    rw [coeff_C_mul]
    by_cases hi : c i = 0
    · rw [hi, zero_mul]
    · have him : i ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
      have hlt : i < j := lt_of_le_of_ne (Finset.le_max' A i him) hij
      rw [coeff_eq_zero_of_natDegree_lt ((basisE_degree_le hn _).trans_lt (by omega)), mul_zero]
  · intro h
    exact (h (Finset.mem_univ _)).elim

end OddZetaCount.FixedSpan

#print axioms OddZetaCount.FixedSpan.basisE_degree_even
#print axioms OddZetaCount.FixedSpan.basisE_coefficients_zero
