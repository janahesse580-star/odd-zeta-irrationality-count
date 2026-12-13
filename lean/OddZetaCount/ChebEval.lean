import OddZetaCount.ChebCoeffs

/-!
# Exact evaluation of the triangular Chebyshev expansion

The expansion is first proved for any sequence F with
F_j = (u_j² - t²) F_(j+1). In the Cayley coordinate t of a point
on the circle these F are the real prefixes, and the even part is
the half-sum of the Blaschke product and its inverse.
-/

noncomputable section
set_option autoImplicit false
namespace OddZetaCount.FixedSpan

open Finset

private lemma reduceEven_sum (u : ℕ → ℝ) (n b : ℕ) (c d : ℝ)
    (t : ℂ) (F : ℕ → ℂ) (p : ℕ) (h : n+b ≤ p)
    (hf : ∀ j < n+b, F j = ((u j : ℂ) ^ 2 - t ^ 2) * F (j+1)) :
    (∑ k ∈ range (p+1), (reduceEven u n b c d k : ℂ) * F k) =
    (((c + d * t) * (∏ l ∈ range n, ((u l : ℂ) + t) ^ 2) +
      (c - d * t) * (∏ l ∈ range n, ((u l : ℂ) - t) ^ 2)) / 2) * F (n+b) := by
  induction n generalizing b c d with
  | zero =>
    rw [sum_eq_single_of_mem b (mem_range.mpr (by omega))]
    · simp only [reduceEven, ite_true, Nat.zero_add, range_zero, prod_empty]
      ring
    · intro k _ hk
      simp [reduceEven, hk]
  | succ n ih =>
    simp only [reduceEven, Complex.ofReal_sub, sub_mul, sum_sub_distrib]
    rw [ih _ _ _ (by omega) (fun j hj => hf j (by omega)),
      ih _ _ _ (by omega) (fun j hj => hf j (by omega)),
      hf (n+b) (by omega), prod_range_succ, prod_range_succ,
      show n+1+b = n+b+1 by omega, show n+(b+1) = n+b+1 by omega]
    push_cast
    ring

def cayleyT (z : ℂ) : ℂ := (z-1)/(z+1)

lemma cayleyT_inv {z : ℂ} (hz : z ≠ 0) : cayleyT z⁻¹ = -cayleyT z := by
  unfold cayleyT
  have h1 : z⁻¹ - 1 = (1-z)/z := by field_simp
  have h2 : z⁻¹ + 1 = (z+1)/z := by field_simp; ring
  rw [h1, h2, div_div_div_cancel_right₀ hz]
  ring

lemma cayleyT_sq {z : ℂ} (hz : z ≠ 0) (hy : yOfZ z ≠ 0) :
    (1 - cayleyT z ^ 2) * yOfZ z = 1 := by
  have h : z + 1 ≠ 0 := by
    intro he
    apply hy
    rw [eq_neg_of_add_eq_zero_left he, yOfZ_neg_one]
  unfold cayleyT yOfZ
  field_simp
  ring

private lemma cayley_factor {a : ℝ} (ha : a < 1)
    {z : ℂ} (hz : z ≠ 0) {y : ℝ} (hy : y ≠ 0) (he : yOfZ z = y)
    (hd : 1 - a * y ≠ 0) :
    (z - (poleR a : ℂ)) / (1 - (poleR a : ℂ)*z) =
     ((poleU a : ℂ) + cayleyT z)^2 * ((y/(1-a*y) : ℝ) : ℂ) := by
  have ht := cayleyT_sq hz (by rw [he]; exact_mod_cast hy)
  rw [he] at ht
  have hv : ((poleU a : ℂ) ^ 2 - cayleyT z^2) * (y:ℂ) = 1 - (a:ℂ)*y := by
    have hu := congrArg Complex.ofReal (poleU_sq ha.le)
    push_cast at hu
    rw [hu]
    linear_combination ht
  have hd' : (1:ℂ) - a*y ≠ 0 := by exact_mod_cast hd
  have hden := left_ne_zero_of_mul (show ((poleU a : ℂ) ^ 2 - cayleyT z^2) * (y:ℂ) ≠ 0 by rw [hv]; exact hd')
  have hfac : (poleU a : ℂ) - cayleyT z ≠ 0 := by
    intro heq
    apply hden
    rw [sub_eq_zero.mp heq, sub_self]
  have hplus : z+1 ≠ 0 := by
    intro heq
    rw [eq_neg_of_add_eq_zero_left heq, yOfZ_neg_one] at he
    exact hy (by exact_mod_cast he.symm)
  have hu : (1:ℂ) + poleU a ≠ 0 := by
    exact_mod_cast (show 1 + poleU a ≠ 0 by linarith [poleU_pos ha])
  have lhs :
      (z - (poleR a : ℂ)) / (1 - (poleR a : ℂ)*z) =
      ((poleU a : ℂ) + cayleyT z) / ((poleU a : ℂ) - cayleyT z) := by
    have hn : z - (poleR a : ℂ) =
        ((poleU a : ℂ) + cayleyT z) * ((z+1)/(1+(poleU a : ℂ))) := by
      unfold poleR cayleyT
      push_cast
      field_simp
      ring
    have hd0 : 1 - (poleR a : ℂ)*z =
        ((poleU a : ℂ) - cayleyT z) * ((z+1)/(1+(poleU a : ℂ))) := by
      unfold poleR cayleyT
      push_cast
      field_simp
      ring
    rw [hn, hd0, mul_div_mul_right _ _ (div_ne_zero hplus hu)]
  rw [lhs]
  push_cast
  rw [← hv, ← mul_div_assoc, mul_div_mul_right _ _ (by exact_mod_cast hy : (y:ℂ) ≠ 0)]
  field_simp
  ring

private lemma den_pos {a y : ℝ} (ha : 0 < a) (ha' : a < 1) (hy1 : y ≤ 1) :
    0 < 1 - a * y :=
  sub_pos.mpr ((mul_le_of_le_one_right ha.le hy1).trans_lt ha')

private lemma blaschke_eq_prefix (a : ℕ → ℝ) (n : ℕ)
    (ha : ∀ l < n, 0 < a l ∧ a l < 1)
    {z : ℂ} (hz : z ≠ 0) {y : ℝ} (hy : y ≠ 0) (hy1 : y ≤ 1) (he : yOfZ z = y) :
    blaschkeB (poleR ∘ a) n z =
     (∏ l ∈ range n, ((poleU (a l) : ℂ) + cayleyT z)^2) * (squarePrefix a n y : ℂ) := by
  unfold blaschkeB squarePrefix
  rw [Complex.ofReal_prod, ← prod_mul_distrib]
  refine prod_congr rfl fun l hl => ?_
  obtain ⟨h,h'⟩ := ha l (mem_range.mp hl)
  exact cayley_factor h' hz hy he (den_pos h h' hy1).ne'

private lemma prefix_pred (a : ℕ → ℝ) (j : ℕ)
    (ha : 0 < a j ∧ a j < 1)
    {z : ℂ} (hz : z ≠ 0) {y : ℝ} (hy : y ≠ 0) (hy1 : y ≤ 1) (he : yOfZ z = y) :
    (squarePrefix a j y : ℂ) =
      ((poleU (a j) : ℂ)^2 - cayleyT z^2) * (squarePrefix a (j+1) y : ℂ) := by
  have ht := cayleyT_sq hz (by rw [he]; exact_mod_cast hy)
  rw [he] at ht
  have hu := congrArg Complex.ofReal (poleU_sq ha.2.le)
  push_cast at hu
  have hd : (1:ℂ) - a j*y ≠ 0 := by exact_mod_cast (den_pos ha.1 ha.2 hy1).ne'
  have hs : squarePrefix a (j+1) y = squarePrefix a j y * (y / (1-a j*y)) :=
    prod_range_succ _ _
  rw [hs, hu]
  push_cast
  field_simp
  linear_combination -(squarePrefix a j y : ℂ) * ht

theorem chebCoeff_eval (a : ℕ → ℝ) {p i : ℕ} (hi : i < p)
    (ha : ∀ l ≤ i, 0 < a l ∧ a l < 1)
    {z : ℂ} (hz : z ≠ 0) {y : ℝ} (hy : y ≠ 0) (hy1 : y ≤ 1) (he : yOfZ z = y) :
    ((∑ j ∈ range p, chebCoeff a i j * squarePrefix a (j+1) y : ℝ) : ℂ) =
      ratChebC (poleR ∘ a) (i+1) z := by
  have ha' : ∀ l < i+1, 0 < a l ∧ a l < 1 := fun l hl => ha l (by omega)
  have h := reduceEven_sum (poleU ∘ a) (i+1) 0 1 0 (cayleyT z)
    (fun k => (squarePrefix a k y : ℂ)) p (by omega)
    (fun j hj => prefix_pred a j (ha' j hj) hz hy hy1 he)
  rw [sum_range_succ', reduceEven_zero] at h
  have h0 : squarePrefix a 0 y = 1 := by simp [squarePrefix]
  simp only [h0, Function.comp_apply, Complex.ofReal_one, Complex.ofReal_zero,
    zero_mul, add_zero, sub_zero, one_mul, mul_one] at h
  unfold ratChebC
  rw [← blaschkeB_inv _ _ hz, blaschke_eq_prefix a _ ha' hz hy hy1 he,
    blaschke_eq_prefix a _ ha' (inv_ne_zero hz) hy hy1 (by rw [yOfZ_inv]; exact he),
    cayleyT_inv hz]
  simp only [← sub_eq_add_neg]
  unfold chebCoeff
  push_cast at h ⊢
  linear_combination h

theorem chebCoeff_sum_bound (a : ℕ → ℝ) {p i : ℕ} (hi : i < p)
    (ha : ∀ l ≤ i, 0 < a l ∧ a l < 1) {y : ℝ} (hy : 0 ≤ y) (hy1 : y ≤ 1) :
    |∑ j ∈ range p, chebCoeff a i j * squarePrefix a (j+1) y| ≤ 2 := by
  rcases hy.eq_or_lt with h | h
  · subst y
    simp [squarePrefix]
  obtain ⟨z,hz,he⟩ := exists_unitCircle_yOfZ h.le hy1
  have hz' : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; norm_num)
  rw [← Real.norm_eq_abs, ← Complex.norm_real, chebCoeff_eval a hi ha hz' h.ne' hy1 he]
  refine norm_ratChebC_le_two (fun l hl => ?_) hz
  obtain ⟨h0,h1⟩ := ha l (by omega)
  rw [Function.comp_apply, abs_of_pos (poleR_pos h0 h1)]
  exact poleR_lt_one h1

end OddZetaCount.FixedSpan
