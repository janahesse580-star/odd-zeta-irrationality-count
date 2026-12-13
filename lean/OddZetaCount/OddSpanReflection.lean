import OddZetaCount.Integerization

/-!
# Reflection for odd length with an antisymmetric numerator

The shift from n to n+1 reverses the two signs in the Laurent formula.
The proof works at the level of the truncated local expansion itself,
so it does not require a degree assumption on the numerator.
-/

noncomputable section
set_option autoImplicit false
namespace OddZetaCount.FixedSpan
open Finset Polynomial

-- Coefficient calculations from Integerization, localized to this module.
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

private lemma coeff_modByMonic_X_pow_eq (f : ℚ[X]) (s m : ℕ) :
    (f %ₘ Polynomial.X ^ s).coeff m = if m < s then f.coeff m else 0 := by
  by_cases hm : m < s
  · simp only [hm, ↓reduceIte]
    have hdiv := Polynomial.modByMonic_add_div f (Polynomial.X ^ s)
    have h1 := congr_arg (fun p : ℚ[X] => p.coeff m) hdiv
    rw [Polynomial.coeff_add] at h1
    have h2 : (Polynomial.X ^ s * (f /ₘ Polynomial.X ^ s)).coeff m = 0 := by
      rw [Polynomial.coeff_X_pow_mul']
      simp [show ¬ s ≤ m by omega]
    rw [h2, add_zero] at h1
    exact h1
  · simp only [hm, ↓reduceIte]
    have hdeg : (f %ₘ Polynomial.X ^ s).degree < (Polynomial.X ^ s : ℚ[X]).degree :=
      Polynomial.degree_modByMonic_lt f (Polynomial.monic_X_pow s)
    rw [Polynomial.degree_X_pow] at hdeg
    exact Polynomial.coeff_eq_zero_of_degree_lt
      (hdeg.trans_le (WithBot.coe_le_coe.mpr (not_lt.mp hm)))

private lemma trunc_reflection (f : ℚ[X]) (s : ℕ) :
    (f %ₘ X ^ s).comp (-X) = f.comp (-X) %ₘ X ^ s := by
  ext m
  rw [coeff_comp_neg_X_eq, coeff_modByMonic_X_pow_eq, coeff_modByMonic_X_pow_eq,
    coeff_comp_neg_X_eq]
  split <;> simp

private lemma geom_reflection (s : ℕ) (d : ℤ) :
    (geomInvMod s d).comp (-X) = geomInvMod s (-d) := by
  unfold geomInvMod
  rw [Polynomial.sum_comp]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [mul_comp, C_comp, pow_comp, X_comp, neg_pow (X : ℚ[X]) m,
    show (-1 : ℚ[X]) ^ m = C ((-1 : ℚ) ^ m) by simp,
    ← mul_assoc, ← C_mul, Int.cast_neg, neg_pow (d : ℚ) m]
  have hinv : ((-1 : ℚ) ^ m)⁻¹ = (-1 : ℚ) ^ m := by rw [← inv_pow, inv_neg, inv_one]
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv, hinv]
  ring

theorem poleRegularMod_reflection {n s k : ℕ} (hn : Odd n) (hs : Odd s)
    (hk : k ≤ n) :
    (poleRegularMod n s k).comp (-X) = -poleRegularMod n s (n-k) := by
  have hprod : ∏ h ∈ (range (n+1)).erase k, (geomInvMod s ((h : ℤ) - k)).comp (-X) =
      ∏ h ∈ (range (n+1)).erase (n-k), geomInvMod s ((h : ℤ) - (↑(n-k) : ℤ)) := by
    apply Finset.prod_bij (fun h _ => n-h)
    · intro h hh
      simp only [Finset.mem_erase, Finset.mem_range] at hh ⊢
      omega
    · intro h1 hh1 h2 hh2 heq
      simp only [Finset.mem_erase, Finset.mem_range] at hh1 hh2
      omega
    · intro h hh
      simp only [Finset.mem_erase, Finset.mem_range] at hh
      exact ⟨n - h, Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩, by omega⟩
    · intro h hh
      simp only [Finset.mem_erase, Finset.mem_range] at hh
      rw [geom_reflection]
      congr 1
      omega
  have hsign : (-1 : ℤ) ^ k = -((-1 : ℤ) ^ (n-k)) := by
    have h1 : (-1 : ℤ) ^ k * (-1 : ℤ) ^ (n-k) = -1 := by
      rw [← pow_add, Nat.add_sub_of_le hk, hn.neg_one_pow]
    have h2 : (-1 : ℤ) ^ (n-k) * (-1 : ℤ) ^ (n-k) = 1 := by rw [← mul_pow]; norm_num
    calc
      _ = (-1 : ℤ) ^ k * ((-1) ^ (n-k) * (-1) ^ (n-k)) := by rw [h2, mul_one]
      _ = _ := by rw [← mul_assoc, h1, neg_one_mul]
  unfold poleRegularMod
  rw [trunc_reflection, pow_comp, mul_comp, C_comp, Polynomial.prod_comp, hprod, hsign, Nat.choose_symm hk,
    neg_mul, Int.cast_neg, C_neg, neg_mul, hs.neg_pow, neg_modByMonic]

theorem pfCoeff_reflection_oddSpan {n s : ℕ} (hn : Odd n) (hs : Odd s) {N : ℚ[X]}
    (hNsym : N.comp (C (-(n : ℚ)) - X) = -N)
    {k i : ℕ} (hk : k ≤ n) (hi : i ∈ Icc 1 s) :
    pfCoeff n s N (n-k) i = -((-1 : ℚ) ^ i) * pfCoeff n s N k i := by
  have hnum : (N.comp (X - C (k : ℚ))).comp (-X) =
      -N.comp (X - C ((n-k : ℕ) : ℚ)) := by
    rw [← neg_comp, ← hNsym, comp_assoc, comp_assoc, sub_comp, X_comp, C_comp,
      sub_comp, X_comp, C_comp, Nat.cast_sub hk, C_sub, C_neg]
    congr 1
    ring
  have hpart : (laurentPart n s N k).comp (-X) = laurentPart n s N (n-k) := by
    unfold laurentPart
    rw [trunc_reflection, mul_comp, poleRegularMod_reflection hn hs hk, hnum, neg_mul_neg]
  have hsign : (-1 : ℚ) ^ (s-i) = -((-1 : ℚ) ^ i) := by
    have h1 : (-1 : ℚ) ^ (s-i) * (-1 : ℚ) ^ i = -1 := by
      rw [← pow_add, Nat.sub_add_cancel (mem_Icc.mp hi).2, hs.neg_one_pow]
    have h2 : (-1 : ℚ) ^ i * (-1 : ℚ) ^ i = 1 := by rw [← mul_pow]; norm_num
    calc
      _ = (-1 : ℚ) ^ (s-i) * ((-1) ^ i * (-1) ^ i) := by rw [h2, mul_one]
      _ = _ := by rw [← mul_assoc, h1, neg_one_mul]
  unfold pfCoeff
  rw [← hpart, coeff_comp_neg_X_eq, hsign]

/-- For every even `i ∈ [1, s]`, the sum `∑_{k=0}^n a_{i,k} = 0`. -/
theorem pfCoeff_even_sum_zero_oddSpan {n s : ℕ} (hn : Odd n) (hs : Odd s) {N : ℚ[X]}
    (hNsym : N.comp (Polynomial.C (-(n : ℚ)) - Polynomial.X) = -N)
    {i : ℕ} (hi : i ∈ Finset.Icc 1 s) (hieven : Even i) :
    ∑ k ∈ Finset.range (n + 1), pfCoeff n s N k i = 0 := by
  have hrefl : ∑ k ∈ Finset.range (n + 1), pfCoeff n s N k i =
      ∑ k ∈ Finset.range (n + 1), pfCoeff n s N (n - k) i := by
    symm
    apply Finset.sum_bij (fun k _ => n - k)
    · intro k hk; simp only [Finset.mem_range] at hk ⊢; omega
    · intro k1 hk1 k2 hk2 heq; simp only [Finset.mem_range] at hk1 hk2; omega
    · intro k hk; simp only [Finset.mem_range] at hk
      exact ⟨n - k, Finset.mem_range.mpr (by omega), by omega⟩
    · intro k _; rfl
  have hneg : ∑ k ∈ Finset.range (n + 1), pfCoeff n s N (n - k) i =
      -(∑ k ∈ Finset.range (n + 1), pfCoeff n s N k i) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    have hkle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [pfCoeff_reflection_oddSpan hn hs hNsym hkle hi, hieven.neg_one_pow]
    ring
  linarith


end OddZetaCount.FixedSpan

#print axioms OddZetaCount.FixedSpan.pfCoeff_even_sum_zero_oddSpan
