import OddZetaCount.BinomialKernel
import OddZetaCount.HurwitzGrid
import OddZetaCount.Statement
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic

/-!
# Integerization of Linear Forms (`paper.tex` Lemma 1)

Proves the complete Lemma 1 (Integerization) of `paper.tex` Section 2:
1. `IsDnIntegral n f`: `d_n^m * [X^m] f ∈ ℤ` for all `m`, closed under `+`, `-`, `*`, `^`,
   `f(-X)`, `f %ₘ X^s`, `(1 + X / d)⁻¹ mod X^s` (`0 < |d| ≤ n`), and Taylor shifts of
   `choosePolyQ r`, `basisV n j`, and `basisE n j` at every integer point (`r ≤ n`).
2. Algebraic partial fractions `pfCoeff n s N k i` of `(n!)^s N(t) / (t)_{n+1}^s` over `ℚ[X]`,
   satisfying `pfCoeff_dn_integral`, `partialFrac_poly_eq`, `partialFrac_eval_rat`,
   `partialFrac_eval_real`, `pfCoeff_residue_sum_zero`, `pfCoeff_reflection_sym`, and
   `pfCoeff_even_sum_zero`.
3. Series evaluation `hasSum_orbit_partialFrac`: exact decomposition of
   `∑' ν, R_n(ν + θ) N(ν + θ)` into Hurwitz zeta values `ζ(i, θ)` (`2 ≤ i ≤ s`) minus the finite
   rational head `∑_{k=0}^n ∑_{l=0}^{k-1} ∑_{i=1}^s a_{i,k} / (l + θ)^i`.
4. Ultrametric finite-head clearing `finiteHead_dn_integral`: under the central zero condition
   `N(-k + l + θ) = 0` for `θ ∈ (0, 1)`, `d_n^s * ∑_i a_{i,k} / (l + θ)^i ∈ ℤ`.
5. `integerization_lemma`: existence of a positive integer `A_s` independent of `n, Bset, P, j`
   such that `A_s * d_n^s * L(V_j) ∈ ℤ` whenever `D + j + 2 ≤ (n + 1) * s`.
-/

noncomputable section
set_option autoImplicit false

namespace OddZetaCount

open Finset BigOperators Polynomial Filter

private lemma degree_C_mul_le_self (c : ℚ) (p : ℚ[X]) : (Polynomial.C c * p).degree ≤ p.degree := by
  by_cases hc : c = 0
  · simp [hc]
  · rw [Polynomial.degree_C_mul hc]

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

/-! ## Part 1: `d_n`-scaled formal power series integrality -/

/-- A polynomial `f ∈ ℚ[X]` is `d_n`-integral if `d_n^m * f.coeff m ∈ ℤ` for every `m`. -/
def IsDnIntegral (n : ℕ) (f : ℚ[X]) : Prop :=
  ∀ m : ℕ, ∃ c : ℤ, (lcmUpTo n : ℚ) ^ m * f.coeff m = (c : ℚ)

lemma isDnIntegral_zero (n : ℕ) : IsDnIntegral n 0 := by
  intro m; exact ⟨0, by simp⟩

lemma isDnIntegral_C_int (n : ℕ) (z : ℤ) : IsDnIntegral n (Polynomial.C (z : ℚ)) := by
  intro m
  rcases m with _ | m
  · exact ⟨z, by simp⟩
  · exact ⟨0, by rw [Polynomial.coeff_C_succ, mul_zero]; simp⟩

lemma isDnIntegral_add {n : ℕ} {f g : ℚ[X]} (hf : IsDnIntegral n f) (hg : IsDnIntegral n g) :
    IsDnIntegral n (f + g) := by
  intro m
  rcases hf m with ⟨cf, hcf⟩
  rcases hg m with ⟨cg, hcg⟩
  refine ⟨cf + cg, ?_⟩
  rw [Polynomial.coeff_add, mul_add, hcf, hcg]
  push_cast
  ring

lemma isDnIntegral_neg {n : ℕ} {f : ℚ[X]} (hf : IsDnIntegral n f) :
    IsDnIntegral n (-f) := by
  intro m
  rcases hf m with ⟨cf, hcf⟩
  refine ⟨-cf, ?_⟩
  rw [Polynomial.coeff_neg, mul_neg, hcf]
  push_cast
  ring

lemma isDnIntegral_mul {n : ℕ} {f g : ℚ[X]} (hf : IsDnIntegral n f) (hg : IsDnIntegral n g) :
    IsDnIntegral n (f * g) := by
  intro m
  choose cf hcf using hf
  choose cg hcg using hg
  refine ⟨∑ p ∈ Finset.antidiagonal m, cf p.1 * cg p.2, ?_⟩
  rw [Polynomial.coeff_mul, Finset.mul_sum]
  push_cast
  apply Finset.sum_congr rfl
  intro p hp
  rw [Finset.mem_antidiagonal] at hp
  rw [← hp, pow_add]
  calc
    (lcmUpTo n : ℚ) ^ p.1 * (lcmUpTo n : ℚ) ^ p.2 * (f.coeff p.1 * g.coeff p.2)
      = ((lcmUpTo n : ℚ) ^ p.1 * f.coeff p.1) * ((lcmUpTo n : ℚ) ^ p.2 * g.coeff p.2) := by ring
    _ = (cf p.1 : ℚ) * (cg p.2 : ℚ) := by rw [hcf, hcg]

lemma isDnIntegral_smul_int {n : ℕ} (z : ℤ) {f : ℚ[X]} (hf : IsDnIntegral n f) :
    IsDnIntegral n (Polynomial.C (z : ℚ) * f) :=
  isDnIntegral_mul (isDnIntegral_C_int n z) hf

lemma isDnIntegral_pow {n : ℕ} {f : ℚ[X]} (hf : IsDnIntegral n f) (k : ℕ) :
    IsDnIntegral n (f ^ k) := by
  induction k with
  | zero => simpa using isDnIntegral_C_int n 1
  | succ k ih =>
    rw [pow_succ]
    exact isDnIntegral_mul ih hf

lemma isDnIntegral_sum {ι : Type*} {n : ℕ} (s : Finset ι) (f : ι → ℚ[X])
    (hf : ∀ i ∈ s, IsDnIntegral n (f i)) : IsDnIntegral n (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isDnIntegral_zero n
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isDnIntegral_add (hf a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

lemma isDnIntegral_prod {ι : Type*} {n : ℕ} (s : Finset ι) (f : ι → ℚ[X])
    (hf : ∀ i ∈ s, IsDnIntegral n (f i)) : IsDnIntegral n (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isDnIntegral_C_int n 1
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact isDnIntegral_mul (hf a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

lemma isDnIntegral_comp_neg_X {n : ℕ} {f : ℚ[X]} (hf : IsDnIntegral n f) :
    IsDnIntegral n (f.comp (-Polynomial.X)) := by
  intro m
  rcases hf m with ⟨c, hc⟩
  refine ⟨(-1 : ℤ) ^ m * c, ?_⟩
  rw [coeff_comp_neg_X_eq]
  push_cast
  calc
    (lcmUpTo n : ℚ) ^ m * ((-1 : ℚ) ^ m * f.coeff m)
      = (-1 : ℚ) ^ m * ((lcmUpTo n : ℚ) ^ m * f.coeff m) := by ring
    _ = (-1 : ℚ) ^ m * (c : ℚ) := by rw [hc]

lemma isDnIntegral_modByMonic_X_pow {n s : ℕ} {f : ℚ[X]} (hf : IsDnIntegral n f) :
    IsDnIntegral n (f %ₘ Polynomial.X ^ s) := by
  intro m
  rw [coeff_modByMonic_X_pow_eq]
  split_ifs
  · exact hf m
  · exact ⟨0, by simp⟩

/-- Truncated geometric inverse `∑_{m < s} (-1)^m d^(-m) X^m`. -/
def geomInvMod (s : ℕ) (d : ℤ) : ℚ[X] :=
  ∑ m ∈ Finset.range s, Polynomial.C ((-1 : ℚ) ^ m / (d : ℚ) ^ m) * Polynomial.X ^ m

lemma isDnIntegral_geomInvMod {n s : ℕ} {d : ℤ} (hd0 : d ≠ 0) (hdn : d.natAbs ≤ n) :
    IsDnIntegral n (geomInvMod s d) := by
  have hdvdN : d.natAbs ∣ lcmUpTo n :=
    dvd_lcmUpTo (Int.natAbs_pos.mpr hd0) hdn
  have hdvdZ : d ∣ (lcmUpTo n : ℤ) := by
    rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast]
    exact hdvdN
  rcases hdvdZ with ⟨q, hq⟩
  intro m
  unfold geomInvMod
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  by_cases hm : m < s
  · rw [Finset.sum_eq_single m]
    · simp only [↓reduceIte]
      refine ⟨(-1 : ℤ) ^ m * q ^ m, ?_⟩
      have hqQ : (lcmUpTo n : ℚ) = (d : ℚ) * (q : ℚ) := by exact_mod_cast hq
      have hdQ : (d : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hd0
      rw [hqQ, mul_pow]
      push_cast
      field_simp
    · intro b _ hbm; simp [Ne.symm hbm]
    · intro hnot; exact (hnot (Finset.mem_range.mpr hm)).elim
  · rw [Finset.sum_eq_zero]
    · exact ⟨0, by simp⟩
    · intro b hb
      simp only [Finset.mem_range] at hb
      simp [show m ≠ b by omega]

/-- Congruence `(1 + X / d) * geomInvMod s d = 1 - (-X / d)^s`. -/
lemma geomInvMod_mul_eq (s : ℕ) {d : ℤ} (hd0 : d ≠ 0) :
    (1 + Polynomial.C (1 / (d : ℚ)) * Polynomial.X) * geomInvMod s d =
      1 - Polynomial.C ((-1 : ℚ) ^ s / (d : ℚ) ^ s) * Polynomial.X ^ s := by
  have hdQ : (d : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hd0
  ext m
  unfold geomInvMod
  rw [add_mul, one_mul, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_one,
      Polynomial.coeff_C_mul_X_pow, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  have hterm2 : (Polynomial.C (1 / (d : ℚ)) * Polynomial.X *
      ∑ k ∈ Finset.range s, Polynomial.C ((-1 : ℚ) ^ k / (d : ℚ) ^ k) * Polynomial.X ^ k).coeff m =
      if 0 < m ∧ m - 1 < s then (1 / (d : ℚ)) * ((-1 : ℚ) ^ (m - 1) / (d : ℚ) ^ (m - 1)) else 0 := by
    rw [Finset.mul_sum, Polynomial.finsetSum_coeff]
    have hre : ∀ k, (Polynomial.C (1 / (d : ℚ)) * Polynomial.X *
        (Polynomial.C ((-1 : ℚ) ^ k / (d : ℚ) ^ k) * Polynomial.X ^ k)).coeff m =
        if m = k + 1 then (1 / (d : ℚ)) * ((-1 : ℚ) ^ k / (d : ℚ) ^ k) else 0 := by
      intro k
      have heq : Polynomial.C (1 / (d : ℚ)) * Polynomial.X *
          (Polynomial.C ((-1 : ℚ) ^ k / (d : ℚ) ^ k) * Polynomial.X ^ k) =
          Polynomial.C ((1 / (d : ℚ)) * ((-1 : ℚ) ^ k / (d : ℚ) ^ k)) * Polynomial.X ^ (k + 1) := by
        rw [Polynomial.C_mul, pow_succ']; ring
      rw [heq, Polynomial.coeff_C_mul_X_pow]
    simp_rw [hre]
    split_ifs with h
    · rw [Finset.sum_eq_single (m - 1)]
      · simp [Nat.sub_add_cancel h.1]
      · intro b _ hb; simp [show m ≠ b + 1 by omega]
      · intro hnot; exact (hnot (Finset.mem_range.mpr h.2)).elim
    · apply Finset.sum_eq_zero
      intro b hb
      simp only [Finset.mem_range] at hb
      simp [show m ≠ b + 1 by omega]
  rw [hterm2]
  rcases m with _ | m
  · by_cases hs0 : s = 0
    · subst hs0; simp
    · simp only [Nat.lt_irrefl, false_and, ↓reduceIte, add_zero]
      rw [Finset.sum_eq_single 0]
      · simp [Ne.symm hs0]
      · intro b _ hb; simp [Ne.symm hb]
      · intro hnot; exact (hnot (Finset.mem_range.mpr (Nat.pos_of_ne_zero hs0))).elim
  · simp only [Nat.succ_ne_zero, ↓reduceIte, zero_sub, Nat.succ_pos, Nat.add_sub_cancel, true_and]
    by_cases hms : m + 1 < s
    · rw [Finset.sum_eq_single (m + 1)]
      · simp only [show m < s by omega, show ¬ m + 1 = s by omega, ↓reduceIte, neg_zero, pow_succ]
        field_simp
        ring
      · intro b _ hb; simp [Ne.symm hb]
      · intro hnot; exact (hnot (Finset.mem_range.mpr hms)).elim
    · rw [Finset.sum_eq_zero]
      · by_cases heq : m + 1 = s
        · subst heq
          simp only [Nat.lt_succ_self, ↓reduceIte, zero_add, pow_succ]
          field_simp
        · simp [show ¬ m < s by omega, heq]
      · intro b hb
        simp only [Finset.mem_range] at hb
        simp [show m + 1 ≠ b by omega]

/-- Taylor shift of `choosePolyQ r` at any integer `m` is `d_n`-integral whenever `r ≤ n`. -/
theorem isDnIntegral_taylor_choosePolyQ {r n : ℕ} (hrn : r ≤ n) (m : ℤ) :
    IsDnIntegral n ((choosePolyQ r).comp (Polynomial.X + Polynomial.C (m : ℚ))) := by
  have hcomp : (choosePolyQ r).comp (Polynomial.X + Polynomial.C (m : ℚ)) =
      Polynomial.C (1 / (Nat.factorial r : ℚ)) *
        ∏ u ∈ Finset.range r, (Polynomial.X + Polynomial.C ((m - (u : ℤ) : ℤ) : ℚ)) := by
    unfold choosePolyQ fallingPolyQ
    rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.prod_comp]
    congr 1
    apply Finset.prod_congr rfl
    intro u _
    rw [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp]
    push_cast
    rw [Polynomial.C_sub]
    ring
  rw [hcomp]
  have hexp : ∏ u ∈ Finset.range r, (Polynomial.X + Polynomial.C ((m - (u : ℤ) : ℤ) : ℚ)) =
      ∑ S ∈ (Finset.range r).powerset,
        Polynomial.C (∏ u ∈ S, ((m - (u : ℤ) : ℤ) : ℚ)) * Polynomial.X ^ (r - S.card) := by
    rw [Finset.prod_add]
    have hre : ∀ S ∈ (Finset.range r).powerset,
        (∏ _x ∈ S, Polynomial.X) * (∏ u ∈ Finset.range r \ S, Polynomial.C ((m - (u : ℤ) : ℤ) : ℚ)) =
        Polynomial.C (∏ u ∈ Finset.range r \ S, ((m - (u : ℤ) : ℤ) : ℚ)) *
          Polynomial.X ^ (r - (Finset.range r \ S).card) := by
      intro S hS
      rw [Finset.mem_powerset] at hS
      rw [Finset.prod_const, map_prod, mul_comm]
      congr 2
      have hcard := Finset.card_sdiff_add_card_eq_card hS
      rw [Finset.card_range] at hcard
      omega
    rw [Finset.sum_congr rfl hre]
    apply Finset.sum_bij (fun S _ => Finset.range r \ S)
    · intro S _; exact Finset.mem_powerset.mpr Finset.sdiff_subset
    · intro S₁ hS₁ S₂ hS₂ heq
      rw [Finset.mem_powerset] at hS₁ hS₂
      have h1 := congr_arg (fun T => Finset.range r \ T) heq
      simpa [Finset.sdiff_sdiff_eq_self hS₁, Finset.sdiff_sdiff_eq_self hS₂] using h1
    · intro T hT
      rw [Finset.mem_powerset] at hT
      exact ⟨Finset.range r \ T, Finset.mem_powerset.mpr Finset.sdiff_subset,
        Finset.sdiff_sdiff_eq_self hT⟩
    · intro S _; rfl
  rw [hexp, Finset.mul_sum]
  apply isDnIntegral_sum
  intro S hS
  rw [Finset.mem_powerset] at hS
  have hScard_le : S.card ≤ r := by
    simpa [Finset.card_range] using Finset.card_le_card hS
  set h := r - S.card
  have hSh : S.card + h = r := Nat.add_sub_of_le hScard_le
  have hdvd := factorial_dvd_lcm_pow_mul_subset_prod m hrn S hS hSh
  rcases hdvd with ⟨q, hq⟩
  intro k
  rw [← mul_assoc, ← Polynomial.C_mul, Polynomial.coeff_C_mul_X_pow]
  by_cases hkh : k = h
  · subst hkh
    simp only [↓reduceIte]
    refine ⟨q, ?_⟩
    have hqQ : ((lcmUpTo n : ℚ) ^ h) * (∏ u ∈ S, ((m - (u : ℤ) : ℤ) : ℚ)) =
        (Nat.factorial r : ℚ) * (q : ℚ) := by
      have := congr_arg (fun z : ℤ => (z : ℚ)) hq
      simpa [Int.cast_prod, mul_comm] using this
    have hfac : (Nat.factorial r : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
    calc
      (lcmUpTo n : ℚ) ^ h * (1 / (Nat.factorial r : ℚ) * ∏ u ∈ S, ((m - (u : ℤ) : ℤ) : ℚ))
        = ((lcmUpTo n : ℚ) ^ h * ∏ u ∈ S, ((m - (u : ℤ) : ℤ) : ℚ)) / (Nat.factorial r : ℚ) := by ring
      _ = ((Nat.factorial r : ℚ) * (q : ℚ)) / (Nat.factorial r : ℚ) := by rw [hqQ]
      _ = (q : ℚ) := by field_simp
  · simp only [hkh, ↓reduceIte, mul_zero]
    exact ⟨0, by simp⟩

/-- Taylor shift of `basisV n j` at `k + n/2` (for even `n ≥ 2`) is `d_n`-integral. -/
theorem isDnIntegral_taylor_basisV {n : ℕ} (hn : Even n) (hn0 : 0 < n) (j : ℕ) (k : ℤ) :
    IsDnIntegral n ((basisV n j).comp (Polynomial.X + Polynomial.C ((k : ℚ) + (n : ℚ) / 2))) := by
  rcases hn with ⟨m, rfl⟩
  have hne : m + m ≠ 0 := by omega
  unfold basisV
  simp only [hne, ↓reduceIte]
  have hhalf : ((m + m : ℕ) : ℚ) / 2 = (m : ℚ) := by push_cast; ring
  have hshift : (Polynomial.X + Polynomial.C (((m + m : ℕ) : ℚ) / 2)).comp
      (Polynomial.X + Polynomial.C ((k : ℚ) + ((m + m : ℕ) : ℚ) / 2)) =
      Polynomial.X + Polynomial.C (((k + (m + m : ℤ) : ℤ) : ℚ)) := by
    rw [Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp, hhalf]
    push_cast
    rw [Polynomial.C_add, Polynomial.C_add, Polynomial.C_add]
    ring
  rw [Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.comp_assoc, Polynomial.comp_assoc, hshift]
  exact isDnIntegral_mul
    (isDnIntegral_pow (isDnIntegral_taylor_choosePolyQ le_rfl (k + (m + m : ℤ))) _)
    (isDnIntegral_taylor_choosePolyQ (Nat.mod_lt j hn0).le (k + (m + m : ℤ)))

/-- Taylor shift of `(basisV n j).comp (-X)` at `k + n/2` (for even `n ≥ 2`) is `d_n`-integral. -/
theorem isDnIntegral_taylor_basisV_neg {n : ℕ} (hn : Even n) (hn0 : 0 < n) (j : ℕ) (k : ℤ) :
    IsDnIntegral n (((basisV n j).comp (-Polynomial.X)).comp
      (Polynomial.X + Polynomial.C ((k : ℚ) + (n : ℚ) / 2))) := by
  rcases hn with ⟨m, rfl⟩
  have hne : m + m ≠ 0 := by omega
  unfold basisV
  simp only [hne, ↓reduceIte]
  have hhalf : ((m + m : ℕ) : ℚ) / 2 = (m : ℚ) := by push_cast; ring
  have hshift : (Polynomial.X + Polynomial.C (((m + m : ℕ) : ℚ) / 2)).comp
      ((-Polynomial.X).comp (Polynomial.X + Polynomial.C ((k : ℚ) + ((m + m : ℕ) : ℚ) / 2))) =
      (Polynomial.X + Polynomial.C ((-k : ℤ) : ℚ)).comp (-Polynomial.X) := by
    rw [Polynomial.neg_comp, Polynomial.X_comp, Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp,
        Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp, hhalf]
    push_cast
    rw [Polynomial.C_add, Polynomial.C_neg]
    ring
  rw [Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.mul_comp, Polynomial.pow_comp,
      Polynomial.comp_assoc, Polynomial.comp_assoc, Polynomial.comp_assoc, Polynomial.comp_assoc,
      hshift, ← Polynomial.comp_assoc, ← Polynomial.comp_assoc]
  exact isDnIntegral_mul
    (isDnIntegral_pow (isDnIntegral_comp_neg_X (isDnIntegral_taylor_choosePolyQ le_rfl (-k))) _)
    (isDnIntegral_comp_neg_X (isDnIntegral_taylor_choosePolyQ (Nat.mod_lt j hn0).le (-k)))

theorem isDnIntegral_taylor_basisE {n : ℕ} (hn : Even n) (hn0 : 0 < n) (j : ℕ) (k : ℤ) :
    IsDnIntegral n ((basisE n j).comp (Polynomial.X + Polynomial.C ((k : ℚ) + (n : ℚ) / 2))) := by
  unfold basisE
  rw [Polynomial.add_comp]
  exact isDnIntegral_add (isDnIntegral_taylor_basisV hn hn0 j k)
    (isDnIntegral_taylor_basisV_neg hn hn0 j k)

/-! ## Part 2: Algebraic partial fractions of `(n!)^s N(t) / (t)_{n+1}^s` -/

private lemma factorial_eq_prod_range_rat (m : ℕ) :
    (Nat.factorial m : ℚ) = ∏ u ∈ Finset.range m, ((u : ℚ) + 1) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.factorial_succ, Nat.cast_mul, Finset.prod_range_succ, ih]; push_cast; ring

/-- Exact product of differences `∏_{h ∈ (range (n+1)).erase k} (h - k) = (-1)^k k! (n-k)!`. -/
lemma prod_erase_sub_eq (n k : ℕ) (hk : k ≤ n) :
    (∏ h ∈ (Finset.range (n + 1)).erase k, ((h : ℚ) - (k : ℚ))) =
      (-1 : ℚ) ^ k * (Nat.factorial k : ℚ) * (Nat.factorial (n - k) : ℚ) := by
  have hsplit : (Finset.range (n + 1)).erase k =
      Finset.range k ∪ Finset.Ico (k + 1) (n + 1) := by
    ext h; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.range k) (Finset.Ico (k + 1) (n + 1)) := by
    rw [Finset.disjoint_left]
    intro h h1 h2; simp only [Finset.mem_range] at h1; simp only [Finset.mem_Ico] at h2; omega
  rw [hsplit, Finset.prod_union hdisj]
  have hleft : ∏ h ∈ Finset.range k, ((h : ℚ) - (k : ℚ)) =
      (-1 : ℚ) ^ k * (Nat.factorial k : ℚ) := by
    have hbij : ∏ h ∈ Finset.range k, ((h : ℚ) - (k : ℚ)) =
        ∏ u ∈ Finset.range k, (-((u : ℚ) + 1)) := by
      apply Finset.prod_bij (fun h _ => k - 1 - h)
      · intro h hh; simp only [Finset.mem_range] at hh ⊢; omega
      · intro h1 hh1 h2 hh2 heq; simp only [Finset.mem_range] at hh1 hh2; omega
      · intro u hu; simp only [Finset.mem_range] at hu
        exact ⟨k - 1 - u, Finset.mem_range.mpr (by omega), by omega⟩
      · intro h hh; simp only [Finset.mem_range] at hh
        rw [Nat.cast_sub (by omega : h ≤ k - 1), Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
        ring
    rw [hbij, Finset.prod_neg, Finset.card_range, ← factorial_eq_prod_range_rat]
  have hright : ∏ h ∈ Finset.Ico (k + 1) (n + 1), ((h : ℚ) - (k : ℚ)) =
      (Nat.factorial (n - k) : ℚ) := by
    have hbij : ∏ h ∈ Finset.Ico (k + 1) (n + 1), ((h : ℚ) - (k : ℚ)) =
        ∏ u ∈ Finset.range (n - k), ((u : ℚ) + 1) := by
      apply Finset.prod_bij (fun h _ => h - k - 1)
      · intro h hh; simp only [Finset.mem_Ico] at hh; simp only [Finset.mem_range]; omega
      · intro h1 hh1 h2 hh2 heq; simp only [Finset.mem_Ico] at hh1 hh2; omega
      · intro u hu; simp only [Finset.mem_range] at hu
        exact ⟨k + 1 + u, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro h hh; simp only [Finset.mem_Ico] at hh
        rw [Nat.cast_sub (by omega : 1 ≤ h - k), Nat.cast_sub (by omega : k ≤ h), Nat.cast_one]
        ring
    rw [hbij, ← factorial_eq_prod_range_rat]
  rw [hleft, hright]

/-- Regular factor of `n! / (t)_{n+1}` expanded around `t = -k` (`z = t + k`), truncated mod `z^s`. -/
def poleRegularMod (n s k : ℕ) : ℚ[X] :=
  (Polynomial.C (((-1 : ℤ) ^ k * (Nat.choose n k : ℤ) : ℤ) : ℚ) *
    ∏ h ∈ (Finset.range (n + 1)).erase k, geomInvMod s ((h : ℤ) - (k : ℤ))) ^ s %ₘ Polynomial.X ^ s

lemma isDnIntegral_poleRegularMod {n s k : ℕ} (hk : k ≤ n) :
    IsDnIntegral n (poleRegularMod n s k) := by
  unfold poleRegularMod
  apply isDnIntegral_modByMonic_X_pow
  apply isDnIntegral_pow
  apply isDnIntegral_smul_int
  apply isDnIntegral_prod
  intro h hh
  simp only [Finset.mem_erase, Finset.mem_range] at hh
  apply isDnIntegral_geomInvMod
  · omega
  · omega

/-- Local Laurent numerator mod `X^s` at `t = -k`. -/
def laurentPart (n s : ℕ) (N : ℚ[X]) (k : ℕ) : ℚ[X] :=
  (poleRegularMod n s k * N.comp (Polynomial.X - Polynomial.C (k : ℚ))) %ₘ Polynomial.X ^ s

/-- Partial-fraction coefficient `a_{i,k}` of `(t + k)^(-i)` (`1 ≤ i ≤ s`). -/
def pfCoeff (n s : ℕ) (N : ℚ[X]) (k i : ℕ) : ℚ :=
  (laurentPart n s N k).coeff (s - i)

lemma pfCoeff_dn_integral {n s k i : ℕ} {N : ℚ[X]} (hk : k ≤ n)
    (hN : IsDnIntegral n (N.comp (Polynomial.X - Polynomial.C (k : ℚ)))) :
    ∃ c : ℤ, (lcmUpTo n : ℚ) ^ (s - i) * pfCoeff n s N k i = (c : ℚ) := by
  have hlp : IsDnIntegral n (laurentPart n s N k) :=
    isDnIntegral_modByMonic_X_pow (isDnIntegral_mul (isDnIntegral_poleRegularMod hk) hN)
  exact hlp (s - i)

lemma laurentPart_add (n s : ℕ) (N₁ N₂ : ℚ[X]) (k : ℕ) :
    laurentPart n s (N₁ + N₂) k = laurentPart n s N₁ k + laurentPart n s N₂ k := by
  unfold laurentPart
  rw [Polynomial.add_comp, mul_add, Polynomial.add_modByMonic]

lemma laurentPart_smul (n s : ℕ) (c : ℚ) (N : ℚ[X]) (k : ℕ) :
    laurentPart n s (Polynomial.C c * N) k =
      Polynomial.C c * laurentPart n s N k := by
  unfold laurentPart
  ext m
  rw [Polynomial.mul_comp, Polynomial.C_comp, mul_left_comm, coeff_modByMonic_X_pow_eq,
      Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, coeff_modByMonic_X_pow_eq]
  split_ifs <;> ring

lemma pfCoeff_sum {ι : Type*} (n s : ℕ) (S : Finset ι) (f : ι → ℚ[X]) (k i : ℕ) :
    pfCoeff n s (∑ b ∈ S, f b) k i = ∑ b ∈ S, pfCoeff n s (f b) k i := by
  classical
  unfold pfCoeff
  induction S using Finset.induction_on with
  | empty => simp [laurentPart]
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, laurentPart_add, Polynomial.coeff_add, Finset.sum_insert ha, ih]

lemma pfCoeff_C_mul (n s : ℕ) (c : ℚ) (N : ℚ[X]) (k i : ℕ) :
    pfCoeff n s (Polynomial.C c * N) k i = c * pfCoeff n s N k i := by
  unfold pfCoeff
  rw [laurentPart_smul, Polynomial.coeff_C_mul]

/-- Local congruence: `X^s ∣ (poleRegularMod n s k * ∏_{h ≠ k} (X + h - k)^s - C ((n!)^s))`. -/
lemma poleRegularMod_mul_other_dvd {n s k : ℕ} (hk : k ≤ n) :
    (Polynomial.X ^ s : ℚ[X]) ∣
      poleRegularMod n s k *
        (∏ h ∈ (Finset.range (n + 1)).erase k, (Polynomial.X + Polynomial.C ((h : ℚ) - (k : ℚ))) ^ s) -
      Polynomial.C ((Nat.factorial n : ℚ) ^ s) := by
  have hsingle : ∀ h ∈ (Finset.range (n + 1)).erase k,
      (Polynomial.X ^ s : ℚ[X]) ∣
        geomInvMod s ((h : ℤ) - (k : ℤ)) * (Polynomial.X + Polynomial.C ((h : ℚ) - (k : ℚ))) -
          Polynomial.C ((h : ℚ) - (k : ℚ)) := by
    intro h hh
    simp only [Finset.mem_erase, Finset.mem_range] at hh
    have hd0 : (h : ℤ) - (k : ℤ) ≠ 0 := by omega
    have hmul := geomInvMod_mul_eq s hd0
    have hfac : Polynomial.X + Polynomial.C ((h : ℚ) - (k : ℚ)) =
        Polynomial.C ((h : ℚ) - (k : ℚ)) *
          (1 + Polynomial.C (1 / (((h : ℤ) - (k : ℤ) : ℤ) : ℚ)) * Polynomial.X) := by
      push_cast
      rw [mul_add, mul_one, ← mul_assoc, ← Polynomial.C_mul]
      have hne : (h : ℚ) - (k : ℚ) ≠ 0 := by
        have h1 : (((h : ℤ) - (k : ℤ) : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hd0
        push_cast at h1
        exact h1
      rw [mul_one_div_cancel hne, map_one, one_mul, add_comm]
    rw [hfac, mul_left_comm, mul_comm (geomInvMod s _), hmul]
    refine ⟨-Polynomial.C (((h : ℚ) - (k : ℚ)) * ((-1 : ℚ) ^ s / (((h : ℤ) - (k : ℤ) : ℤ) : ℚ) ^ s)), ?_⟩
    rw [Polynomial.C_mul]
    ring
  have hprod_dvd : ∀ (S : Finset ℕ) (f g : ℕ → ℚ[X]),
      (∀ h ∈ S, (Polynomial.X ^ s : ℚ[X]) ∣ f h - g h) →
      (Polynomial.X ^ s : ℚ[X]) ∣ (∏ h ∈ S, f h) - (∏ h ∈ S, g h) := by
    intro S f g hfg
    classical
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      have h1 := hfg a (Finset.mem_insert_self a S)
      have h2 := ih (fun h hh => hfg h (Finset.mem_insert_of_mem hh))
      have hsplit : f a * ∏ h ∈ S, f h - g a * ∏ h ∈ S, g h =
          (f a - g a) * ∏ h ∈ S, f h + g a * ((∏ h ∈ S, f h) - ∏ h ∈ S, g h) := by ring
      rw [hsplit]
      exact dvd_add (dvd_mul_of_dvd_left h1 _) (dvd_mul_of_dvd_right h2 _)
  have hbase := hprod_dvd ((Finset.range (n + 1)).erase k)
    (fun h => geomInvMod s ((h : ℤ) - (k : ℤ)) * (Polynomial.X + Polynomial.C ((h : ℚ) - (k : ℚ))))
    (fun h => Polynomial.C ((h : ℚ) - (k : ℚ)))
    hsingle
  rw [Finset.prod_mul_distrib, ← map_prod, prod_erase_sub_eq n k hk] at hbase
  set c0 : ℚ := (((-1 : ℤ) ^ k * (Nat.choose n k : ℤ) : ℤ) : ℚ)
  have hc0_mul : c0 * ((-1 : ℚ) ^ k * (Nat.factorial k : ℚ) * (Nat.factorial (n - k) : ℚ)) =
      (Nat.factorial n : ℚ) := by
    have hch : (Nat.choose n k : ℚ) * (Nat.factorial k : ℚ) * (Nat.factorial (n - k) : ℚ) =
        (Nat.factorial n : ℚ) := by
      have := Nat.choose_mul_factorial_mul_factorial hk
      exact_mod_cast this
    dsimp [c0]
    push_cast
    have hneg : (-1 : ℚ) ^ k * (-1 : ℚ) ^ k = 1 := by rw [← mul_pow]; norm_num
    calc
      (-1 : ℚ) ^ k * (Nat.choose n k : ℚ) *
          ((-1 : ℚ) ^ k * (Nat.factorial k : ℚ) * (Nat.factorial (n - k) : ℚ))
        = ((-1 : ℚ) ^ k * (-1 : ℚ) ^ k) *
            ((Nat.choose n k : ℚ) * (Nat.factorial k : ℚ) * (Nat.factorial (n - k) : ℚ)) := by ring
      _ = 1 * (Nat.factorial n : ℚ) := by rw [hneg, hch]
      _ = (Nat.factorial n : ℚ) := one_mul _
  set A : ℚ[X] := Polynomial.C c0 * ∏ h ∈ (Finset.range (n + 1)).erase k, geomInvMod s ((h : ℤ) - (k : ℤ))
  set B : ℚ[X] := ∏ h ∈ (Finset.range (n + 1)).erase k, (Polynomial.X + Polynomial.C ((h : ℚ) - (k : ℚ)))
  have hAB : (Polynomial.X ^ s : ℚ[X]) ∣ A * B - Polynomial.C (Nat.factorial n : ℚ) := by
    have heq : A * B - Polynomial.C (Nat.factorial n : ℚ) =
        Polynomial.C c0 * ((∏ h ∈ (Finset.range (n + 1)).erase k, geomInvMod s ((h : ℤ) - (k : ℤ))) * B -
          Polynomial.C ((-1 : ℚ) ^ k * (Nat.factorial k : ℚ) * (Nat.factorial (n - k) : ℚ))) := by
      dsimp [A, B]
      rw [mul_sub, ← mul_assoc, ← Polynomial.C_mul, hc0_mul]
    rw [heq]
    exact dvd_mul_of_dvd_right hbase _
  have hpow : (Polynomial.X ^ s : ℚ[X]) ∣ (A * B) ^ s - (Polynomial.C (Nat.factorial n : ℚ)) ^ s :=
    dvd_trans hAB (sub_dvd_pow_sub_pow (A * B) (Polynomial.C (Nat.factorial n : ℚ)) s)
  have hBs : B ^ s = ∏ h ∈ (Finset.range (n + 1)).erase k, (Polynomial.X + Polynomial.C ((h : ℚ) - (k : ℚ))) ^ s :=
    (Finset.prod_pow _ _ _).symm
  rw [mul_pow, ← map_pow, hBs] at hpow
  have hmod : (Polynomial.X ^ s : ℚ[X]) ∣ poleRegularMod n s k - A ^ s := by
    unfold poleRegularMod
    have hdiv := Polynomial.modByMonic_add_div (A ^ s) (Polynomial.X ^ s)
    refine ⟨-(A ^ s /ₘ Polynomial.X ^ s), ?_⟩
    linear_combination hdiv
  have hfinal : poleRegularMod n s k *
      (∏ h ∈ (Finset.range (n + 1)).erase k, (Polynomial.X + Polynomial.C ((h : ℚ) - (k : ℚ))) ^ s) -
      Polynomial.C ((Nat.factorial n : ℚ) ^ s) =
      (poleRegularMod n s k - A ^ s) *
        (∏ h ∈ (Finset.range (n + 1)).erase k, (Polynomial.X + Polynomial.C ((h : ℚ) - (k : ℚ))) ^ s) +
      (A ^ s * (∏ h ∈ (Finset.range (n + 1)).erase k, (Polynomial.X + Polynomial.C ((h : ℚ) - (k : ℚ))) ^ s) -
        Polynomial.C ((Nat.factorial n : ℚ) ^ s)) := by ring
  rw [hfinal]
  exact dvd_add (dvd_mul_of_dvd_left hmod _) hpow

/-- Reconstruct `laurentPart` from `pfCoeff`. -/
lemma laurentPart_eq_sum (n s : ℕ) (N : ℚ[X]) (k : ℕ) :
    laurentPart n s N k =
      ∑ i ∈ Finset.Icc 1 s, Polynomial.C (pfCoeff n s N k i) * Polynomial.X ^ (s - i) := by
  ext m
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  by_cases hm : m < s
  · rw [Finset.sum_eq_single (s - m)]
    · simp only [Nat.sub_sub_self hm.le, ↓reduceIte]
      unfold pfCoeff
      rw [Nat.sub_sub_self hm.le]
    · intro i hi _
      simp only [Finset.mem_Icc] at hi
      simp [show m ≠ s - i by omega]
    · intro hnot
      exact (hnot (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).elim
  · unfold laurentPart
    rw [coeff_modByMonic_X_pow_eq]
    simp only [hm, ↓reduceIte]
    symm
    apply Finset.sum_eq_zero
    intro i hi
    simp only [Finset.mem_Icc] at hi
    simp [show m ≠ s - i by omega]

/-- Exact algebraic partial-fraction polynomial identity (`paper.tex` Lemma 1). -/
theorem partialFrac_poly_eq {n s : ℕ} (_hs : 0 < s) {N : ℚ[X]}
    (hdegN : N = 0 ∨ N.natDegree < (n + 1) * s) :
    ∑ k ∈ Finset.range (n + 1),
      (∏ h ∈ (Finset.range (n + 1)).erase k, (Polynomial.X + Polynomial.C (h : ℚ)) ^ s) *
      (∑ i ∈ Finset.Icc 1 s, Polynomial.C (pfCoeff n s N k i) * (Polynomial.X + Polynomial.C (k : ℚ)) ^ (s - i)) =
      Polynomial.C ((Nat.factorial n : ℚ) ^ s) * N := by
  set Q : ℚ[X] := ∑ k ∈ Finset.range (n + 1),
    (∏ h ∈ (Finset.range (n + 1)).erase k, (Polynomial.X + Polynomial.C (h : ℚ)) ^ s) *
    (∑ i ∈ Finset.Icc 1 s, Polynomial.C (pfCoeff n s N k i) * (Polynomial.X + Polynomial.C (k : ℚ)) ^ (s - i))
  set D : ℚ[X] := ∏ k ∈ Finset.range (n + 1), (Polynomial.X + Polynomial.C (k : ℚ)) ^ s
  have hdvd_k : ∀ k ∈ Finset.range (n + 1),
      (Polynomial.X + Polynomial.C (k : ℚ)) ^ s ∣ Q - Polynomial.C ((Nat.factorial n : ℚ) ^ s) * N := by
    intro k hk
    have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hQsplit : Q =
        (∏ h ∈ (Finset.range (n + 1)).erase k, (Polynomial.X + Polynomial.C (h : ℚ)) ^ s) *
        (laurentPart n s N k).comp (Polynomial.X + Polynomial.C (k : ℚ)) +
        ∑ k' ∈ (Finset.range (n + 1)).erase k,
          (∏ h ∈ (Finset.range (n + 1)).erase k', (Polynomial.X + Polynomial.C (h : ℚ)) ^ s) *
          (∑ i ∈ Finset.Icc 1 s, Polynomial.C (pfCoeff n s N k' i) *
            (Polynomial.X + Polynomial.C (k' : ℚ)) ^ (s - i)) := by
      dsimp [Q]
      rw [← Finset.add_sum_erase _ _ hk]
      congr 2
      rw [laurentPart_eq_sum, Polynomial.sum_comp]
      apply Finset.sum_congr rfl
      intro i _
      rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp]
    rw [hQsplit, add_sub_right_comm]
    apply dvd_add
    · have hshift_iff : ∀ P : ℚ[X],
          (Polynomial.X + Polynomial.C (k : ℚ)) ^ s ∣ P ↔
          (Polynomial.X ^ s : ℚ[X]) ∣ P.comp (Polynomial.X - Polynomial.C (k : ℚ)) := by
        intro P
        constructor
        · rintro ⟨R, hR⟩
          refine ⟨R.comp (Polynomial.X - Polynomial.C (k : ℚ)), ?_⟩
          rw [hR, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.add_comp,
              Polynomial.X_comp, Polynomial.C_comp]
          simp
        · rintro ⟨R, hR⟩
          refine ⟨R.comp (Polynomial.X + Polynomial.C (k : ℚ)), ?_⟩
          have hcomp := congr_arg (fun p : ℚ[X] => p.comp (Polynomial.X + Polynomial.C (k : ℚ))) hR
          rw [Polynomial.comp_assoc, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp,
              add_sub_cancel_right, Polynomial.comp_X] at hcomp
          rw [hcomp, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.X_comp]
      rw [hshift_iff, Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.mul_comp,
          Polynomial.C_comp, Polynomial.comp_assoc, Polynomial.add_comp, Polynomial.X_comp,
          Polynomial.C_comp, sub_add_cancel, Polynomial.comp_X, Polynomial.prod_comp]
      have hprod_re : ∏ h ∈ (Finset.range (n + 1)).erase k,
          ((Polynomial.X + Polynomial.C (h : ℚ)) ^ s).comp (Polynomial.X - Polynomial.C (k : ℚ)) =
          ∏ h ∈ (Finset.range (n + 1)).erase k, (Polynomial.X + Polynomial.C ((h : ℚ) - (k : ℚ))) ^ s := by
        apply Finset.prod_congr rfl
        intro h _
        rw [Polynomial.pow_comp, Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp, Polynomial.C_sub]
        ring
      rw [hprod_re]
      have hlp_mod : (Polynomial.X ^ s : ℚ[X]) ∣
          laurentPart n s N k - poleRegularMod n s k * N.comp (Polynomial.X - Polynomial.C (k : ℚ)) := by
        unfold laurentPart
        have hdiv := Polynomial.modByMonic_add_div
          (poleRegularMod n s k * N.comp (Polynomial.X - Polynomial.C (k : ℚ)))
          (Polynomial.X ^ s)
        refine ⟨-((poleRegularMod n s k * N.comp (Polynomial.X - Polynomial.C (k : ℚ))) /ₘ Polynomial.X ^ s), ?_⟩
        linear_combination hdiv
      have hprm := poleRegularMod_mul_other_dvd (s := s) hk_le
      set Pother := ∏ h ∈ (Finset.range (n + 1)).erase k,
        (Polynomial.X + Polynomial.C ((h : ℚ) - (k : ℚ))) ^ s
      have hrewrite : Pother * laurentPart n s N k -
          Polynomial.C ((Nat.factorial n : ℚ) ^ s) * N.comp (Polynomial.X - Polynomial.C (k : ℚ)) =
          Pother * (laurentPart n s N k - poleRegularMod n s k * N.comp (Polynomial.X - Polynomial.C (k : ℚ))) +
          (poleRegularMod n s k * Pother - Polynomial.C ((Nat.factorial n : ℚ) ^ s)) *
            N.comp (Polynomial.X - Polynomial.C (k : ℚ)) := by ring
      rw [hrewrite]
      exact dvd_add (dvd_mul_of_dvd_right hlp_mod _) (dvd_mul_of_dvd_left hprm _)
    · apply Finset.dvd_sum
      intro k' hk'
      simp only [Finset.mem_erase, Finset.mem_range] at hk'
      apply dvd_mul_of_dvd_left
      exact Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨Ne.symm hk'.1, hk⟩)
  have hcop : Set.Pairwise (Finset.range (n + 1) : Set ℕ)
      (fun a b => IsCoprime ((Polynomial.X + Polynomial.C (a : ℚ)) ^ s)
        ((Polynomial.X + Polynomial.C (b : ℚ)) ^ s)) := by
    intro a _ b _ hab
    apply IsCoprime.pow
    have hne : (a : ℚ) - (b : ℚ) ≠ 0 := sub_ne_zero.mpr (Nat.cast_injective.ne hab)
    refine ⟨Polynomial.C (1 / ((a : ℚ) - (b : ℚ))), -Polynomial.C (1 / ((a : ℚ) - (b : ℚ))), ?_⟩
    have hsub : (Polynomial.X + Polynomial.C (a : ℚ)) - (Polynomial.X + Polynomial.C (b : ℚ)) =
        Polynomial.C ((a : ℚ) - (b : ℚ)) := by rw [Polynomial.C_sub]; ring
    calc
      Polynomial.C (1 / ((a : ℚ) - (b : ℚ))) * (Polynomial.X + Polynomial.C (a : ℚ)) +
          -Polynomial.C (1 / ((a : ℚ) - (b : ℚ))) * (Polynomial.X + Polynomial.C (b : ℚ))
        = Polynomial.C (1 / ((a : ℚ) - (b : ℚ))) *
            ((Polynomial.X + Polynomial.C (a : ℚ)) - (Polynomial.X + Polynomial.C (b : ℚ))) := by ring
      _ = Polynomial.C (1 / ((a : ℚ) - (b : ℚ))) * Polynomial.C ((a : ℚ) - (b : ℚ)) := by rw [hsub]
      _ = Polynomial.C (1 / ((a : ℚ) - (b : ℚ)) * ((a : ℚ) - (b : ℚ))) := Polynomial.C_mul.symm
      _ = 1 := by rw [one_div_mul_cancel hne, map_one]
  have hDdvd : D ∣ Q - Polynomial.C ((Nat.factorial n : ℚ) ^ s) * N :=
    Finset.prod_dvd_of_coprime hcop hdvd_k
  have hDmonic : D.Monic :=
    Polynomial.monic_prod_of_monic _ _ (fun k _ => (Polynomial.monic_X_add_C (k : ℚ)).pow s)
  have hDdeg : D.degree = (((n + 1) * s : ℕ) : WithBot ℕ) := by
    rw [Polynomial.degree_eq_natDegree hDmonic.ne_zero]
    congr 1
    dsimp [D]
    rw [Polynomial.natDegree_prod_of_monic (s := Finset.range (n + 1))
      (f := fun k => (Polynomial.X + Polynomial.C (k : ℚ)) ^ s)
      (fun k _ => (Polynomial.monic_X_add_C (k : ℚ)).pow s)]
    simp only [Polynomial.natDegree_pow, Polynomial.natDegree_X_add_C, mul_one,
      Finset.sum_const, Finset.card_range, smul_eq_mul]
  have hQdeg : Q.degree < (((n + 1) * s : ℕ) : WithBot ℕ) := by
    apply (Polynomial.degree_sum_le _ _).trans_lt
    rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
    intro k hk
    have hprod_monic : (∏ h ∈ (Finset.range (n + 1)).erase k, (Polynomial.X + Polynomial.C (h : ℚ)) ^ s).Monic :=
      Polynomial.monic_prod_of_monic _ _ (fun h _ => (Polynomial.monic_X_add_C (h : ℚ)).pow s)
    have hprod_deg : (∏ h ∈ (Finset.range (n + 1)).erase k, (Polynomial.X + Polynomial.C (h : ℚ)) ^ s).degree =
        ((n * s : ℕ) : WithBot ℕ) := by
      rw [Polynomial.degree_eq_natDegree hprod_monic.ne_zero]
      congr 1
      rw [Polynomial.natDegree_prod_of_monic (s := (Finset.range (n + 1)).erase k)
        (f := fun h => (Polynomial.X + Polynomial.C (h : ℚ)) ^ s)
        (fun h _ => (Polynomial.monic_X_add_C (h : ℚ)).pow s)]
      simp only [Polynomial.natDegree_pow, Polynomial.natDegree_X_add_C, mul_one,
        Finset.sum_const, Finset.card_erase_of_mem hk, Finset.card_range, Nat.add_sub_cancel, smul_eq_mul]
    have hinner_deg : (∑ i ∈ Finset.Icc 1 s,
        Polynomial.C (pfCoeff n s N k i) * (Polynomial.X + Polynomial.C (k : ℚ)) ^ (s - i)).degree <
        ((s : ℕ) : WithBot ℕ) := by
      apply (Polynomial.degree_sum_le _ _).trans_lt
      rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
      intro i hi
      simp only [Finset.mem_Icc] at hi
      have h1 := degree_C_mul_le_self (pfCoeff n s N k i) ((Polynomial.X + Polynomial.C (k : ℚ)) ^ (s - i))
      have h2 : ((Polynomial.X + Polynomial.C (k : ℚ)) ^ (s - i)).degree = ((s - i : ℕ) : WithBot ℕ) := by
        rw [Polynomial.degree_eq_natDegree ((Polynomial.monic_X_add_C (k : ℚ)).pow _).ne_zero,
            Polynomial.natDegree_pow, Polynomial.natDegree_X_add_C, mul_one]
      have hlt_s : s - i < s := by omega
      exact (h1.trans_eq h2).trans_lt (WithBot.coe_lt_coe.mpr hlt_s)
    calc
      ((∏ h ∈ (Finset.range (n + 1)).erase k, (Polynomial.X + Polynomial.C (h : ℚ)) ^ s) *
          ∑ i ∈ Finset.Icc 1 s, Polynomial.C (pfCoeff n s N k i) *
            (Polynomial.X + Polynomial.C (k : ℚ)) ^ (s - i)).degree
        = (∏ h ∈ (Finset.range (n + 1)).erase k, (Polynomial.X + Polynomial.C (h : ℚ)) ^ s).degree +
          (∑ i ∈ Finset.Icc 1 s, Polynomial.C (pfCoeff n s N k i) *
            (Polynomial.X + Polynomial.C (k : ℚ)) ^ (s - i)).degree := Polynomial.degree_mul
      _ < ((n * s : ℕ) : WithBot ℕ) + ((s : ℕ) : WithBot ℕ) := by
          rw [hprod_deg]
          exact WithBot.add_lt_add_left WithBot.coe_ne_bot hinner_deg
      _ = (((n + 1) * s : ℕ) : WithBot ℕ) := by
          norm_cast; ring
  have hRHSdeg : (Polynomial.C ((Nat.factorial n : ℚ) ^ s) * N).degree < (((n + 1) * s : ℕ) : WithBot ℕ) := by
    rcases hdegN with rfl | hlt
    · simp; exact WithBot.bot_lt_coe _
    · exact (degree_C_mul_le_self _ N).trans_lt
        (Polynomial.degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr hlt))
  have hdiff_deg : (Q - Polynomial.C ((Nat.factorial n : ℚ) ^ s) * N).degree < D.degree := by
    rw [hDdeg]
    exact (Polynomial.degree_sub_le _ _).trans_lt (max_lt hQdeg hRHSdeg)
  have hzero : Q - Polynomial.C ((Nat.factorial n : ℚ) ^ s) * N = 0 :=
    Polynomial.eq_zero_of_dvd_of_degree_lt hDdvd hdiff_deg
  exact sub_eq_zero.mp hzero

/-- Rational point evaluation of the partial-fraction decomposition. -/
theorem partialFrac_eval_rat {n s : ℕ} (hs : 0 < s) {N : ℚ[X]}
    (hdegN : N = 0 ∨ N.natDegree < (n + 1) * s) {t : ℚ}
    (ht : ∀ k ∈ Finset.range (n + 1), t + (k : ℚ) ≠ 0) :
    ((Nat.factorial n : ℚ) ^ s / (∏ k ∈ Finset.range (n + 1), (t + (k : ℚ))) ^ s) * N.eval t =
      ∑ k ∈ Finset.range (n + 1), ∑ i ∈ Finset.Icc 1 s, pfCoeff n s N k i / (t + (k : ℚ)) ^ i := by
  have heq := congr_arg (fun p : ℚ[X] => p.eval t) (partialFrac_poly_eq hs hdegN)
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_prod,
    Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C] at heq
  rw [div_mul_eq_mul_div, ← heq, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k hk
  have htk : t + (k : ℚ) ≠ 0 := ht k hk
  have hDsplit : (∏ h ∈ Finset.range (n + 1), (t + (h : ℚ))) ^ s =
      (t + (k : ℚ)) ^ s * ∏ h ∈ (Finset.range (n + 1)).erase k, (t + (h : ℚ)) ^ s := by
    rw [← Finset.prod_pow, ← Finset.mul_prod_erase _ _ hk]
  have hother_ne : (∏ h ∈ (Finset.range (n + 1)).erase k, (t + (h : ℚ)) ^ s) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun h hh => pow_ne_zero s (ht h (Finset.mem_of_mem_erase hh)))
  rw [hDsplit, mul_comm ((t + (k : ℚ)) ^ s), mul_div_mul_left _ _ hother_ne, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [Finset.mem_Icc] at hi
  have hpow : (t + (k : ℚ)) ^ s = (t + (k : ℚ)) ^ (s - i) * (t + (k : ℚ)) ^ i := by
    rw [← pow_add, Nat.sub_add_cancel hi.2]
  rw [hpow]
  field_simp

/-- Real point evaluation of the partial-fraction decomposition. -/
theorem partialFrac_eval_real {n s : ℕ} (hs : 0 < s) {N : ℚ[X]}
    (hdegN : N = 0 ∨ N.natDegree < (n + 1) * s) {t : ℝ}
    (ht : ∀ k ∈ Finset.range (n + 1), t + (k : ℝ) ≠ 0) :
    commonKernel n s t * (N.map (algebraMap ℚ ℝ)).eval t =
      ∑ k ∈ Finset.range (n + 1), ∑ i ∈ Finset.Icc 1 s,
        (pfCoeff n s N k i : ℝ) / (t + (k : ℝ)) ^ i := by
  have hpoly := congr_arg (fun p : ℚ[X] => (p.map (algebraMap ℚ ℝ)).eval t)
    (partialFrac_poly_eq hs hdegN)
  simp only [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_prod, Polynomial.map_pow,
    Polynomial.map_add, Polynomial.map_X, Polynomial.map_C, eq_ratCast,
    Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_prod,
    Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
    Rat.cast_natCast] at hpoly
  unfold commonKernel risingFac
  have hcast : (((Nat.factorial n : ℚ) ^ s : ℚ) : ℝ) = (Nat.factorial n : ℝ) ^ s := by
    push_cast; rfl
  rw [hcast] at hpoly
  rw [div_mul_eq_mul_div, ← hpoly, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k hk
  have htk : t + (k : ℝ) ≠ 0 := ht k hk
  have hDsplit : (∏ h ∈ Finset.range (n + 1), (t + (h : ℝ))) ^ s =
      (t + (k : ℝ)) ^ s * ∏ h ∈ (Finset.range (n + 1)).erase k, (t + (h : ℝ)) ^ s := by
    rw [← Finset.prod_pow, ← Finset.mul_prod_erase _ _ hk]
  have hother_ne : (∏ h ∈ (Finset.range (n + 1)).erase k, (t + (h : ℝ)) ^ s) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun h hh => pow_ne_zero s (ht h (Finset.mem_of_mem_erase hh)))
  rw [hDsplit, mul_comm ((t + (k : ℝ)) ^ s), mul_div_mul_left _ _ hother_ne, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [Finset.mem_Icc] at hi
  have hpow : (t + (k : ℝ)) ^ s = (t + (k : ℝ)) ^ (s - i) * (t + (k : ℝ)) ^ i := by
    rw [← pow_add, Nat.sub_add_cancel hi.2]
  rw [hpow]
  field_simp

/-- Residue sum vanishes (`∑_{k=0}^n a_{1,k} = 0`) whenever `deg N + 2 ≤ (n + 1) * s`. -/
theorem pfCoeff_residue_sum_zero {n s : ℕ} (hs : 0 < s) {N : ℚ[X]}
    (hdegN : N = 0 ∨ N.natDegree + 2 ≤ (n + 1) * s) :
    ∑ k ∈ Finset.range (n + 1), pfCoeff n s N k 1 = 0 := by
  have hlt : N = 0 ∨ N.natDegree < (n + 1) * s := by
    rcases hdegN with rfl | h; exact Or.inl rfl; exact Or.inr (by omega)
  have heq := congr_arg (fun p : ℚ[X] => p.coeff ((n + 1) * s - 1)) (partialFrac_poly_eq hs hlt)
  have hRHS0 : (Polynomial.C ((Nat.factorial n : ℚ) ^ s) * N).coeff ((n + 1) * s - 1) = 0 := by
    rcases hdegN with rfl | h
    · simp
    · rw [Polynomial.coeff_C_mul]
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : N.natDegree < (n + 1) * s - 1), mul_zero]
  rw [hRHS0, Polynomial.finsetSum_coeff] at heq
  have hterm : ∀ k ∈ Finset.range (n + 1),
      ((∏ h ∈ (Finset.range (n + 1)).erase k, (Polynomial.X + Polynomial.C (h : ℚ)) ^ s) *
        ∑ i ∈ Finset.Icc 1 s, Polynomial.C (pfCoeff n s N k i) *
          (Polynomial.X + Polynomial.C (k : ℚ)) ^ (s - i)).coeff ((n + 1) * s - 1) =
        pfCoeff n s N k 1 := by
    intro k hk
    rw [Finset.mul_sum, Polynomial.finsetSum_coeff]
    have hdegP : (∏ h ∈ (Finset.range (n + 1)).erase k, (Polynomial.X + Polynomial.C (h : ℚ)) ^ s).natDegree =
        n * s := by
      rw [Polynomial.natDegree_prod_of_monic (s := (Finset.range (n + 1)).erase k)
        (f := fun h => (Polynomial.X + Polynomial.C (h : ℚ)) ^ s)
        (fun h _ => (Polynomial.monic_X_add_C (h : ℚ)).pow s)]
      simp only [Polynomial.natDegree_pow, Polynomial.natDegree_X_add_C, mul_one,
        Finset.sum_const, Finset.card_erase_of_mem hk, Finset.card_range, Nat.add_sub_cancel, smul_eq_mul]
    rw [Finset.sum_eq_single 1]
    · have hPmonic : (∏ h ∈ (Finset.range (n + 1)).erase k, (Polynomial.X + Polynomial.C (h : ℚ)) ^ s).Monic :=
        Polynomial.monic_prod_of_monic _ _ (fun h _ => (Polynomial.monic_X_add_C (h : ℚ)).pow s)
      have hQmonic : ((Polynomial.X + Polynomial.C (k : ℚ)) ^ (s - 1)).Monic :=
        (Polynomial.monic_X_add_C (k : ℚ)).pow (s - 1)
      have hdegQ : ((Polynomial.X + Polynomial.C (k : ℚ)) ^ (s - 1)).natDegree = s - 1 := by
        rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_add_C, mul_one]
      have hPQmonic : ((∏ h ∈ (Finset.range (n + 1)).erase k, (Polynomial.X + Polynomial.C (h : ℚ)) ^ s) *
          (Polynomial.X + Polynomial.C (k : ℚ)) ^ (s - 1)).Monic := hPmonic.mul hQmonic
      have hdegPQ : ((∏ h ∈ (Finset.range (n + 1)).erase k, (Polynomial.X + Polynomial.C (h : ℚ)) ^ s) *
          (Polynomial.X + Polynomial.C (k : ℚ)) ^ (s - 1)).natDegree = (n + 1) * s - 1 := by
        rw [hPmonic.natDegree_mul hQmonic, hdegP, hdegQ]
        have : (n + 1) * s = n * s + s := by ring
        omega
      rw [mul_left_comm, Polynomial.coeff_C_mul, ← hdegPQ, hPQmonic.coeff_natDegree, mul_one]
    · intro i hi hi1
      simp only [Finset.mem_Icc] at hi
      apply Polynomial.coeff_eq_zero_of_natDegree_lt
      have h1 : ((∏ h ∈ (Finset.range (n + 1)).erase k, (Polynomial.X + Polynomial.C (h : ℚ)) ^ s) *
          (Polynomial.C (pfCoeff n s N k i) * (Polynomial.X + Polynomial.C (k : ℚ)) ^ (s - i))).natDegree ≤
          n * s + (s - i) := by
        refine Polynomial.natDegree_mul_le.trans ?_
        rw [hdegP]
        have h2 : (Polynomial.C (pfCoeff n s N k i) * (Polynomial.X + Polynomial.C (k : ℚ)) ^ (s - i)).natDegree ≤
            s - i := by
          refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
          rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_add_C, mul_one]
        omega
      have : (n + 1) * s = n * s + s := by ring
      omega
    · intro hnot; exact (hnot (Finset.mem_Icc.mpr ⟨le_rfl, hs⟩)).elim
  rwa [Finset.sum_congr rfl hterm] at heq

/-- Reflection symmetry of partial-fraction coefficients (`paper.tex` Lemma 1). -/
theorem pfCoeff_reflection_sym {n s : ℕ} (hn : Even n) (hs : Odd s) {N : ℚ[X]}
    (hdegN : N = 0 ∨ N.natDegree < (n + 1) * s)
    (hNsym : N.comp (Polynomial.C (-(n : ℚ)) - Polynomial.X) = N)
    {k i : ℕ} (hk : k ≤ n) (hi : i ∈ Finset.Icc 1 s) :
    pfCoeff n s N (n - k) i = -((-1 : ℚ) ^ i) * pfCoeff n s N k i := by
  have hs0 : 0 < s := by rcases hs with ⟨m, rfl⟩; omega
  have heq := partialFrac_poly_eq hs0 hdegN
  have hcomp := congr_arg (fun p : ℚ[X] => p.comp (Polynomial.C (-(n : ℚ)) - Polynomial.X)) heq
  rw [Polynomial.mul_comp, Polynomial.C_comp, hNsym, ← heq] at hcomp
  have hlin : ∀ h ≤ n,
      (Polynomial.X + Polynomial.C (h : ℚ)).comp (Polynomial.C (-(n : ℚ)) - Polynomial.X) =
        -(Polynomial.X + Polynomial.C (((n - h : ℕ) : ℚ))) := by
    intro h hh
    rw [Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp, Nat.cast_sub hh,
        Polynomial.C_sub, Polynomial.C_neg]
    ring
  have hother : ∏ h ∈ (Finset.range (n + 1)).erase k,
      ((Polynomial.X + Polynomial.C (h : ℚ)) ^ s).comp (Polynomial.C (-(n : ℚ)) - Polynomial.X) =
      ∏ h' ∈ (Finset.range (n + 1)).erase (n - k), (Polynomial.X + Polynomial.C (h' : ℚ)) ^ s := by
    have h1 : ∀ h ∈ (Finset.range (n + 1)).erase k,
        ((Polynomial.X + Polynomial.C (h : ℚ)) ^ s).comp (Polynomial.C (-(n : ℚ)) - Polynomial.X) =
        -((Polynomial.X + Polynomial.C (((n - h : ℕ) : ℚ))) ^ s) := by
      intro h hh
      have hhle : h ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_of_mem_erase hh))
      rw [Polynomial.pow_comp, hlin h hhle, hs.neg_pow]
    rw [Finset.prod_congr rfl h1, Finset.prod_neg,
        Finset.card_erase_of_mem (Finset.mem_range.mpr (by omega)), Finset.card_range]
    simp only [Nat.add_sub_cancel, hn.neg_one_pow, one_mul]
    apply Finset.prod_bij (fun h _ => n - h)
    · intro h hh
      simp only [Finset.mem_erase, Finset.mem_range] at hh ⊢; omega
    · intro h1 hh1 h2 hh2 heq
      simp only [Finset.mem_erase, Finset.mem_range] at hh1 hh2; omega
    · intro h' hh'
      simp only [Finset.mem_erase, Finset.mem_range] at hh'
      exact ⟨n - h', Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩, by omega⟩
    · intro h _; rfl
  set P := ∏ h' ∈ (Finset.range (n + 1)).erase (n - k), (Polynomial.X + Polynomial.C (h' : ℚ)) ^ s
  set L1 : ℚ[X] := ∑ j ∈ Finset.Icc 1 s, Polynomial.C (pfCoeff n s N (n - k) j) *
      (Polynomial.X + Polynomial.C (((n - k : ℕ) : ℚ))) ^ (s - j)
  set L2 : ℚ[X] := ∑ j ∈ Finset.Icc 1 s, Polynomial.C ((-((-1 : ℚ) ^ j)) * pfCoeff n s N k j) *
      (Polynomial.X + Polynomial.C (((n - k : ℕ) : ℚ))) ^ (s - j)
  have hdvd : (Polynomial.X + Polynomial.C (((n - k : ℕ) : ℚ))) ^ s ∣ P * (L1 - L2) := by
    have hk_mem : k ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
    have hnk_mem : n - k ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
    have hLHS : (Polynomial.X + Polynomial.C (((n - k : ℕ) : ℚ))) ^ s ∣
        (∑ k' ∈ Finset.range (n + 1),
          (∏ h ∈ (Finset.range (n + 1)).erase k', (Polynomial.X + Polynomial.C (h : ℚ)) ^ s) *
          (∑ j ∈ Finset.Icc 1 s, Polynomial.C (pfCoeff n s N k' j) *
            (Polynomial.X + Polynomial.C (k' : ℚ)) ^ (s - j))).comp
          (Polynomial.C (-(n : ℚ)) - Polynomial.X) - P * L2 := by
      rw [Polynomial.sum_comp, ← Finset.add_sum_erase _ _ hk_mem, add_sub_right_comm]
      apply dvd_add
      · rw [Polynomial.mul_comp, Polynomial.prod_comp, hother, Polynomial.sum_comp]
        have hsum_eq : ∑ j ∈ Finset.Icc 1 s,
            (Polynomial.C (pfCoeff n s N k j) * (Polynomial.X + Polynomial.C (k : ℚ)) ^ (s - j)).comp
              (Polynomial.C (-(n : ℚ)) - Polynomial.X) = L2 := by
          dsimp [L2]
          apply Finset.sum_congr rfl
          intro j hj
          simp only [Finset.mem_Icc] at hj
          rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, hlin k hk, neg_pow]
          have hsign : (-1 : ℚ) ^ (s - j) = -((-1 : ℚ) ^ j) := by
            have h1 : (-1 : ℚ) ^ (s - j) * (-1 : ℚ) ^ j = (-1 : ℚ) ^ s := by
              rw [← pow_add, Nat.sub_add_cancel hj.2]
            rw [hs.neg_one_pow] at h1
            have hsq : (-1 : ℚ) ^ j * (-1 : ℚ) ^ j = 1 := by rw [← mul_pow]; norm_num
            calc
              (-1 : ℚ) ^ (s - j) = ((-1 : ℚ) ^ (s - j) * (-1 : ℚ) ^ j) * (-1 : ℚ) ^ j := by
                rw [mul_assoc, hsq, mul_one]
              _ = -1 * (-1 : ℚ) ^ j := by rw [h1]
              _ = -((-1 : ℚ) ^ j) := by ring
          have hCsign : (-1 : ℚ[X]) ^ (s - j) = Polynomial.C (-((-1 : ℚ) ^ j)) := by
            rw [← hsign]; simp
          rw [hCsign, ← mul_assoc, ← Polynomial.C_mul, mul_comm (pfCoeff n s N k j)]
        rw [hsum_eq, sub_self]
        exact dvd_zero _
      · apply Finset.dvd_sum
        intro k' hk'
        simp only [Finset.mem_erase, Finset.mem_range] at hk'
        rw [Polynomial.mul_comp, Polynomial.prod_comp]
        apply dvd_mul_of_dvd_left
        have hmem : k ∈ (Finset.range (n + 1)).erase k' :=
          Finset.mem_erase.mpr ⟨Ne.symm hk'.1, hk_mem⟩
        have hd1 := Finset.dvd_prod_of_mem
          (fun h => ((Polynomial.X + Polynomial.C (h : ℚ)) ^ s).comp (Polynomial.C (-(n : ℚ)) - Polynomial.X))
          hmem
        rw [Polynomial.pow_comp, hlin k hk, hs.neg_pow] at hd1
        exact neg_dvd.mp hd1
    have hRHS : (Polynomial.X + Polynomial.C (((n - k : ℕ) : ℚ))) ^ s ∣
        (∑ k' ∈ Finset.range (n + 1),
          (∏ h ∈ (Finset.range (n + 1)).erase k', (Polynomial.X + Polynomial.C (h : ℚ)) ^ s) *
          (∑ j ∈ Finset.Icc 1 s, Polynomial.C (pfCoeff n s N k' j) *
            (Polynomial.X + Polynomial.C (k' : ℚ)) ^ (s - j))) - P * L1 := by
      rw [← Finset.add_sum_erase _ _ hnk_mem, add_sub_right_comm]
      dsimp [P, L1]
      rw [sub_self, zero_add]
      apply Finset.dvd_sum
      intro k' hk'
      simp only [Finset.mem_erase, Finset.mem_range] at hk'
      apply dvd_mul_of_dvd_left
      exact Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨Ne.symm hk'.1, hnk_mem⟩)
    rw [hcomp] at hLHS
    have hdiff := dvd_sub hLHS hRHS
    have heq2 : ((∑ k' ∈ Finset.range (n + 1),
        (∏ h ∈ (Finset.range (n + 1)).erase k', (Polynomial.X + Polynomial.C (h : ℚ)) ^ s) *
        (∑ j ∈ Finset.Icc 1 s, Polynomial.C (pfCoeff n s N k' j) *
          (Polynomial.X + Polynomial.C (k' : ℚ)) ^ (s - j))) - P * L2) -
        ((∑ k' ∈ Finset.range (n + 1),
        (∏ h ∈ (Finset.range (n + 1)).erase k', (Polynomial.X + Polynomial.C (h : ℚ)) ^ s) *
        (∑ j ∈ Finset.Icc 1 s, Polynomial.C (pfCoeff n s N k' j) *
          (Polynomial.X + Polynomial.C (k' : ℚ)) ^ (s - j))) - P * L1) = P * (L1 - L2) := by ring
    rwa [heq2] at hdiff
  have hcopP : IsCoprime ((Polynomial.X + Polynomial.C (((n - k : ℕ) : ℚ))) ^ s) P := by
    dsimp [P]
    apply IsCoprime.prod_right
    intro h' hh'
    simp only [Finset.mem_erase, Finset.mem_range] at hh'
    apply IsCoprime.pow
    have hne : (((n - k : ℕ) : ℚ) - (h' : ℚ)) ≠ 0 :=
      sub_ne_zero.mpr (Nat.cast_injective.ne (Ne.symm hh'.1))
    refine ⟨Polynomial.C (1 / (((n - k : ℕ) : ℚ) - (h' : ℚ))),
      -Polynomial.C (1 / (((n - k : ℕ) : ℚ) - (h' : ℚ))), ?_⟩
    have hsub : (Polynomial.X + Polynomial.C (((n - k : ℕ) : ℚ))) - (Polynomial.X + Polynomial.C (h' : ℚ)) =
        Polynomial.C (((n - k : ℕ) : ℚ) - (h' : ℚ)) := by rw [Polynomial.C_sub]; ring
    calc
      Polynomial.C (1 / (((n - k : ℕ) : ℚ) - (h' : ℚ))) * (Polynomial.X + Polynomial.C (((n - k : ℕ) : ℚ))) +
          -Polynomial.C (1 / (((n - k : ℕ) : ℚ) - (h' : ℚ))) * (Polynomial.X + Polynomial.C (h' : ℚ))
        = Polynomial.C (1 / (((n - k : ℕ) : ℚ) - (h' : ℚ))) *
            ((Polynomial.X + Polynomial.C (((n - k : ℕ) : ℚ))) - (Polynomial.X + Polynomial.C (h' : ℚ))) := by ring
      _ = Polynomial.C (1 / (((n - k : ℕ) : ℚ) - (h' : ℚ))) *
            Polynomial.C (((n - k : ℕ) : ℚ) - (h' : ℚ)) := by rw [hsub]
      _ = Polynomial.C (1 / (((n - k : ℕ) : ℚ) - (h' : ℚ)) * (((n - k : ℕ) : ℚ) - (h' : ℚ))) :=
          Polynomial.C_mul.symm
      _ = 1 := by rw [one_div_mul_cancel hne, map_one]
  have hdvdL : (Polynomial.X + Polynomial.C (((n - k : ℕ) : ℚ))) ^ s ∣ L1 - L2 :=
    hcopP.dvd_of_dvd_mul_left hdvd
  have hdegL : ∀ (c : ℕ → ℚ),
      (∑ j ∈ Finset.Icc 1 s, Polynomial.C (c j) *
        (Polynomial.X + Polynomial.C (((n - k : ℕ) : ℚ))) ^ (s - j)).degree < ((s : ℕ) : WithBot ℕ) := by
    intro c
    apply (Polynomial.degree_sum_le _ _).trans_lt
    rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
    intro j hj
    simp only [Finset.mem_Icc] at hj
    have h1 := degree_C_mul_le_self (c j) ((Polynomial.X + Polynomial.C (((n - k : ℕ) : ℚ))) ^ (s - j))
    have h2 : ((Polynomial.X + Polynomial.C (((n - k : ℕ) : ℚ))) ^ (s - j)).degree =
        ((s - j : ℕ) : WithBot ℕ) := by
      rw [Polynomial.degree_eq_natDegree ((Polynomial.monic_X_add_C _).pow _).ne_zero,
          Polynomial.natDegree_pow, Polynomial.natDegree_X_add_C, mul_one]
    have hlt_s : s - j < s := by omega
    exact (h1.trans_eq h2).trans_lt (WithBot.coe_lt_coe.mpr hlt_s)
  have hdegD : ((Polynomial.X + Polynomial.C (((n - k : ℕ) : ℚ))) ^ s).degree = ((s : ℕ) : WithBot ℕ) := by
    rw [Polynomial.degree_eq_natDegree ((Polynomial.monic_X_add_C _).pow _).ne_zero,
        Polynomial.natDegree_pow, Polynomial.natDegree_X_add_C, mul_one]
  have hL12 : L1 = L2 := sub_eq_zero.mp (Polynomial.eq_zero_of_dvd_of_degree_lt hdvdL (by
    rw [hdegD]; exact (Polynomial.degree_sub_le _ _).trans_lt (max_lt (hdegL _) (hdegL _))))
  have hshift := congr_arg (fun p : ℚ[X] => (p.comp (Polynomial.X - Polynomial.C (((n - k : ℕ) : ℚ)))).coeff (s - i)) hL12
  have hcoeff_sum : ∀ (c : ℕ → ℚ),
      ((∑ j ∈ Finset.Icc 1 s, Polynomial.C (c j) *
        (Polynomial.X + Polynomial.C (((n - k : ℕ) : ℚ))) ^ (s - j)).comp
        (Polynomial.X - Polynomial.C (((n - k : ℕ) : ℚ)))).coeff (s - i) = c i := by
    intro c
    rw [Polynomial.sum_comp, Polynomial.finsetSum_coeff]
    rw [Finset.sum_eq_single i]
    · rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.add_comp,
          Polynomial.X_comp, Polynomial.C_comp, sub_add_cancel, Polynomial.coeff_C_mul_X_pow]
      simp
    · intro j hj hji
      simp only [Finset.mem_Icc] at hj hi
      rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.add_comp,
          Polynomial.X_comp, Polynomial.C_comp, sub_add_cancel, Polynomial.coeff_C_mul_X_pow]
      simp [show s - i ≠ s - j by omega]
    · intro hnot; exact (hnot hi).elim
  rw [hcoeff_sum (fun j => pfCoeff n s N (n - k) j),
      hcoeff_sum (fun j => (-((-1 : ℚ) ^ j)) * pfCoeff n s N k j)] at hshift
  exact hshift

/-- For every even `i ∈ [1, s]`, the sum `∑_{k=0}^n a_{i,k} = 0`. -/
theorem pfCoeff_even_sum_zero {n s : ℕ} (hn : Even n) (hs : Odd s) {N : ℚ[X]}
    (hdegN : N = 0 ∨ N.natDegree < (n + 1) * s)
    (hNsym : N.comp (Polynomial.C (-(n : ℚ)) - Polynomial.X) = N)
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
    rw [pfCoeff_reflection_sym hn hs hdegN hNsym hkle hi, hieven.neg_one_pow]
    ring
  linarith

/-! ## Part 3: Series evaluation into Hurwitz zeta values and finite rational heads -/

/-- Exact telescoping identity for the `i = 1` tail when `∑_k a_k = 0`. -/
lemma hasSum_harmonic_shift {n : ℕ} (a : ℕ → ℝ) (hsum0 : ∑ k ∈ Finset.range (n + 1), a k = 0)
    {θ : ℝ} (hθ : 0 < θ) :
    HasSum (fun ν : ℕ => ∑ k ∈ Finset.range (n + 1), a k / ((ν : ℝ) + θ + (k : ℝ)))
      (-(∑ k ∈ Finset.range (n + 1), ∑ l ∈ Finset.range k, a k / ((l : ℝ) + θ))) := by
  rw [hasSum_iff_tendsto_nat_of_summable_norm]
  · have hpartial : ∀ M : ℕ, M ≥ n →
        ∑ ν ∈ Finset.range M, ∑ k ∈ Finset.range (n + 1), a k / ((ν : ℝ) + θ + (k : ℝ)) =
        -(∑ k ∈ Finset.range (n + 1), ∑ l ∈ Finset.range k, a k / ((l : ℝ) + θ)) +
        ∑ k ∈ Finset.range (n + 1), ∑ l ∈ Finset.range k, a k / (((M : ℝ) + (l : ℝ)) + θ) := by
      intro M hM
      rw [Finset.sum_comm]
      have hre : ∀ k ∈ Finset.range (n + 1),
          ∑ ν ∈ Finset.range M, a k / ((ν : ℝ) + θ + (k : ℝ)) =
          (∑ m ∈ Finset.range M, a k / ((m : ℝ) + θ)) -
          (∑ l ∈ Finset.range k, a k / ((l : ℝ) + θ)) +
          (∑ l ∈ Finset.range k, a k / (((M : ℝ) + (l : ℝ)) + θ)) := by
        intro k hk
        have hkle : k ≤ M := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)).trans hM
        have hshift : ∑ ν ∈ Finset.range M, a k / ((ν : ℝ) + θ + (k : ℝ)) =
            ∑ m ∈ Finset.Ico k (M + k), a k / ((m : ℝ) + θ) := by
          apply Finset.sum_bij (fun ν _ => ν + k)
          · intro ν hν; simp only [Finset.mem_range] at hν; simp only [Finset.mem_Ico]; omega
          · intro ν1 _ ν2 _ heq; omega
          · intro m hm; simp only [Finset.mem_Ico] at hm
            exact ⟨m - k, Finset.mem_range.mpr (by omega), by omega⟩
          · intro ν _; push_cast; ring_nf
        have htail : ∑ l ∈ Finset.range k, a k / (((M : ℝ) + (l : ℝ)) + θ) =
            ∑ m ∈ Finset.Ico M (M + k), a k / ((m : ℝ) + θ) := by
          apply Finset.sum_bij (fun l _ => M + l)
          · intro l hl; simp only [Finset.mem_range] at hl; simp only [Finset.mem_Ico]; omega
          · intro l1 _ l2 _ heq; omega
          · intro m hm; simp only [Finset.mem_Ico] at hm
            exact ⟨m - M, Finset.mem_range.mpr (by omega), by omega⟩
          · intro l _; push_cast; ring_nf
        rw [hshift, htail]
        have h1 : Finset.range M = Finset.range k ∪ Finset.Ico k M := by
          ext m; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
        have h1d : Disjoint (Finset.range k) (Finset.Ico k M) := by
          rw [Finset.disjoint_left]; intro m hm1 hm2; simp at hm1 hm2; omega
        have h2 : Finset.Ico k (M + k) = Finset.Ico k M ∪ Finset.Ico M (M + k) := by
          ext m; simp only [Finset.mem_Ico, Finset.mem_union]; omega
        have h2d : Disjoint (Finset.Ico k M) (Finset.Ico M (M + k)) := by
          rw [Finset.disjoint_left]; intro m hm1 hm2; simp at hm1 hm2; omega
        rw [h1, Finset.sum_union h1d, h2, Finset.sum_union h2d]
        ring
      rw [Finset.sum_congr rfl hre, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have hfirst0 : ∑ k ∈ Finset.range (n + 1), ∑ m ∈ Finset.range M, a k / ((m : ℝ) + θ) = 0 := by
        rw [Finset.sum_comm]
        apply Finset.sum_eq_zero
        intro m _
        rw [← Finset.sum_div, hsum0, zero_div]
      rw [hfirst0, zero_sub]
    have hrem : Tendsto (fun M : ℕ =>
        ∑ k ∈ Finset.range (n + 1), ∑ l ∈ Finset.range k, a k / (((M : ℝ) + (l : ℝ)) + θ))
        atTop (nhds 0) := by
      have hzero : (0 : ℝ) = ∑ k ∈ Finset.range (n + 1), ∑ _l ∈ Finset.range k, (0 : ℝ) := by simp
      rw [hzero]
      apply tendsto_finsetSum
      intro k _
      apply tendsto_finsetSum
      intro l _
      have hden : Tendsto (fun M : ℕ => ((M : ℝ) + (l : ℝ)) + θ) atTop atTop :=
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_add tendsto_const_nhds
      simpa using tendsto_const_nhds.div_atTop hden
    set L := -(∑ k ∈ Finset.range (n + 1), ∑ l ∈ Finset.range k, a k / ((l : ℝ) + θ))
    have hlim : Tendsto (fun M : ℕ => L +
        ∑ k ∈ Finset.range (n + 1), ∑ l ∈ Finset.range k, a k / (((M : ℝ) + (l : ℝ)) + θ))
        atTop (nhds (L + 0)) := tendsto_const_nhds.add hrem
    rw [add_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop n] with M hM
    exact (hpartial M hM).symm
  · have hrew : ∀ ν : ℕ, ∑ k ∈ Finset.range (n + 1), a k / ((ν : ℝ) + θ + (k : ℝ)) =
        ∑ k ∈ Finset.range (n + 1), (-(a k * (k : ℝ))) / (((ν : ℝ) + θ) * ((ν : ℝ) + θ + (k : ℝ))) := by
      intro ν
      have h0 : ∑ k ∈ Finset.range (n + 1), a k / ((ν : ℝ) + θ) = 0 := by
        rw [← Finset.sum_div, hsum0, zero_div]
      calc
        ∑ k ∈ Finset.range (n + 1), a k / ((ν : ℝ) + θ + (k : ℝ))
          = (∑ k ∈ Finset.range (n + 1), a k / ((ν : ℝ) + θ + (k : ℝ))) -
            (∑ k ∈ Finset.range (n + 1), a k / ((ν : ℝ) + θ)) := by rw [h0, sub_zero]
        _ = ∑ k ∈ Finset.range (n + 1),
              (a k / ((ν : ℝ) + θ + (k : ℝ)) - a k / ((ν : ℝ) + θ)) := by rw [Finset.sum_sub_distrib]
        _ = _ := by
            apply Finset.sum_congr rfl
            intro k _
            have h1 : (ν : ℝ) + θ ≠ 0 := by positivity
            have h2 : (ν : ℝ) + θ + (k : ℝ) ≠ 0 := by positivity
            field_simp
            ring
    simp_rw [hrew]
    set C := ∑ k ∈ Finset.range (n + 1), |a k| * (k : ℝ)
    have hmaj : Summable (fun ν : ℕ => C * (1 / ((ν : ℝ) + θ) ^ 2)) :=
      (summable_hurwitzZetaNat (by omega) hθ).mul_left C
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun ν => ?_) hmaj
    rw [Real.norm_eq_abs]
    calc
      |∑ k ∈ Finset.range (n + 1), -(a k * (k : ℝ)) / (((ν : ℝ) + θ) * ((ν : ℝ) + θ + (k : ℝ)))|
        ≤ ∑ k ∈ Finset.range (n + 1), |-(a k * (k : ℝ)) / (((ν : ℝ) + θ) * ((ν : ℝ) + θ + (k : ℝ)))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range (n + 1), (|a k| * (k : ℝ)) * (1 / ((ν : ℝ) + θ) ^ 2) := by
          apply Finset.sum_le_sum
          intro k _
          have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
          rw [abs_div, abs_neg, abs_mul, abs_of_nonneg hk0,
              abs_of_pos (by positivity : 0 < ((ν : ℝ) + θ) * ((ν : ℝ) + θ + (k : ℝ))),
              mul_one_div]
          apply div_le_div_of_nonneg_left (by positivity) (by positivity)
          nlinarith
      _ = C * (1 / ((ν : ℝ) + θ) ^ 2) := by rw [← Finset.sum_mul]

/-- Exact shift identity for `hurwitzZetaNat i θ` (`i ≥ 2`). -/
lemma hasSum_hurwitz_shift {i : ℕ} (hi : 2 ≤ i) {θ : ℝ} (hθ : 0 < θ) (k : ℕ) :
    HasSum (fun ν : ℕ => 1 / ((ν : ℝ) + θ + (k : ℝ)) ^ i)
      (hurwitzZetaNat i θ - ∑ l ∈ Finset.range k, 1 / ((l : ℝ) + θ) ^ i) := by
  have hs := (summable_hurwitzZetaNat hi hθ).hasSum
  have h1 := (hasSum_nat_add_iff' k (f := fun m : ℕ => 1 / ((m : ℝ) + θ) ^ i)).mpr hs
  have hfn : (fun ν : ℕ => 1 / ((ν : ℝ) + θ + (k : ℝ)) ^ i) =
      (fun ν : ℕ => 1 / (((ν + k : ℕ) : ℝ) + θ) ^ i) := by
    ext ν; push_cast; ring_nf
  rw [hfn]
  exact h1

/-- Full series evaluation of a single orbit `∑' ν, R_n(ν + θ) * N(ν + θ)` (`paper.tex` Lemma 1). -/
theorem hasSum_orbit_partialFrac {n s : ℕ} (hs : 2 ≤ s) {N : ℚ[X]}
    (hdegN : N = 0 ∨ N.natDegree + 2 ≤ (n + 1) * s) {θ : ℝ} (hθ : 0 < θ) :
    HasSum (fun ν : ℕ => commonKernel n s ((ν : ℝ) + θ) * (N.map (algebraMap ℚ ℝ)).eval ((ν : ℝ) + θ))
      ((∑ i ∈ Finset.Icc 2 s, (∑ k ∈ Finset.range (n + 1), (pfCoeff n s N k i : ℝ)) * hurwitzZetaNat i θ) -
        ∑ k ∈ Finset.range (n + 1), ∑ l ∈ Finset.range k, ∑ i ∈ Finset.Icc 1 s,
          (pfCoeff n s N k i : ℝ) / ((l : ℝ) + θ) ^ i) := by
  have hs0 : 0 < s := by omega
  have hlt : N = 0 ∨ N.natDegree < (n + 1) * s := by
    rcases hdegN with rfl | h; exact Or.inl rfl; exact Or.inr (by omega)
  have hres0 : ∑ k ∈ Finset.range (n + 1), (pfCoeff n s N k 1 : ℝ) = 0 := by
    exact_mod_cast pfCoeff_residue_sum_zero hs0 hdegN
  have hterm : ∀ ν : ℕ,
      commonKernel n s ((ν : ℝ) + θ) * (N.map (algebraMap ℚ ℝ)).eval ((ν : ℝ) + θ) =
      (∑ k ∈ Finset.range (n + 1), (pfCoeff n s N k 1 : ℝ) / ((ν : ℝ) + θ + (k : ℝ))) +
      ∑ i ∈ Finset.Icc 2 s, ∑ k ∈ Finset.range (n + 1),
        (pfCoeff n s N k i : ℝ) * (1 / ((ν : ℝ) + θ + (k : ℝ)) ^ i) := by
    intro ν
    rw [partialFrac_eval_real hs0 hlt (fun k _ => by positivity)]
    rw [Finset.sum_comm]
    have hIcc : Finset.Icc 1 s = insert 1 (Finset.Icc 2 s) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp)]
    congr 1
    · apply Finset.sum_congr rfl; intro k _; rw [pow_one]
    · apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro k _; ring
  simp_rw [hterm]
  have h1 := hasSum_harmonic_shift (fun k => (pfCoeff n s N k 1 : ℝ)) hres0 hθ
  have h2 : HasSum
      (fun ν : ℕ => ∑ i ∈ Finset.Icc 2 s, ∑ k ∈ Finset.range (n + 1),
        (pfCoeff n s N k i : ℝ) * (1 / ((ν : ℝ) + θ + (k : ℝ)) ^ i))
      (∑ i ∈ Finset.Icc 2 s, ∑ k ∈ Finset.range (n + 1),
        (pfCoeff n s N k i : ℝ) * (hurwitzZetaNat i θ - ∑ l ∈ Finset.range k, 1 / ((l : ℝ) + θ) ^ i)) := by
    apply hasSum_sum
    intro i hi
    simp only [Finset.mem_Icc] at hi
    apply hasSum_sum
    intro k _
    exact (hasSum_hurwitz_shift hi.1 hθ k).mul_left _
  convert h1.add h2 using 1
  have hre : ∑ i ∈ Finset.Icc 2 s, ∑ k ∈ Finset.range (n + 1),
      (pfCoeff n s N k i : ℝ) * (hurwitzZetaNat i θ - ∑ l ∈ Finset.range k, 1 / ((l : ℝ) + θ) ^ i) =
      (∑ i ∈ Finset.Icc 2 s, (∑ k ∈ Finset.range (n + 1), (pfCoeff n s N k i : ℝ)) * hurwitzZetaNat i θ) -
      ∑ k ∈ Finset.range (n + 1), ∑ l ∈ Finset.range k, ∑ i ∈ Finset.Icc 2 s,
        (pfCoeff n s N k i : ℝ) / ((l : ℝ) + θ) ^ i := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    congr 1
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    simp_rw [Finset.mul_sum, mul_one_div]
    rw [Finset.sum_comm]
  rw [hre]
  have hhead : ∑ k ∈ Finset.range (n + 1), ∑ l ∈ Finset.range k, ∑ i ∈ Finset.Icc 1 s,
      (pfCoeff n s N k i : ℝ) / ((l : ℝ) + θ) ^ i =
      (∑ k ∈ Finset.range (n + 1), ∑ l ∈ Finset.range k, (pfCoeff n s N k 1 : ℝ) / ((l : ℝ) + θ)) +
      ∑ k ∈ Finset.range (n + 1), ∑ l ∈ Finset.range k, ∑ i ∈ Finset.Icc 2 s,
        (pfCoeff n s N k i : ℝ) / ((l : ℝ) + θ) ^ i := by
    have hIcc : Finset.Icc 1 s = insert 1 (Finset.Icc 2 s) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    simp_rw [hIcc, Finset.sum_insert (by simp : 1 ∉ Finset.Icc 2 s), pow_one, Finset.sum_add_distrib]
  rw [hhead]
  ring

/-! ## Part 4: Ultrametric finite-head clearing (`d_n^s` integrality) -/

private lemma padicValNat_le_of_dvd_pos {p a b : ℕ} [Fact p.Prime] (hb : b ≠ 0) (hd : a ∣ b) :
    padicValNat p a ≤ padicValNat p b := by
  have hp : p.Prime := Fact.out
  by_cases ha : a = 0
  · subst ha; simp
  rw [← Nat.factorization_def a hp, ← Nat.factorization_def b hp]
  exact (Nat.factorization_le_iff_dvd ha hb).mpr hd p

private lemma padicValRat_pow_eq {p : ℕ} [Fact p.Prime] {q : ℚ} (hq : q ≠ 0) (k : ℕ) :
    padicValRat p (q ^ k) = (k : ℤ) * padicValRat p q := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, padicValRat.mul (pow_ne_zero k hq) hq, ih]
    push_cast
    ring

/-- A rational number `q` is an integer iff `0 ≤ padicValRat p q` for every prime `p`. -/
lemma exists_int_of_forall_padicValRat_nonneg {q : ℚ}
    (hq : ∀ p : ℕ, p.Prime → 0 ≤ padicValRat p q) : ∃ z : ℤ, (z : ℚ) = q := by
  by_cases h0 : q = 0
  · exact ⟨0, by simp [h0]⟩
  have hden1 : q.den = 1 := by
    by_contra hne
    have hfac := Nat.exists_prime_and_dvd hne
    rcases hfac with ⟨p, hp, hdvd⟩
    have : Fact p.Prime := ⟨hp⟩
    have hvp := hq p hp
    have hcop : Nat.Coprime q.num.natAbs q.den := q.reduced
    have hndvd_num : ¬ p ∣ q.num.natAbs := fun h => hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd h hdvd)
    have hnum_ne : q.num ≠ 0 := Rat.num_ne_zero.mpr h0
    have hden_ne : q.den ≠ 0 := q.pos.ne'
    have hval : padicValRat p q = (padicValInt p q.num : ℤ) - (padicValNat p q.den : ℤ) := by
      have hqeq : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
      conv_lhs => rw [hqeq]
      rw [padicValRat.div (Int.cast_ne_zero.mpr hnum_ne) (Nat.cast_ne_zero.mpr hden_ne),
          padicValRat.of_int, padicValRat.of_nat]
    have hv_num0 : padicValInt p q.num = 0 := by
      rw [padicValInt, padicValNat.eq_zero_of_not_dvd hndvd_num]
    have hv_den_pos : 0 < padicValNat p q.den :=
      one_le_padicValNat_of_dvd hden_ne hdvd
    omega
  exact ⟨q.num, by rw [← Rat.num_div_den q, hden1]; simp⟩

/-- Helper: `0 ≤ padicValRat p ((d_n)^s * (a / x^i))` when `d_n^(s-i) * a ∈ ℤ` and `v_p(x) ≤ v_p(d_n)`. -/
lemma padicValRat_term_nonneg {p n s i : ℕ} [Fact p.Prime] {a x : ℚ}
    (hi : i ≤ s) (hx : x ≠ 0) (ha : ∃ c : ℤ, (lcmUpTo n : ℚ) ^ (s - i) * a = (c : ℚ))
    (hvx : padicValRat p x ≤ padicValRat p (lcmUpTo n : ℚ)) :
    0 ≤ padicValRat p ((lcmUpTo n : ℚ) ^ s * (a / x ^ i)) := by
  by_cases ha0 : a = 0
  · simp [ha0]
  rcases ha with ⟨c, hc⟩
  have hdpos : (lcmUpTo n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (lcmUpTo_pos n).ne'
  have hc0 : (c : ℚ) ≠ 0 := by rw [← hc]; exact mul_ne_zero (pow_ne_zero _ hdpos) ha0
  have hrew : (lcmUpTo n : ℚ) ^ s * (a / x ^ i) =
      (c : ℚ) * ((lcmUpTo n : ℚ) / x) ^ i := by
    have hpow : (lcmUpTo n : ℚ) ^ s = (lcmUpTo n : ℚ) ^ (s - i) * (lcmUpTo n : ℚ) ^ i := by
      rw [← pow_add, Nat.sub_add_cancel hi]
    rw [hpow, div_pow]
    calc
      (lcmUpTo n : ℚ) ^ (s - i) * (lcmUpTo n : ℚ) ^ i * (a / x ^ i)
        = ((lcmUpTo n : ℚ) ^ (s - i) * a) * ((lcmUpTo n : ℚ) ^ i / x ^ i) := by ring
      _ = (c : ℚ) * ((lcmUpTo n : ℚ) ^ i / x ^ i) := by rw [hc]
  rw [hrew, padicValRat.mul hc0 (pow_ne_zero i (div_ne_zero hdpos hx)),
      padicValRat_pow_eq (div_ne_zero hdpos hx), padicValRat.div hdpos hx, padicValRat.of_int]
  have h1 : (0 : ℤ) ≤ (padicValInt p c : ℤ) := Nat.cast_nonneg _
  have h2 : (0 : ℤ) ≤ (i : ℤ) * (padicValRat p (lcmUpTo n : ℚ) - padicValRat p x) :=
    mul_nonneg (Nat.cast_nonneg i) (sub_nonneg.mpr hvx)
  omega

/-- Helper: `0 ≤ padicValRat p (∑ j ∈ S, f j)` whenever `0 ≤ padicValRat p (f j)` for all `j ∈ S`. -/
lemma padicValRat_sum_nonneg {ι : Type*} {p : ℕ} [Fact p.Prime] (S : Finset ι) (f : ι → ℚ)
    (hf : ∀ j ∈ S, 0 ≤ padicValRat p (f j)) : 0 ≤ padicValRat p (∑ j ∈ S, f j) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.sum_insert ha]
    have h1 := hf a (Finset.mem_insert_self a S)
    have h2 := ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
    by_cases hsum0 : f a + ∑ x ∈ S, f x = 0
    · rw [hsum0, padicValRat.zero]
    · by_cases hfa0 : f a = 0
      · simpa [hfa0] using h2
      · by_cases hS0 : ∑ x ∈ S, f x = 0
        · simpa [hS0] using h1
        · exact le_trans (le_min h1 h2) (padicValRat.min_le_padicValRat_add hsum0)

/-- Finite-head ultrametric clearing (`paper.tex` Lemma 1). -/
theorem finiteHead_dn_integral {n s : ℕ} (hs : 0 < s) {N : ℚ[X]}
    (hdegN : N = 0 ∨ N.natDegree < (n + 1) * s)
    (hNint : ∀ h ≤ n, IsDnIntegral n (N.comp (Polynomial.X - Polynomial.C (h : ℚ))))
    {θ : ℚ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    {k l : ℕ} (hk : k ≤ n) (hlk : l < k)
    (hzero : θ < 1 → N.eval (-(k : ℚ) + (l : ℚ) + θ) = 0) :
    ∃ z : ℤ, (z : ℚ) =
      (lcmUpTo n : ℚ) ^ s * ∑ i ∈ Finset.Icc 1 s, pfCoeff n s N k i / ((l : ℚ) + θ) ^ i := by
  apply exists_int_of_forall_padicValRat_nonneg
  intro p hp
  have : Fact p.Prime := ⟨hp⟩
  by_cases hv : padicValRat p ((l : ℚ) + θ) ≤ padicValRat p (lcmUpTo n : ℚ)
  · rw [Finset.mul_sum]
    apply padicValRat_sum_nonneg
    intro i hi
    simp only [Finset.mem_Icc] at hi
    exact padicValRat_term_nonneg hi.2 (by positivity)
      (pfCoeff_dn_integral hk (hNint k hk)) hv
  · have hθlt : θ < 1 := by
      rcases lt_or_eq_of_le hθ1 with hlt | rfl
      · exact hlt
      · exfalso
        have hdvd : l + 1 ∣ lcmUpTo n := dvd_lcmUpTo (by omega) (by omega)
        have hle : padicValNat p (l + 1) ≤ padicValNat p (lcmUpTo n) :=
          padicValNat_le_of_dvd_pos (lcmUpTo_pos n).ne' hdvd
        have hcast : ((l : ℚ) + 1) = ((l + 1 : ℕ) : ℚ) := by push_cast; rfl
        rw [hcast, padicValRat.of_nat, padicValRat.of_nat] at hv
        exact hv (Int.ofNat_le.mpr hle)
    set t₀ : ℚ := -(k : ℚ) + (l : ℚ) + θ
    have ht₀_ne : ∀ h ∈ Finset.range (n + 1), t₀ + (h : ℚ) ≠ 0 := by
      intro h _ h0
      have hθint : θ = (((k : ℤ) - (l : ℤ) - (h : ℤ) : ℤ) : ℚ) := by
        dsimp [t₀] at h0; push_cast; linarith
      set m : ℤ := (k : ℤ) - (l : ℤ) - (h : ℤ)
      have hm0 : (0 : ℚ) < (m : ℚ) := hθint ▸ hθ0
      have hm1 : (m : ℚ) < 1 := hθint ▸ hθlt
      have hm0Z : (0 : ℤ) < m := by exact_mod_cast hm0
      have hm1Z : m < 1 := by exact_mod_cast hm1
      omega
    have hpf := partialFrac_eval_rat hs hdegN ht₀_ne
    rw [hzero hθlt, mul_zero] at hpf
    have htk : t₀ + (k : ℚ) = (l : ℚ) + θ := by dsimp [t₀]; ring
    have hsplit := Finset.add_sum_erase (Finset.range (n + 1))
      (fun h => ∑ i ∈ Finset.Icc 1 s, pfCoeff n s N h i / (t₀ + (h : ℚ)) ^ i)
      (Finset.mem_range.mpr (by omega : k < n + 1))
    have hrepl : ∑ i ∈ Finset.Icc 1 s, pfCoeff n s N k i / ((l : ℚ) + θ) ^ i =
        -(∑ h ∈ (Finset.range (n + 1)).erase k,
          ∑ i ∈ Finset.Icc 1 s, pfCoeff n s N h i / (t₀ + (h : ℚ)) ^ i) := by
      rw [← htk]
      linarith
    rw [hrepl, mul_neg, padicValRat.neg, Finset.mul_sum]
    apply padicValRat_sum_nonneg
    intro h hh
    simp only [Finset.mem_erase, Finset.mem_range] at hh
    rw [Finset.mul_sum]
    apply padicValRat_sum_nonneg
    intro i hi
    simp only [Finset.mem_Icc] at hi
    have hle : h ≤ n := by omega
    have hv_th : padicValRat p (t₀ + (h : ℚ)) ≤ padicValRat p (lcmUpTo n : ℚ) := by
      have hhk_ne : (((h : ℤ) - (k : ℤ) : ℤ) : ℚ) ≠ 0 := by
        have : (h : ℤ) - (k : ℤ) ≠ 0 := by omega
        exact Int.cast_ne_zero.mpr this
      have hhk_dvd : ((h : ℤ) - (k : ℤ)).natAbs ∣ lcmUpTo n :=
        dvd_lcmUpTo (Int.natAbs_pos.mpr (by omega)) (by omega)
      have hhk_val_le : padicValRat p (((h : ℤ) - (k : ℤ) : ℤ) : ℚ) ≤ padicValRat p (lcmUpTo n : ℚ) := by
        rw [padicValRat.of_int, padicValRat.of_nat, padicValInt]
        exact Int.ofNat_le.mpr (padicValNat_le_of_dvd_pos (lcmUpTo_pos n).ne' hhk_dvd)
      have hstrict : padicValRat p (((h : ℤ) - (k : ℤ) : ℤ) : ℚ) < padicValRat p ((l : ℚ) + θ) :=
        lt_of_le_of_lt hhk_val_le (not_le.mp hv)
      have hsum_eq : t₀ + (h : ℚ) = ((l : ℚ) + θ) + (((h : ℤ) - (k : ℤ) : ℤ) : ℚ) := by
        dsimp [t₀]; push_cast; ring
      rw [hsum_eq, padicValRat.add_eq_min (by rw [← hsum_eq]; exact ht₀_ne h (Finset.mem_range.mpr hh.2))
          (by positivity) hhk_ne (ne_of_gt hstrict)]
      rw [min_eq_right hstrict.le]
      exact hhk_val_le
    exact padicValRat_term_nonneg hi.2 (ht₀_ne h (Finset.mem_range.mpr hh.2))
      (pfCoeff_dn_integral hle (hNint h hle)) hv_th

/-! ## Part 5: Main Integerization Theorem (`paper.tex` Lemma 1) -/

/-- The odd-zeta linear functional `L(Q)` (`paper.tex` equation (2)). -/
def zetaLinearForm (n s : ℕ) (Bset : Finset ℕ) (Θ : ℕ → Finset ℚ)
    (P : ℕ → ℚ[X]) (Q : ℚ[X]) : ℝ :=
  ∑ b ∈ Bset, ∑ θ ∈ Θ b, ∑' ν : ℕ,
    commonKernel n s ((ν : ℝ) + (θ : ℝ)) *
      ((P b).map (algebraMap ℚ ℝ)).eval ((ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2) *
      (((Q.map (algebraMap ℚ ℝ)).eval ((ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2)) +
       ((Q.map (algebraMap ℚ ℝ)).eval (-((ν : ℝ) + (θ : ℝ)) - (n : ℝ) / 2)))

/-- Aggregate polynomial `P_sharp θ = ∑_{b ∈ Bset, θ ∈ Θ b} P_b`. -/
def aggregatePoly (Bset : Finset ℕ) (Θ : ℕ → Finset ℚ) (P : ℕ → ℚ[X]) (θ : ℚ) : ℚ[X] :=
  ∑ b ∈ Bset.filter (fun b => θ ∈ Θ b), P b

/-- Lemma 1 of `paper.tex` (Integerization):
There exists a positive integer `A_s` depending ONLY on `s` and the eliminated odd index set `I`
(independent of `n`, `Bset`, `Θ`, `P`, and `j`) such that `A_s * d_n^s * L(V_j) ∈ ℤ`. -/
theorem integerization_lemma (s : ℕ) (hs_odd : Odd s) (hs3 : 3 ≤ s)
    (I : Finset ℕ)
    (hI_covers : ∀ i ∈ oddIndicesUpTo s, Irrational (zetaNat i) → i ∈ I) :
    ∃ A_s : ℕ, 0 < A_s ∧
      ∀ (n D j : ℕ), Even n → 0 < n →
        ∀ (Bset : Finset ℕ) (Θ : ℕ → Finset ℚ) (J : ℕ → ℕ → ℤ)
          (P : ℕ → ℚ[X]),
        (∀ b ∈ Bset, ∀ θ ∈ Θ b, (0 : ℚ) < θ ∧ θ ≤ 1) →
        (∀ b ∈ Bset, ∀ i ∈ Finset.Icc 2 s,
          ∑ θ ∈ Θ b, hurwitzZetaNat i (θ : ℝ) = (J i b : ℝ) * zetaNat i) →
        (∀ b ∈ Bset, ∃ c : ℕ → ℤ,
          P b = ∑ h ∈ Finset.range (D / 2 + 1), Polynomial.C (c h : ℚ) * basisE n (2 * h)) →
        (∀ i ∈ I, ∑ b ∈ Bset, Polynomial.C (J i b : ℚ) * P b = 0) →
        (∀ θ ∈ Bset.biUnion Θ, θ < 1 → ∀ k ∈ Finset.Icc 1 n,
          (aggregatePoly Bset Θ P θ).eval (-(k : ℚ) + θ + (n : ℚ) / 2) = 0) →
        D + j + 2 ≤ (n + 1) * s →
        ∃ z : ℤ, (A_s : ℝ) * (lcmUpTo n : ℝ) ^ s *
          zetaLinearForm n s Bset Θ P (basisV n j) = (z : ℝ) := by
  set R_idx : Finset ℕ := (oddIndicesUpTo s).filter (fun i => i ∉ I)
  have hrat : ∀ i ∈ R_idx, ∃ q : ℚ, (q : ℝ) = zetaNat i := by
    intro i hi
    simp only [R_idx, Finset.mem_filter] at hi
    have hnot : ¬ Irrational (zetaNat i) := fun hirr => hi.2 (hI_covers i hi.1 hirr)
    rw [Irrational, Set.mem_range, not_exists, not_forall] at hnot
    push Not at hnot
    exact hnot
  choose qVal hqVal using fun (i : R_idx) => hrat i.1 i.2
  let A_s : ℕ := ∏ i : R_idx, (qVal i).den
  have hAs_pos : 0 < A_s := Finset.prod_pos (fun i _ => (qVal i).pos)
  have hAs_clears : ∀ i ∈ R_idx, ∃ z : ℤ, (A_s : ℝ) * zetaNat i = (z : ℝ) := by
    intro i hi
    let idx : R_idx := ⟨i, hi⟩
    have hdvd : (qVal idx).den ∣ A_s := Finset.dvd_prod_of_mem _ (Finset.mem_univ idx)
    rcases hdvd with ⟨m, hm⟩
    refine ⟨(qVal idx).num * (m : ℤ), ?_⟩
    rw [← hqVal idx]
    have hq : ((qVal idx : ℚ) : ℝ) = ((qVal idx).num : ℝ) / ((qVal idx).den : ℝ) := by
      exact_mod_cast (Rat.num_div_den (qVal idx)).symm
    have hden_ne : ((qVal idx).den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (qVal idx).pos.ne'
    rw [hq, hm]
    push_cast
    field_simp
  refine ⟨A_s, hAs_pos, ?_⟩
  intro n D j hn hn0 Bset Θ J P hΘ_range hHurwitz hP_basis hElim hCentral hDeg
  have hs2 : 2 ≤ s := by omega
  have hs0 : 0 < s := by omega
  let shiftP : ℚ[X] := Polynomial.X + Polynomial.C ((n : ℚ) / 2)
  let N : ℕ → ℚ[X] := fun b => (P b).comp shiftP * (basisE n j).comp shiftP
  have hdegV : ∀ m, (basisV n m).natDegree ≤ m := by
    intro m
    unfold basisV
    simp only [hn0.ne', ↓reduceIte]
    refine Polynomial.natDegree_mul_le.trans ?_
    have h1 : (((choosePolyQ n).comp (Polynomial.X + Polynomial.C ((n : ℚ) / 2))) ^ (m / n)).natDegree ≤
        (m / n) * n := by
      refine Polynomial.natDegree_pow_le.trans ?_
      have hc := Polynomial.natDegree_comp_le (p := choosePolyQ n)
        (q := Polynomial.X + Polynomial.C ((n : ℚ) / 2))
      rw [natDegree_choosePolyQ, Polynomial.natDegree_X_add_C, mul_one] at hc
      exact Nat.mul_le_mul_left _ hc
    have h2 : ((choosePolyQ (m % n)).comp (Polynomial.X + Polynomial.C ((n : ℚ) / 2))).natDegree ≤ m % n := by
      have hc := Polynomial.natDegree_comp_le (p := choosePolyQ (m % n))
        (q := Polynomial.X + Polynomial.C ((n : ℚ) / 2))
      rw [natDegree_choosePolyQ, Polynomial.natDegree_X_add_C, mul_one] at hc
      exact hc
    have hdiv := Nat.div_add_mod m n
    nlinarith
  have hdegE : ∀ m, (basisE n m).natDegree ≤ m := by
    intro m
    unfold basisE
    refine Polynomial.natDegree_add_le _ _ |>.trans (max_le (hdegV m) ?_)
    have hc := Polynomial.natDegree_comp_le (p := basisV n m) (q := -Polynomial.X)
    rw [Polynomial.natDegree_neg, Polynomial.natDegree_X, mul_one] at hc
    exact hc.trans (hdegV m)
  have hdegP : ∀ b ∈ Bset, (P b).natDegree ≤ D := by
    intro b hb
    rcases hP_basis b hb with ⟨c, hPb⟩
    rw [hPb]
    refine Polynomial.natDegree_sum_le _ _ |>.trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le D, fun h hh => ?_⟩
    simp only [Finset.mem_range] at hh
    dsimp only [Function.comp_apply]
    exact (Polynomial.natDegree_C_mul_le _ _).trans ((hdegE (2 * h)).trans (by omega))
  have hdegN : ∀ b ∈ Bset, N b = 0 ∨ (N b).natDegree + 2 ≤ (n + 1) * s := by
    intro b hb
    right
    have h1 : ((P b).comp shiftP).natDegree ≤ D :=
      Polynomial.natDegree_comp_le.trans (by rw [Polynomial.natDegree_X_add_C, mul_one]; exact hdegP b hb)
    have h2 : ((basisE n j).comp shiftP).natDegree ≤ j :=
      Polynomial.natDegree_comp_le.trans (by rw [Polynomial.natDegree_X_add_C, mul_one]; exact hdegE j)
    have h3 : (N b).natDegree ≤ ((P b).comp shiftP).natDegree + ((basisE n j).comp shiftP).natDegree :=
      Polynomial.natDegree_mul_le
    omega
  have hNlt : ∀ b ∈ Bset, N b = 0 ∨ (N b).natDegree < (n + 1) * s := by
    intro b hb
    rcases hdegN b hb with h0 | hle; exact Or.inl h0; exact Or.inr (by omega)
  have hNsym : ∀ b ∈ Bset, (N b).comp (Polynomial.C (-(n : ℚ)) - Polynomial.X) = N b := by
    intro b hb
    have hPeven : (P b).comp (-Polynomial.X) = P b := by
      rcases hP_basis b hb with ⟨c, hPb⟩
      rw [hPb, Polynomial.sum_comp]
      apply Finset.sum_congr rfl
      intro h _
      rw [Polynomial.mul_comp, Polynomial.C_comp, basisE_even]
    have hshift_neg : shiftP.comp (Polynomial.C (-(n : ℚ)) - Polynomial.X) = -shiftP := by
      dsimp [shiftP]
      rw [Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp]
      have h2 : (Polynomial.C (-(n : ℚ)) : ℚ[X]) + Polynomial.C ((n : ℚ) / 2) =
          -Polynomial.C ((n : ℚ) / 2) := by
        rw [← Polynomial.C_add, ← Polynomial.C_neg]; congr 1; ring
      linear_combination h2
    dsimp [N]
    rw [Polynomial.mul_comp, Polynomial.comp_assoc, Polynomial.comp_assoc, hshift_neg]
    have h1 : ∀ f : ℚ[X], f.comp (-Polynomial.X) = f → f.comp (-shiftP) = f.comp shiftP := by
      intro f hf
      have : -shiftP = (-Polynomial.X).comp shiftP := by rw [Polynomial.neg_comp, Polynomial.X_comp]
      rw [this, ← Polynomial.comp_assoc, hf]
    rw [h1 (P b) hPeven, h1 (basisE n j) (basisE_even n j)]
  have hNint : ∀ b ∈ Bset, ∀ k ≤ n, IsDnIntegral n ((N b).comp (Polynomial.X - Polynomial.C (k : ℚ))) := by
    intro b hb k _
    have hsc : shiftP.comp (Polynomial.X - Polynomial.C (k : ℚ)) =
        Polynomial.X + Polynomial.C (((-(k : ℤ) : ℤ) : ℚ) + (n : ℚ) / 2) := by
      dsimp [shiftP]
      rw [Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp]
      push_cast; rw [Polynomial.C_add, Polynomial.C_neg]; ring
    dsimp [N]
    rw [Polynomial.mul_comp, Polynomial.comp_assoc, Polynomial.comp_assoc, hsc]
    apply isDnIntegral_mul
    · rcases hP_basis b hb with ⟨c, hPb⟩
      rw [hPb, Polynomial.sum_comp]
      apply isDnIntegral_sum
      intro h _
      rw [Polynomial.mul_comp, Polynomial.C_comp]
      exact isDnIntegral_smul_int (c h) (isDnIntegral_taylor_basisE hn hn0 (2 * h) (-(k : ℤ)))
    · exact isDnIntegral_taylor_basisE hn hn0 j (-(k : ℤ))
  have hLF_eq : zetaLinearForm n s Bset Θ P (basisV n j) =
      (∑ i ∈ Finset.Icc 2 s,
        (∑ b ∈ Bset, (J i b : ℝ) * ∑ k ∈ Finset.range (n + 1), (pfCoeff n s (N b) k i : ℝ)) *
          zetaNat i) -
      ∑ b ∈ Bset, ∑ θ ∈ Θ b, ∑ k ∈ Finset.range (n + 1), ∑ l ∈ Finset.range k,
        ∑ i ∈ Finset.Icc 1 s, (pfCoeff n s (N b) k i : ℝ) / ((l : ℝ) + (θ : ℝ)) ^ i := by
    unfold zetaLinearForm
    have hinner : ∀ b ∈ Bset, ∀ θ ∈ Θ b,
        (∑' ν : ℕ, commonKernel n s ((ν : ℝ) + (θ : ℝ)) *
          ((P b).map (algebraMap ℚ ℝ)).eval ((ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2) *
          (((basisV n j).map (algebraMap ℚ ℝ)).eval ((ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2) +
           ((basisV n j).map (algebraMap ℚ ℝ)).eval (-((ν : ℝ) + (θ : ℝ)) - (n : ℝ) / 2))) =
        (∑ i ∈ Finset.Icc 2 s,
          (∑ k ∈ Finset.range (n + 1), (pfCoeff n s (N b) k i : ℝ)) * hurwitzZetaNat i (θ : ℝ)) -
        ∑ k ∈ Finset.range (n + 1), ∑ l ∈ Finset.range k, ∑ i ∈ Finset.Icc 1 s,
          (pfCoeff n s (N b) k i : ℝ) / ((l : ℝ) + (θ : ℝ)) ^ i := by
      intro b hb θ hθ
      have hθR : (0 : ℝ) < (θ : ℝ) := by exact_mod_cast (hΘ_range b hb θ hθ).1
      have htsum := (hasSum_orbit_partialFrac hs2 (hdegN b hb) hθR).tsum_eq
      convert htsum using 2
      ext ν
      have hN_eval : ((N b).map (algebraMap ℚ ℝ)).eval ((ν : ℝ) + (θ : ℝ)) =
          ((P b).map (algebraMap ℚ ℝ)).eval ((ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2) *
          (((basisV n j).map (algebraMap ℚ ℝ)).eval ((ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2) +
           ((basisV n j).map (algebraMap ℚ ℝ)).eval (-((ν : ℝ) + (θ : ℝ)) - (n : ℝ) / 2)) := by
        dsimp [N, shiftP]
        unfold basisE
        simp only [Polynomial.map_mul, Polynomial.map_comp, Polynomial.map_add, Polynomial.map_neg,
          Polynomial.map_X, Polynomial.map_C, eq_ratCast, Polynomial.eval_mul, Polynomial.eval_comp,
          Polynomial.eval_add, Polynomial.eval_neg, Polynomial.eval_X, Polynomial.eval_C]
        push_cast
        ring_nf
      rw [hN_eval, mul_assoc]
    have hsum1 : ∑ b ∈ Bset, ∑ θ ∈ Θ b,
        (∑' ν : ℕ, commonKernel n s ((ν : ℝ) + (θ : ℝ)) *
          ((P b).map (algebraMap ℚ ℝ)).eval ((ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2) *
          (((basisV n j).map (algebraMap ℚ ℝ)).eval ((ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2) +
           ((basisV n j).map (algebraMap ℚ ℝ)).eval (-((ν : ℝ) + (θ : ℝ)) - (n : ℝ) / 2))) =
        (∑ b ∈ Bset, ∑ θ ∈ Θ b, ∑ i ∈ Finset.Icc 2 s,
          (∑ k ∈ Finset.range (n + 1), (pfCoeff n s (N b) k i : ℝ)) * hurwitzZetaNat i (θ : ℝ)) -
        ∑ b ∈ Bset, ∑ θ ∈ Θ b, ∑ k ∈ Finset.range (n + 1), ∑ l ∈ Finset.range k,
          ∑ i ∈ Finset.Icc 1 s, (pfCoeff n s (N b) k i : ℝ) / ((l : ℝ) + (θ : ℝ)) ^ i := by
      have hcon : ∀ b ∈ Bset, ∑ θ ∈ Θ b,
          (∑' ν : ℕ, commonKernel n s ((ν : ℝ) + (θ : ℝ)) *
            ((P b).map (algebraMap ℚ ℝ)).eval ((ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2) *
            (((basisV n j).map (algebraMap ℚ ℝ)).eval ((ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2) +
             ((basisV n j).map (algebraMap ℚ ℝ)).eval (-((ν : ℝ) + (θ : ℝ)) - (n : ℝ) / 2))) =
          (∑ θ ∈ Θ b, ∑ i ∈ Finset.Icc 2 s,
            (∑ k ∈ Finset.range (n + 1), (pfCoeff n s (N b) k i : ℝ)) * hurwitzZetaNat i (θ : ℝ)) -
          ∑ θ ∈ Θ b, ∑ k ∈ Finset.range (n + 1), ∑ l ∈ Finset.range k,
            ∑ i ∈ Finset.Icc 1 s, (pfCoeff n s (N b) k i : ℝ) / ((l : ℝ) + (θ : ℝ)) ^ i := by
        intro b hb
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl (hinner b hb)
      rw [Finset.sum_congr rfl hcon, Finset.sum_sub_distrib]
    rw [hsum1]
    congr 1
    calc
      ∑ b ∈ Bset, ∑ θ ∈ Θ b, ∑ i ∈ Finset.Icc 2 s,
          (∑ k ∈ Finset.range (n + 1), (pfCoeff n s (N b) k i : ℝ)) * hurwitzZetaNat i (θ : ℝ)
        = ∑ b ∈ Bset, ∑ i ∈ Finset.Icc 2 s,
            (∑ k ∈ Finset.range (n + 1), (pfCoeff n s (N b) k i : ℝ)) *
              (∑ θ ∈ Θ b, hurwitzZetaNat i (θ : ℝ)) := by
            apply Finset.sum_congr rfl; intro b _
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro i _
            rw [Finset.mul_sum]
      _ = ∑ b ∈ Bset, ∑ i ∈ Finset.Icc 2 s,
            ((J i b : ℝ) * ∑ k ∈ Finset.range (n + 1), (pfCoeff n s (N b) k i : ℝ)) * zetaNat i := by
            apply Finset.sum_congr rfl; intro b hb
            apply Finset.sum_congr rfl; intro i hi
            rw [hHurwitz b hb i hi]; ring
      _ = ∑ i ∈ Finset.Icc 2 s,
            (∑ b ∈ Bset, (J i b : ℝ) * ∑ k ∈ Finset.range (n + 1), (pfCoeff n s (N b) k i : ℝ)) *
              zetaNat i := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro i _
            rw [Finset.sum_mul]
  have hzeta_int : ∃ z₁ : ℤ, (z₁ : ℝ) =
      (A_s : ℝ) * (lcmUpTo n : ℝ) ^ s *
        ∑ i ∈ Finset.Icc 2 s,
          (∑ b ∈ Bset, (J i b : ℝ) * ∑ k ∈ Finset.range (n + 1), (pfCoeff n s (N b) k i : ℝ)) *
            zetaNat i := by
    have hterm_int : ∀ i ∈ Finset.Icc 2 s, ∃ zi : ℤ, (zi : ℝ) =
        (A_s : ℝ) * (lcmUpTo n : ℝ) ^ s *
          ((∑ b ∈ Bset, (J i b : ℝ) * ∑ k ∈ Finset.range (n + 1), (pfCoeff n s (N b) k i : ℝ)) *
            zetaNat i) := by
      intro i hi
      simp only [Finset.mem_Icc] at hi
      by_cases hieven : Even i
      · refine ⟨0, ?_⟩
        have h0 : ∀ b ∈ Bset, ∑ k ∈ Finset.range (n + 1), (pfCoeff n s (N b) k i : ℝ) = 0 := by
          intro b hb
          exact_mod_cast pfCoeff_even_sum_zero hn hs_odd (hNlt b hb) (hNsym b hb)
            (Finset.mem_Icc.mpr ⟨by omega, hi.2⟩) hieven
        have hsum0 : ∑ b ∈ Bset, (J i b : ℝ) * ∑ k ∈ Finset.range (n + 1), (pfCoeff n s (N b) k i : ℝ) = 0 :=
          Finset.sum_eq_zero (fun b hb => by rw [h0 b hb, mul_zero])
        rw [hsum0, zero_mul, mul_zero, Int.cast_zero]
      · have hodd : Odd i := Nat.not_even_iff_odd.mp hieven
        have hi3 : 3 ≤ i := by
          rcases hodd with ⟨m, rfl⟩
          omega
        have hi_mem : i ∈ oddIndicesUpTo s := by
          simp only [oddIndicesUpTo, Finset.mem_filter, Finset.mem_Icc]
          exact ⟨⟨hi3, hi.2⟩, hodd⟩
        by_cases hiI : i ∈ I
        · refine ⟨0, ?_⟩
          have hsumN0 : ∑ b ∈ Bset, Polynomial.C (J i b : ℚ) * N b = 0 := by
            have hre : ∑ b ∈ Bset, Polynomial.C (J i b : ℚ) * N b =
                ((∑ b ∈ Bset, Polynomial.C (J i b : ℚ) * P b).comp shiftP) * (basisE n j).comp shiftP := by
              rw [Polynomial.sum_comp, Finset.sum_mul]
              apply Finset.sum_congr rfl
              intro b _
              dsimp [N]
              rw [Polynomial.mul_comp, Polynomial.C_comp, mul_assoc]
            rw [hre, hElim i hiI, Polynomial.zero_comp, zero_mul]
          have hcoeff0 : ∑ b ∈ Bset, (J i b : ℝ) * ∑ k ∈ Finset.range (n + 1), (pfCoeff n s (N b) k i : ℝ) = 0 := by
            have hQ0 : ∑ b ∈ Bset, (J i b : ℚ) * ∑ k ∈ Finset.range (n + 1), pfCoeff n s (N b) k i = 0 := by
              have hswap : ∑ b ∈ Bset, (J i b : ℚ) * ∑ k ∈ Finset.range (n + 1), pfCoeff n s (N b) k i =
                  ∑ k ∈ Finset.range (n + 1), pfCoeff n s (∑ b ∈ Bset, Polynomial.C (J i b : ℚ) * N b) k i := by
                simp_rw [Finset.mul_sum]
                rw [Finset.sum_comm]
                apply Finset.sum_congr rfl
                intro k _
                rw [pfCoeff_sum]
                apply Finset.sum_congr rfl
                intro b _
                rw [pfCoeff_C_mul]
              rw [hswap, hsumN0]
              simp [pfCoeff, laurentPart]
            exact_mod_cast hQ0
          rw [hcoeff0, zero_mul, mul_zero, Int.cast_zero]
        · have hiR : i ∈ R_idx := Finset.mem_filter.mpr ⟨hi_mem, hiI⟩
          rcases hAs_clears i hiR with ⟨zZeta, hzZeta⟩
          have hbk_int : ∀ b ∈ Bset, ∀ k ∈ Finset.range (n + 1),
              ∃ c : ℤ, (lcmUpTo n : ℝ) ^ s * ((J i b : ℝ) * (pfCoeff n s (N b) k i : ℝ)) = (c : ℝ) := by
            intro b hb k hk
            have hkle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
            rcases pfCoeff_dn_integral hkle (hNint b hb k hkle) (i := i) with ⟨c0, hc0⟩
            refine ⟨(J i b) * (lcmUpTo n : ℤ) ^ i * c0, ?_⟩
            have hc0R : (lcmUpTo n : ℝ) ^ (s - i) * (pfCoeff n s (N b) k i : ℝ) = (c0 : ℝ) := by
              exact_mod_cast hc0
            have hpow : (lcmUpTo n : ℝ) ^ s = (lcmUpTo n : ℝ) ^ i * (lcmUpTo n : ℝ) ^ (s - i) := by
              rw [← pow_add, Nat.add_sub_cancel' hi.2]
            push_cast
            rw [hpow]
            calc
              (lcmUpTo n : ℝ) ^ i * (lcmUpTo n : ℝ) ^ (s - i) * ((J i b : ℝ) * (pfCoeff n s (N b) k i : ℝ))
                = (J i b : ℝ) * (lcmUpTo n : ℝ) ^ i * ((lcmUpTo n : ℝ) ^ (s - i) * (pfCoeff n s (N b) k i : ℝ)) := by ring
              _ = (J i b : ℝ) * (lcmUpTo n : ℝ) ^ i * (c0 : ℝ) := by rw [hc0R]
          choose cbk hcbk using fun (b : Bset) (k : Finset.range (n + 1)) => hbk_int b.1 b.2 k.1 k.2
          refine ⟨(∑ b : Bset, ∑ k : Finset.range (n + 1), cbk b k) * zZeta, ?_⟩
          have hsum_eq : (lcmUpTo n : ℝ) ^ s *
              (∑ b ∈ Bset, (J i b : ℝ) * ∑ k ∈ Finset.range (n + 1), (pfCoeff n s (N b) k i : ℝ)) =
              ((∑ b : Bset, ∑ k : Finset.range (n + 1), cbk b k : ℤ) : ℝ) := by
            rw [Finset.mul_sum]
            push_cast
            rw [← Finset.sum_attach Bset]
            apply Finset.sum_congr rfl
            intro b _
            rw [← Finset.sum_attach (Finset.range (n + 1)), Finset.mul_sum, Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro k _
            exact hcbk b k
          rw [Int.cast_mul, ← hsum_eq, ← hzZeta]
          ring
    choose zI hzI using fun (i : Finset.Icc 2 s) => hterm_int i.1 i.2
    refine ⟨∑ i : Finset.Icc 2 s, zI i, ?_⟩
    rw [Finset.mul_sum, ← Finset.sum_attach (Finset.Icc 2 s)]
    push_cast
    exact Finset.sum_congr rfl (fun i _ => hzI i)
  set U := Bset.biUnion Θ
  have hhead_group :
      ∑ b ∈ Bset, ∑ θ ∈ Θ b, ∑ k ∈ Finset.range (n + 1), ∑ l ∈ Finset.range k,
        ∑ i ∈ Finset.Icc 1 s, (pfCoeff n s (N b) k i : ℝ) / ((l : ℝ) + (θ : ℝ)) ^ i =
      ∑ θ ∈ U, ∑ k ∈ Finset.range (n + 1), ∑ l ∈ Finset.range k,
        ∑ i ∈ Finset.Icc 1 s,
          (pfCoeff n s ((aggregatePoly Bset Θ P θ).comp shiftP * (basisE n j).comp shiftP) k i : ℝ) /
            ((l : ℝ) + (θ : ℝ)) ^ i := by
    have hswap : ∀ f : ℕ → ℚ → ℝ,
        ∑ b ∈ Bset, ∑ θ ∈ Θ b, f b θ =
        ∑ θ ∈ U, ∑ b ∈ Bset.filter (fun b => θ ∈ Θ b), f b θ := by
      intro f
      have h1 : ∀ b ∈ Bset, ∑ θ ∈ Θ b, f b θ =
          ∑ θ ∈ U, if θ ∈ Θ b then f b θ else 0 := by
        intro b hb
        rw [← Finset.sum_filter]
        apply Finset.sum_congr
        · ext θ
          simp only [Finset.mem_filter, U, Finset.mem_biUnion]
          exact ⟨fun h => ⟨⟨b, hb, h⟩, h⟩, fun h => h.2⟩
        · intro _ _; rfl
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro θ _
      rw [Finset.sum_filter]
    rw [hswap]
    apply Finset.sum_congr rfl
    intro θ _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro l _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_div]
    congr 1
    have hpoly_eq : (aggregatePoly Bset Θ P θ).comp shiftP * (basisE n j).comp shiftP =
        ∑ b ∈ Bset.filter (fun b => θ ∈ Θ b), N b := by
      unfold aggregatePoly
      rw [Polynomial.sum_comp, Finset.sum_mul]
    rw [hpoly_eq, pfCoeff_sum]
    push_cast
    rfl
  have hhead_int : ∃ z₂ : ℤ, (z₂ : ℝ) =
      (lcmUpTo n : ℝ) ^ s *
        ∑ θ ∈ U, ∑ k ∈ Finset.range (n + 1), ∑ l ∈ Finset.range k,
          ∑ i ∈ Finset.Icc 1 s,
            (pfCoeff n s ((aggregatePoly Bset Θ P θ).comp shiftP * (basisE n j).comp shiftP) k i : ℝ) /
              ((l : ℝ) + (θ : ℝ)) ^ i := by
    have hterm : ∀ θ ∈ U, ∀ k ∈ Finset.range (n + 1), ∀ l ∈ Finset.range k,
        ∃ z : ℤ, (z : ℝ) = (lcmUpTo n : ℝ) ^ s *
          ∑ i ∈ Finset.Icc 1 s,
            (pfCoeff n s ((aggregatePoly Bset Θ P θ).comp shiftP * (basisE n j).comp shiftP) k i : ℝ) /
              ((l : ℝ) + (θ : ℝ)) ^ i := by
      intro θ hθ k hk l hl
      have hkle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hlk : l < k := Finset.mem_range.mp hl
      rcases Finset.mem_biUnion.mp hθ with ⟨b₀, hb₀, hθb₀⟩
      have hθ_rg := hΘ_range b₀ hb₀ θ hθb₀
      set Nθ := (aggregatePoly Bset Θ P θ).comp shiftP * (basisE n j).comp shiftP
      have hNθ_eq : Nθ = ∑ b ∈ Bset.filter (fun b => θ ∈ Θ b), N b := by
        dsimp [Nθ]; unfold aggregatePoly; rw [Polynomial.sum_comp, Finset.sum_mul]
      have hNθ_lt : Nθ = 0 ∨ Nθ.natDegree < (n + 1) * s := by
        right
        rw [hNθ_eq]
        refine (Polynomial.natDegree_sum_le _ _).trans_lt ?_
        rw [Finset.fold_max_lt]
        refine ⟨by positivity, fun b hb => ?_⟩
        rw [Finset.mem_filter] at hb
        dsimp only [Function.comp_apply]
        rcases hNlt b hb.1 with h0 | hlt
        · rw [h0, Polynomial.natDegree_zero]; positivity
        · exact hlt
      have hNθ_int : ∀ h ≤ n, IsDnIntegral n (Nθ.comp (Polynomial.X - Polynomial.C (h : ℚ))) := by
        intro h hh
        rw [hNθ_eq, Polynomial.sum_comp]
        apply isDnIntegral_sum
        intro b hb
        rw [Finset.mem_filter] at hb
        exact hNint b hb.1 h hh
      have hNθ_zero : θ < 1 → Nθ.eval (-(k : ℚ) + (l : ℚ) + θ) = 0 := by
        intro hθlt
        dsimp [Nθ, shiftP]
        rw [Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_add,
            Polynomial.eval_X, Polynomial.eval_C]
        have hkl_mem : k - l ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have hz := hCentral θ hθ hθlt (k - l) hkl_mem
        have harg : -(((k - l : ℕ) : ℚ)) + θ + (n : ℚ) / 2 =
            (-(k : ℚ) + (l : ℚ) + θ) + (n : ℚ) / 2 := by
          rw [Nat.cast_sub hlk.le]; ring
        rw [harg] at hz
        rw [hz, zero_mul]
      rcases finiteHead_dn_integral hs0 hNθ_lt hNθ_int hθ_rg.1 hθ_rg.2 hkle hlk hNθ_zero with ⟨z, hz⟩
      refine ⟨z, ?_⟩
      exact_mod_cast hz
    choose zkl hzkl using fun (θ : U) (k : Finset.range (n + 1)) (l : Finset.range k.1) =>
      hterm θ.1 θ.2 k.1 k.2 l.1 l.2
    refine ⟨∑ θ : U, ∑ k : Finset.range (n + 1), ∑ l : Finset.range k.1, zkl θ k l, ?_⟩
    rw [Finset.mul_sum, ← Finset.sum_attach U]
    push_cast
    apply Finset.sum_congr rfl
    intro θ _
    rw [Finset.mul_sum, ← Finset.sum_attach (Finset.range (n + 1))]
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.mul_sum, ← Finset.sum_attach (Finset.range k.1)]
    apply Finset.sum_congr rfl
    intro l _
    exact hzkl θ k l
  rcases hzeta_int with ⟨z₁, hz₁⟩
  rcases hhead_int with ⟨z₂, hz₂⟩
  refine ⟨z₁ - (A_s : ℤ) * z₂, ?_⟩
  rw [hLF_eq, mul_sub, hhead_group, ← hz₁]
  push_cast
  have h2 : (A_s : ℝ) * (lcmUpTo n : ℝ) ^ s *
      ∑ θ ∈ U, ∑ k ∈ Finset.range (n + 1), ∑ l ∈ Finset.range k,
        ∑ i ∈ Finset.Icc 1 s,
          (pfCoeff n s ((aggregatePoly Bset Θ P θ).comp shiftP * (basisE n j).comp shiftP) k i : ℝ) /
            ((l : ℝ) + (θ : ℝ)) ^ i = (A_s : ℝ) * (z₂ : ℝ) := by
    rw [mul_assoc, ← hz₂]
  rw [h2]

end OddZetaCount
