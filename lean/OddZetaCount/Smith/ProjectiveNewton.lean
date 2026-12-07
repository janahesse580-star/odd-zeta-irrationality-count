import OddZetaCount.BinomialKernel
import OddZetaCount.SiegelBounds
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

/-!
# Projective Coordinate Transform and Even Newton Basis (`advances/growth-order.tex` §1–2)

Formalizes the foundational algebraic tools of `advances/growth-order.tex`:
1. `projTransform D c f`: the integral projective coordinate transform
   `(T_D f)(Z) = Z^D f(c + 1/Z)`, together with the exact evaluation identity
   `b^D f(a/b) = q^D (T_D f)(b/q)` for `q = a - c * b ≠ 0` and degree-`≤ D` invertibility.
2. `evenNewtonDen j` (`δ_0 = 1`, `δ_j = (2j)!/2` for `j ≥ 1`) and `evenNewtonPoly j`
   (`ψ_j(Y) = δ_j⁻¹ ∏_{0 ≤ k < j} (Y - k^2)`):
   - Exact binomial identity `ψ_j(x^2) = choose(x + j, 2j) + choose(x + j - 1, 2j)` for `j ≥ 1`.
   - Integer-valuedness at all integer squares `m^2`.
   - Unit-triangularity at `x = 0, 1, ..., D`: `ψ_j(m^2) = 0` for `m < j` and `ψ_j(j^2) = 1`.
   - Exact recurrence `Y * ψ_j(Y) = j^2 * ψ_j(Y) + (δ_{j+1} / δ_j) * ψ_{j+1}(Y)`.
3. Abstract module-filtration degree convexity (`filtration_degree_convexity`):
   `F(j - 1) - 2 F(j) + F(j + 1) ≥ -u * min(P, v_p(δ_{j+1} / δ_j))`.

Zero `sorry`, zero `native_decide`, zero custom axioms.
-/

noncomputable section
set_option autoImplicit false

namespace OddZetaCount.Smith

open Finset BigOperators Polynomial

/-! ## Part 1: Integral Projective Coordinate Transform `T_D` -/

/-- Projective coordinate transform `(T_D f)(Z) = Z^D f(c + 1/Z)` on polynomials of degree `≤ D`. -/
def projTransform (D : ℕ) (c : ℚ) (f : ℚ[X]) : ℚ[X] :=
  ∑ k ∈ Finset.range (D + 1),
    Polynomial.C (f.coeff k) * (Polynomial.C c * Polynomial.X + 1) ^ k * Polynomial.X ^ (D - k)

lemma natDegree_projTransform_le (D : ℕ) (c : ℚ) (f : ℚ[X]) :
    (projTransform D c f).natDegree ≤ D := by
  unfold projTransform
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le D, fun k hk => ?_⟩
  simp only [Finset.mem_range] at hk
  dsimp only [Function.comp_apply]
  refine Polynomial.natDegree_mul_le.trans ?_
  have h1 : (Polynomial.C (f.coeff k) * (Polynomial.C c * Polynomial.X + 1) ^ k).natDegree ≤ k := by
    refine (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_pow_le.trans ?_)
    have hlin : (Polynomial.C c * Polynomial.X + 1).natDegree ≤ 1 :=
      (Polynomial.natDegree_add_le _ _).trans (max_le
        ((Polynomial.natDegree_C_mul_le _ _).trans (by rw [Polynomial.natDegree_X])) (by simp))
    exact (Nat.mul_le_mul_left k hlin).trans (by simp)
  have h2 : (Polynomial.X ^ (D - k) : ℚ[X]).natDegree ≤ D - k := Polynomial.natDegree_X_pow_le _
  omega

/-- Exact projective evaluation identity (`advances/growth-order.tex` §1):
For `q = a - c * b ≠ 0`, `b ≠ 0`, and `f.natDegree ≤ D`,
`b^D * f(a / b) = q^D * (T_D f)(b / q)`. -/
theorem projTransform_eval {D : ℕ} {c a b : ℚ} {f : ℚ[X]}
    (hf : f.natDegree ≤ D) (hb : b ≠ 0) (hq : a - c * b ≠ 0) :
    b ^ D * f.eval (a / b) = (a - c * b) ^ D * (projTransform D c f).eval (b / (a - c * b)) := by
  set q := a - c * b
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hf)]
  unfold projTransform
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  simp only [Finset.mem_range] at hk
  have hlin : c * (b / q) + 1 = a / q := by
    have hq' : q ≠ 0 := hq
    rw [← mul_div_assoc, eq_div_iff hq', add_mul, div_mul_cancel₀ _ hq', one_mul]
    dsimp [q]; ring
  rw [hlin]
  have hD : D = k + (D - k) := by omega
  have hlhs : b ^ D * (f.coeff k * (a / b) ^ k) = f.coeff k * a ^ k * b ^ (D - k) := by
    conv_lhs => rw [hD, pow_add, div_pow]
    have hbk : b ^ k ≠ 0 := pow_ne_zero k hb
    field_simp [hbk]
  have hrhs : q ^ D * (f.coeff k * (a / q) ^ k * (b / q) ^ (D - k)) = f.coeff k * a ^ k * b ^ (D - k) := by
    have h1 : q ^ D = q ^ k * q ^ (D - k) := by conv_lhs => rw [hD]; exact pow_add q k (D - k)
    rw [h1, div_pow, div_pow]
    have hqk : q ^ k ≠ 0 := pow_ne_zero k hq
    have hqdk : q ^ (D - k) ≠ 0 := pow_ne_zero (D - k) hq
    field_simp [hqk, hqdk]
  rw [hlhs, hrhs]

/-- `projTransform D c` is injective on `{f : f.natDegree ≤ D}` (in fact a linear automorphism). -/
theorem projTransform_injOn (D : ℕ) (c : ℚ) {f g : ℚ[X]}
    (hf : f.natDegree ≤ D) (hg : g.natDegree ≤ D)
    (heq : projTransform D c f = projTransform D c g) : f = g := by
  have hdiff : ∀ k : ℕ, f.eval (c + ((k : ℚ) + 1)) = g.eval (c + ((k : ℚ) + 1)) := by
    intro k
    have hq : (c + ((k : ℚ) + 1)) - c * 1 ≠ 0 := by
      have : (0 : ℚ) < (k : ℚ) + 1 := by positivity
      linarith
    have h1 := projTransform_eval (D := D) (c := c) (a := c + ((k : ℚ) + 1)) (b := 1) hf one_ne_zero hq
    have h2 := projTransform_eval (D := D) (c := c) (a := c + ((k : ℚ) + 1)) (b := 1) hg one_ne_zero hq
    rw [heq] at h1
    simpa using h1.trans h2.symm
  by_contra hne
  have hsub : f - g ≠ 0 := sub_ne_zero.mpr hne
  have hdeg : (f - g).natDegree ≤ D := (Polynomial.natDegree_sub_le f g).trans (max_le hf hg)
  let R : Finset ℚ := (Finset.range (D + 1)).image (fun k : ℕ => c + ((k : ℚ) + 1))
  have hR_card : R.card = D + 1 := by
    dsimp [R]
    rw [Finset.card_image_of_injective _ (fun k₁ k₂ h => by exact_mod_cast (by linarith : (k₁ : ℚ) = (k₂ : ℚ))),
        Finset.card_range]
  have hR_sub : R ⊆ (f - g).roots.toFinset := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hsub, Polynomial.IsRoot.def, Polynomial.eval_sub,
        hdiff k, sub_self]
  have hle := (Finset.card_le_card hR_sub).trans ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _))
  omega

/-! ## Part 2: Even Integer-Valued Newton Basis `ψ_j(Y)` (`advances/growth-order.tex` §2) -/

/-- Normalization denominator `δ_0 = 1`, `δ_j = (2j)! / 2` for `j ≥ 1`. -/
def evenNewtonDen (j : ℕ) : ℕ :=
  if j = 0 then 1 else Nat.factorial (2 * j) / 2

lemma two_mul_evenNewtonDen {j : ℕ} (hj : 1 ≤ j) :
    2 * evenNewtonDen j = Nat.factorial (2 * j) := by
  unfold evenNewtonDen
  have hj0 : j ≠ 0 := by omega
  simp only [hj0, ↓reduceIte]
  have h2 : 2 ∣ Nat.factorial (2 * j) := Nat.dvd_factorial (by norm_num) (by omega)
  exact Nat.mul_div_cancel' h2

lemma evenNewtonDen_pos (j : ℕ) : 0 < evenNewtonDen j := by
  by_cases hj : j = 0
  · subst hj; simp [evenNewtonDen]
  · have h := two_mul_evenNewtonDen (by omega : 1 ≤ j)
    have hfac := Nat.factorial_pos (2 * j)
    omega

lemma evenNewtonDen_dvd_succ (j : ℕ) : evenNewtonDen j ∣ evenNewtonDen (j + 1) := by
  by_cases hj : j = 0
  · subst hj; simp [evenNewtonDen]
  · have h1 := two_mul_evenNewtonDen (by omega : 1 ≤ j)
    have h2 := two_mul_evenNewtonDen (by omega : 1 ≤ j + 1)
    have hdvd : Nat.factorial (2 * j) ∣ Nat.factorial (2 * (j + 1)) :=
      Nat.factorial_dvd_factorial (by omega)
    rw [← h1, ← h2] at hdvd
    exact (Nat.mul_dvd_mul_iff_left two_pos).mp hdvd

lemma evenNewtonDen_ratio (j : ℕ) :
    evenNewtonDen (j + 1) / evenNewtonDen j = if j = 0 then 1 else (2 * j + 1) * (2 * j + 2) := by
  by_cases hj : j = 0
  · subst hj; simp [evenNewtonDen, Nat.factorial]
  · simp only [hj, ↓reduceIte]
    have hpos := evenNewtonDen_pos j
    have h1 := two_mul_evenNewtonDen (by omega : 1 ≤ j)
    have h2 := two_mul_evenNewtonDen (by omega : 1 ≤ j + 1)
    have hfac : Nat.factorial (2 * (j + 1)) = (2 * j + 2) * ((2 * j + 1) * Nat.factorial (2 * j)) := by
      rw [show 2 * (j + 1) = (2 * j + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
    have hmul : evenNewtonDen (j + 1) = evenNewtonDen j * ((2 * j + 1) * (2 * j + 2)) := by
      have h2m : 2 * evenNewtonDen (j + 1) = 2 * (evenNewtonDen j * ((2 * j + 1) * (2 * j + 2))) := by
        rw [h2, hfac, ← h1]; ring
      omega
    rw [hmul, Nat.mul_div_cancel_left _ hpos]

/-- Even Newton basis polynomial `ψ_j(Y) = δ_j⁻¹ ∏_{0 ≤ k < j} (Y - k^2)` in `ℚ[X]`. -/
def evenNewtonPoly (j : ℕ) : ℚ[X] :=
  Polynomial.C (1 / (evenNewtonDen j : ℚ)) *
    ∏ k ∈ Finset.range j, (Polynomial.X - Polynomial.C ((k : ℚ) ^ 2))

lemma natDegree_evenNewtonPoly (j : ℕ) : (evenNewtonPoly j).natDegree = j := by
  unfold evenNewtonPoly
  have hne : (1 / (evenNewtonDen j : ℚ)) ≠ 0 :=
    one_div_ne_zero (Nat.cast_ne_zero.mpr (evenNewtonDen_pos j).ne')
  rw [Polynomial.natDegree_C_mul hne, Polynomial.natDegree_prod_of_monic]
  · rw [Finset.sum_congr rfl (fun (k : ℕ) _ => Polynomial.natDegree_X_sub_C ((k : ℚ) ^ 2))]
    simp
  · intro k _; exact Polynomial.monic_X_sub_C _

/-- Exact binomial identity (`advances/growth-order.tex` §2):
for every `j ≥ 1` and `x : ℚ`,
`ψ_j(x^2) = choose(x + j, 2j) + choose(x + j - 1, 2j)`. -/
theorem evenNewtonPoly_eval_sq {j : ℕ} (hj : 1 ≤ j) (x : ℚ) :
    (evenNewtonPoly j).eval (x ^ 2) =
      (choosePolyQ (2 * j)).eval (x + (j : ℚ)) + (choosePolyQ (2 * j)).eval (x + (j : ℚ) - 1) := by
  unfold evenNewtonPoly choosePolyQ fallingPolyQ
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_sub,
    Polynomial.eval_X]
  have hden : (evenNewtonDen j : ℚ) = (Nat.factorial (2 * j) : ℚ) / 2 := by
    have h := two_mul_evenNewtonDen hj
    have hQ : (2 : ℚ) * (evenNewtonDen j : ℚ) = (Nat.factorial (2 * j) : ℚ) := by exact_mod_cast h
    linarith
  have hfac_ne : (Nat.factorial (2 * j) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  -- Factor out the common `2 * j - 1` middle factors `∏_{u=1}^{2j-1} (x + j - u) = x * ∏_{k=1}^{j-1} (x^2 - k^2)`:
  have hmid : ∏ u ∈ Finset.range (2 * j - 1), (x + (j : ℚ) - 1 - (u : ℚ)) =
      x * ∏ k ∈ Finset.Ico 1 j, (x ^ 2 - (k : ℚ) ^ 2) := by
    -- Pair `u = j - 1 - k` (factor `x + k`) and `u = j - 1 + k` (factor `x - k`), plus `u = j - 1` (factor `x`)!
    have hsplit : Finset.range (2 * j - 1) =
        insert (j - 1) ((Finset.Ico 1 j).image (fun k => j - 1 - k) ∪ (Finset.Ico 1 j).image (fun k => j - 1 + k)) := by
      ext u
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_Ico]
      constructor
      · intro hu
        by_cases h1 : u = j - 1
        · exact Or.inl h1
        · right
          by_cases h2 : u < j - 1
          · left; exact ⟨j - 1 - u, ⟨by omega, by omega⟩, by omega⟩
          · right; exact ⟨u - (j - 1), ⟨by omega, by omega⟩, by omega⟩
      · rintro (rfl | ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩) <;> omega
    have hnotmem : j - 1 ∉ (Finset.Ico 1 j).image (fun k => j - 1 - k) ∪ (Finset.Ico 1 j).image (fun k => j - 1 + k) := by
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_Ico]; rintro (⟨k, hk, h⟩ | ⟨k, hk, h⟩) <;> omega
    have hdisj : Disjoint ((Finset.Ico 1 j).image (fun k => j - 1 - k)) ((Finset.Ico 1 j).image (fun k => j - 1 + k)) := by
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      simp only [Finset.mem_image, Finset.mem_Ico] at hu1 hu2
      rcases hu1 with ⟨k₁, hk₁, rfl⟩; rcases hu2 with ⟨k₂, hk₂, h⟩; omega
    rw [hsplit, Finset.prod_insert hnotmem, Finset.prod_union hdisj]
    have hcenter : x + (j : ℚ) - 1 - ((j - 1 : ℕ) : ℚ) = x := by
      rw [Nat.cast_sub hj, Nat.cast_one]; ring
    rw [hcenter]
    congr 1
    rw [Finset.prod_image (fun k₁ hk₁ k₂ hk₂ h => by simp only [Finset.mem_coe, Finset.mem_Ico] at hk₁ hk₂; omega),
        Finset.prod_image (fun k₁ hk₁ k₂ hk₂ h => by simp only [Finset.mem_coe, Finset.mem_Ico] at hk₁ hk₂; omega),
        ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro k hk
    simp only [Finset.mem_Ico] at hk
    rw [Nat.cast_sub (by omega : k ≤ j - 1), Nat.cast_sub hj, Nat.cast_add, Nat.cast_sub hj, Nat.cast_one]
    ring
  have hprod1 : ∏ u ∈ Finset.range (2 * j), (x + (j : ℚ) - (u : ℚ)) =
      (x + (j : ℚ)) * ∏ u ∈ Finset.range (2 * j - 1), (x + (j : ℚ) - 1 - (u : ℚ)) := by
    rw [show 2 * j = (2 * j - 1) + 1 by omega, Finset.prod_range_succ']
    simp only [Nat.cast_zero, sub_zero, Nat.cast_add, Nat.cast_one]
    rw [mul_comm]
    congr 1
    apply Finset.prod_congr rfl; intro u _; ring
  have hprod2 : ∏ u ∈ Finset.range (2 * j), (x + (j : ℚ) - 1 - (u : ℚ)) =
      (∏ u ∈ Finset.range (2 * j - 1), (x + (j : ℚ) - 1 - (u : ℚ))) * (x - (j : ℚ)) := by
    rw [show 2 * j = (2 * j - 1) + 1 by omega, Finset.prod_range_succ]
    congr 1
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * j), Nat.cast_mul, Nat.cast_two, Nat.cast_one]
    ring
  have hLHS_prod : ∏ k ∈ Finset.range j, (x ^ 2 - (k : ℚ) ^ 2) =
      x ^ 2 * ∏ k ∈ Finset.Ico 1 j, (x ^ 2 - (k : ℚ) ^ 2) := by
    have hrg : Finset.range j = insert 0 (Finset.Ico 1 j) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hrg, Finset.prod_insert (by simp)]
    simp
  rw [hprod1, hprod2, hmid, hLHS_prod, hden]
  field_simp [hfac_ne]
  ring

/-- `choosePolyQ r` takes integer values at every integer `m : ℤ`. -/
lemma choosePolyQ_eval_int (r : ℕ) (m : ℤ) :
    ∃ z : ℤ, (choosePolyQ r).eval (m : ℚ) = (z : ℚ) := by
  have h := rowClearMul_clears_choosePolyQ (d₀ := 1) one_pos r m
  have hrc : rowClearMul 1 r = 1 := by unfold rowClearMul; simp
  simpa [hrc] using h

/-- Integer-valuedness of `evenNewtonPoly j` at every integer square `m^2`. -/
theorem evenNewtonPoly_eval_int_sq (j : ℕ) (m : ℤ) :
    ∃ z : ℤ, (evenNewtonPoly j).eval ((m : ℚ) ^ 2) = (z : ℚ) := by
  by_cases hj : j = 0
  · subst hj; refine ⟨1, ?_⟩; simp [evenNewtonPoly, evenNewtonDen]
  · rw [evenNewtonPoly_eval_sq (by omega : 1 ≤ j) (m : ℚ)]
    rcases choosePolyQ_eval_int (2 * j) (m + (j : ℤ)) with ⟨z1, hz1⟩
    rcases choosePolyQ_eval_int (2 * j) (m + (j : ℤ) - 1) with ⟨z2, hz2⟩
    refine ⟨z1 + z2, ?_⟩
    push_cast at hz1 hz2 ⊢
    rw [hz1, hz2]

/-- Unit-triangularity of `evenNewtonPoly`: `ψ_j(m^2) = 0` for `m < j` and `ψ_j(j^2) = 1`. -/
theorem evenNewtonPoly_eval_nat_sq_lt {m j : ℕ} (hmj : m < j) :
    (evenNewtonPoly j).eval ((m : ℚ) ^ 2) = 0 := by
  unfold evenNewtonPoly
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_sub,
    Polynomial.eval_X]
  rw [Finset.prod_eq_zero (Finset.mem_range.mpr hmj) (sub_self _), mul_zero]

theorem evenNewtonPoly_eval_nat_sq_diag (j : ℕ) :
    (evenNewtonPoly j).eval ((j : ℚ) ^ 2) = 1 := by
  by_cases hj : j = 0
  · subst hj; simp [evenNewtonPoly, evenNewtonDen]
  · rw [evenNewtonPoly_eval_sq (by omega : 1 ≤ j) (j : ℚ)]
    have h1 : (choosePolyQ (2 * j)).eval ((j : ℚ) + (j : ℚ)) = 1 := by
      unfold choosePolyQ fallingPolyQ
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_sub,
        Polynomial.eval_X]
      have hprod : ∏ u ∈ Finset.range (2 * j), ((j : ℚ) + (j : ℚ) - (u : ℚ)) =
          (Nat.factorial (2 * j) : ℚ) := by
        rw [← Finset.prod_range_reflect (fun u => (j : ℚ) + (j : ℚ) - (u : ℚ)) (2 * j)]
        have hfac : (Nat.factorial (2 * j) : ℚ) = ∏ u ∈ Finset.range (2 * j), ((u : ℚ) + 1) := by
          have := factorial_eq_prod_range (2 * j)
          exact_mod_cast this
        rw [hfac]
        apply Finset.prod_congr rfl
        intro u hu
        simp only [Finset.mem_range] at hu
        rw [Nat.cast_sub (by omega : u ≤ 2 * j - 1), Nat.cast_sub (by omega : 1 ≤ 2 * j),
            Nat.cast_mul, Nat.cast_two, Nat.cast_one]
        ring
      rw [hprod, one_div_mul_cancel (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))]
    have h2 : (choosePolyQ (2 * j)).eval ((j : ℚ) + (j : ℚ) - 1) = 0 := by
      unfold choosePolyQ fallingPolyQ
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_sub,
        Polynomial.eval_X]
      have hmem : 2 * j - 1 ∈ Finset.range (2 * j) := Finset.mem_range.mpr (by omega)
      have hz : (j : ℚ) + (j : ℚ) - 1 - ((2 * j - 1 : ℕ) : ℚ) = 0 := by
        rw [Nat.cast_sub (by omega : 1 ≤ 2 * j), Nat.cast_mul, Nat.cast_two, Nat.cast_one]; ring
      rw [Finset.prod_eq_zero hmem hz, mul_zero]
    rw [h1, h2, add_zero]

/-- Exact Newton recurrence (`advances/growth-order.tex` §2):
`X * ψ_j = j^2 * ψ_j + (δ_{j+1} / δ_j) * ψ_{j+1}`. -/
theorem X_mul_evenNewtonPoly (j : ℕ) :
    Polynomial.X * evenNewtonPoly j =
      Polynomial.C ((j : ℚ) ^ 2) * evenNewtonPoly j +
        Polynomial.C ((evenNewtonDen (j + 1) / evenNewtonDen j : ℕ) : ℚ) * evenNewtonPoly (j + 1) := by
  unfold evenNewtonPoly
  have hdvd := evenNewtonDen_dvd_succ j
  have hcast : ((evenNewtonDen (j + 1) / evenNewtonDen j : ℕ) : ℚ) =
      (evenNewtonDen (j + 1) : ℚ) / (evenNewtonDen j : ℚ) := by
    rw [Nat.cast_div hdvd (Nat.cast_ne_zero.mpr (evenNewtonDen_pos j).ne')]
  rw [hcast, Finset.prod_range_succ]
  have h1 : Polynomial.C ((evenNewtonDen (j + 1) : ℚ) / (evenNewtonDen j : ℚ)) *
      (Polynomial.C (1 / (evenNewtonDen (j + 1) : ℚ)) *
        ((∏ k ∈ Finset.range j, (Polynomial.X - Polynomial.C ((k : ℚ) ^ 2))) *
          (Polynomial.X - Polynomial.C ((j : ℚ) ^ 2)))) =
      Polynomial.C (1 / (evenNewtonDen j : ℚ)) *
        ((∏ k ∈ Finset.range j, (Polynomial.X - Polynomial.C ((k : ℚ) ^ 2))) *
          (Polynomial.X - Polynomial.C ((j : ℚ) ^ 2))) := by
    rw [← mul_assoc, ← Polynomial.C_mul]
    congr 2
    have hne := Nat.cast_ne_zero (R := ℚ).mpr (evenNewtonDen_pos (j + 1)).ne'
    field_simp [hne]
  rw [h1]
  ring

/-! ## Part 3: Degree-Convexity Inequality (`advances/growth-order.tex` §1) -/

/-- Abstract degree-convexity inequality for filtered lengths (`advances/growth-order.tex` §1):
if the step drops `Δ_j = F(j) - F(j + 1)` satisfy `Δ_j ≤ Δ_{j-1} + c_j` (because multiplication
by the diagonal node operator maps one step quotient into the next with cokernel length at most
`c_j = u * min(P, v_p(δ_{j+1} / δ_j))`), then
`F(j - 1) - 2 F(j) + F(j + 1) ≥ -u * min(P, v_p(δ_{j+1} / δ_j))`. -/
theorem filtration_degree_convexity (F : ℕ → ℤ) {u P p j : ℕ} (_hj : 1 ≤ j)
    (hstep : F j - F (j + 1) ≤ (F (j - 1) - F j) +
      ((u * min P (padicValNat p (evenNewtonDen (j + 1) / evenNewtonDen j)) : ℕ) : ℤ)) :
    F (j - 1) - 2 * F j + F (j + 1) ≥
      -(((u * min P (padicValNat p (evenNewtonDen (j + 1) / evenNewtonDen j)) : ℕ) : ℤ)) := by
  linarith

end OddZetaCount.Smith
