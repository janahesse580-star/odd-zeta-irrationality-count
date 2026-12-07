import OddZetaCount.Casoratian
import OddZetaCount.Integerization
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# Cauchy Transforms and Shift Elimination (`paper.tex` Section 3, Part 1)

Establishes the analytic-algebraic shift identity for the two-sided discrete Cauchy transform:
1. `risingFacC`, `commonKernelC`, `centeredKernelC`, `shiftPolyA`, `shiftPolyB`, and the exact
   shift relation `A(z) * R_hat(z + 1) = B_*(z) * R_hat(z)`.
2. `summable_kernel_poly_pow`, `cauchyOrbit`, `cauchyFb`, `cauchyF`, and the difference-quotient
   identity `cauchyF_eq_sum_P_mul_cauchyFb_add_poly`.
3. `orbitDiscrepancyPoly` (`deg T₀ = 2 * |U|`) and `shift_cauchyOrbit_eq_poly`.
4. `shiftMultiplier` (`deg M_j ≤ k * (2 * s + 2 * |U|)`) and the main polynomial shift identity
   `shift_elimination_eq_poly`: `∑_{j=0}^k q_tilde_j(z) * M_j(z) * F(z + j) = C(z)`.
-/

noncomputable section
set_option autoImplicit false

namespace OddZetaCount

open Finset BigOperators Polynomial Filter Complex

lemma eval_map_rat_complex (P : ℚ[X]) (x : ℝ) :
    (P.map (algebraMap ℚ ℂ)).eval (x : ℂ) = (((P.map (algebraMap ℚ ℝ)).eval x : ℝ) : ℂ) := by
  have h1 : P.map (algebraMap ℚ ℂ) = (P.map (algebraMap ℚ ℝ)).map (algebraMap ℝ ℂ) := by
    rw [Polynomial.map_map]; rfl
  rw [h1]
  exact Polynomial.eval_map_apply (algebraMap ℝ ℂ) x

/-! ## Part 1: Complex centered kernel and shift polynomials -/

/-- Rising factorial `(z)_m = ∏_{k=0}^{m-1} (z + k)` on `ℂ`. -/
def risingFacC (z : ℂ) (m : ℕ) : ℂ :=
  ∏ k ∈ Finset.range m, (z + (k : ℂ))

/-- Common kernel `R_n(z) = (n!)^s / (z)_{n+1}^s` on `ℂ`. -/
def commonKernelC (n s : ℕ) (z : ℂ) : ℂ :=
  ((Nat.factorial n : ℂ) ^ s) / (risingFacC z (n + 1)) ^ s

/-- Centered kernel `R_hat(z) = R_n(z - n/2)` on `ℂ`. -/
def centeredKernelC (n s : ℕ) (z : ℂ) : ℂ :=
  commonKernelC n s (z - (n : ℂ) / 2)

/-- Shift polynomial `A(X) = (X + n/2 + 1)^s` in `ℚ[X]`. -/
def shiftPolyA (n s : ℕ) : ℚ[X] :=
  (Polynomial.X + Polynomial.C ((n : ℚ) / 2 + 1)) ^ s

/-- Shift polynomial `B_*(X) = (X - n/2)^s` in `ℚ[X]`. -/
def shiftPolyB (n s : ℕ) : ℚ[X] :=
  (Polynomial.X - Polynomial.C ((n : ℚ) / 2)) ^ s

lemma risingFacC_ofReal (t : ℝ) (m : ℕ) :
    risingFacC (t : ℂ) m = (risingFac t m : ℂ) := by
  unfold risingFacC risingFac
  push_cast
  rfl

lemma commonKernelC_ofReal (n s : ℕ) (t : ℝ) :
    commonKernelC n s (t : ℂ) = (commonKernel n s t : ℂ) := by
  unfold commonKernelC commonKernel
  rw [risingFacC_ofReal]
  push_cast
  rfl

lemma centeredKernelC_ofReal (n s : ℕ) (x : ℝ) :
    centeredKernelC n s (x : ℂ) = (centeredKernel n s x : ℂ) := by
  unfold centeredKernelC centeredKernel
  rw [← commonKernelC_ofReal]
  push_cast
  rfl

lemma risingFacC_shift (z : ℂ) (n : ℕ) :
    (z + (n : ℂ) / 2 + 1) * risingFacC (z - (n : ℂ) / 2) (n + 1) =
      (z - (n : ℂ) / 2) * risingFacC (z + 1 - (n : ℂ) / 2) (n + 1) := by
  unfold risingFacC
  rw [Finset.prod_range_succ' (fun k => z - (n : ℂ) / 2 + (k : ℂ)) n,
      Finset.prod_range_succ (fun k => z + 1 - (n : ℂ) / 2 + (k : ℂ)) n]
  simp only [Nat.cast_zero, add_zero, Nat.cast_add, Nat.cast_one]
  have hprod : ∏ k ∈ Finset.range n, (z - (n : ℂ) / 2 + ((k : ℂ) + 1)) =
      ∏ k ∈ Finset.range n, (z + 1 - (n : ℂ) / 2 + (k : ℂ)) := by
    apply Finset.prod_congr rfl; intro k _; ring
  rw [hprod]
  ring

/-- Core shift identity on `ℂ`: `A(z) * R_hat(z + 1) = B_*(z) * R_hat(z)`. -/
theorem shiftA_mul_centeredKernelC (n s : ℕ) (z : ℂ)
    (h1 : risingFacC (z - (n : ℂ) / 2) (n + 1) ≠ 0)
    (h2 : risingFacC (z + 1 - (n : ℂ) / 2) (n + 1) ≠ 0) :
    ((shiftPolyA n s).map (algebraMap ℚ ℂ)).eval z * centeredKernelC n s (z + 1) =
      ((shiftPolyB n s).map (algebraMap ℚ ℂ)).eval z * centeredKernelC n s z := by
  unfold shiftPolyA shiftPolyB centeredKernelC commonKernelC
  simp only [Polynomial.map_pow, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_X,
    Polynomial.map_C, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C, eq_ratCast]
  push_cast
  have hrf := congr_arg (fun w : ℂ => w ^ s) (risingFacC_shift z n)
  rw [mul_pow, mul_pow] at hrf
  have hp1 : risingFacC (z - (n : ℂ) / 2) (n + 1) ^ s ≠ 0 := pow_ne_zero s h1
  have hp2 : risingFacC (z + 1 - (n : ℂ) / 2) (n + 1) ^ s ≠ 0 := pow_ne_zero s h2
  rw [mul_div_assoc', mul_div_assoc', div_eq_div_iff hp2 hp1]
  have hadd : z + ((n : ℂ) / 2 + 1) = z + (n : ℂ) / 2 + 1 := by ring
  rw [hadd]
  linear_combination ((Nat.factorial n : ℂ) ^ s) * hrf

/-- Real version at grid points `t = ν + θ` (`t > 1`):
`A(t + n/2 - 1) * R_n(t) = B_*(t + n/2 - 1) * R_n(t - 1)`. -/
lemma shiftA_mul_commonKernel_real (n s : ℕ) {t : ℝ} (ht : 1 < t) :
    ((shiftPolyA n s).map (algebraMap ℚ ℝ)).eval (t + (n : ℝ) / 2 - 1) * commonKernel n s t =
      ((shiftPolyB n s).map (algebraMap ℚ ℝ)).eval (t + (n : ℝ) / 2 - 1) * commonKernel n s (t - 1) := by
  have h1 : risingFacC (((t + (n : ℝ) / 2 - 1 : ℝ) : ℂ) - (n : ℂ) / 2) (n + 1) ≠ 0 := by
    have hre : ((t + (n : ℝ) / 2 - 1 : ℝ) : ℂ) - (n : ℂ) / 2 = ((t - 1 : ℝ) : ℂ) := by push_cast; ring
    rw [hre, risingFacC_ofReal, Complex.ofReal_ne_zero]
    unfold risingFac
    exact ne_of_gt (Finset.prod_pos (fun k _ => by have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith))
  have h2 : risingFacC (((t + (n : ℝ) / 2 - 1 : ℝ) : ℂ) + 1 - (n : ℂ) / 2) (n + 1) ≠ 0 := by
    have hre : ((t + (n : ℝ) / 2 - 1 : ℝ) : ℂ) + 1 - (n : ℂ) / 2 = (t : ℂ) := by push_cast; ring
    rw [hre, risingFacC_ofReal, Complex.ofReal_ne_zero]
    unfold risingFac
    exact ne_of_gt (Finset.prod_pos (fun k _ => by have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith))
  have hC := shiftA_mul_centeredKernelC n s ((t + (n : ℝ) / 2 - 1 : ℝ) : ℂ) h1 h2
  have hk1 : centeredKernelC n s (((t + (n : ℝ) / 2 - 1 : ℝ) : ℂ) + 1) = (commonKernel n s t : ℂ) := by
    unfold centeredKernelC
    rw [← commonKernelC_ofReal]
    congr 1; push_cast; ring
  have hk2 : centeredKernelC n s ((t + (n : ℝ) / 2 - 1 : ℝ) : ℂ) = (commonKernel n s (t - 1) : ℂ) := by
    unfold centeredKernelC
    rw [← commonKernelC_ofReal]
    congr 1; push_cast; ring
  rw [eval_map_rat_complex, eval_map_rat_complex, hk1, hk2] at hC
  exact_mod_cast hC

/-- Exact negative-branch shift identity at `t > 0`:
`A(-(t + 1 + n/2)) * R_n(t) = B_*(-(t + 1 + n/2)) * R_n(t + 1)`. -/
lemma shiftA_mul_commonKernel_neg_real (n s : ℕ) {t : ℝ} (ht : 0 < t) :
    ((shiftPolyA n s).map (algebraMap ℚ ℝ)).eval (-(t + 1 + (n : ℝ) / 2)) * commonKernel n s t =
      ((shiftPolyB n s).map (algebraMap ℚ ℝ)).eval (-(t + 1 + (n : ℝ) / 2)) * commonKernel n s (t + 1) := by
  unfold shiftPolyA shiftPolyB commonKernel risingFac
  simp only [Polynomial.map_pow, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_X,
    Polynomial.map_C, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C, eq_ratCast]
  push_cast
  have h1 : -(t + 1 + (n : ℝ) / 2) + ((n : ℝ) / 2 + 1) = -t := by ring
  have h2 : -(t + 1 + (n : ℝ) / 2) - (n : ℝ) / 2 = -(t + (n : ℝ) + 1) := by ring
  rw [h1, h2]
  have hprod : t * ∏ k ∈ Finset.range (n + 1), (t + 1 + (k : ℝ)) =
      (t + (n : ℝ) + 1) * ∏ k ∈ Finset.range (n + 1), (t + (k : ℝ)) := by
    rw [Finset.prod_range_succ' (fun k => t + (k : ℝ)) n,
        Finset.prod_range_succ (fun k => t + 1 + (k : ℝ)) n]
    simp only [Nat.cast_zero, add_zero, Nat.cast_add, Nat.cast_one]
    have hinner : ∏ k ∈ Finset.range n, (t + 1 + (k : ℝ)) =
        ∏ k ∈ Finset.range n, (t + ((k : ℝ) + 1)) := by
      apply Finset.prod_congr rfl; intro k _; ring
    rw [hinner]
    ring
  have hne1 : (∏ k ∈ Finset.range (n + 1), (t + (k : ℝ))) ^ s ≠ 0 :=
    pow_ne_zero s (ne_of_gt (Finset.prod_pos (fun k _ => by positivity)))
  have hne2 : (∏ k ∈ Finset.range (n + 1), (t + 1 + (k : ℝ))) ^ s ≠ 0 :=
    pow_ne_zero s (ne_of_gt (Finset.prod_pos (fun k _ => by positivity)))
  have hpow := congr_arg (fun w : ℝ => (-w) ^ s) hprod
  have hlhs : (-(t * ∏ k ∈ Finset.range (n + 1), (t + 1 + (k : ℝ)))) ^ s =
      (-t) ^ s * (∏ k ∈ Finset.range (n + 1), (t + 1 + (k : ℝ))) ^ s := by
    rw [← neg_mul, mul_pow]
  have hrhs : (-((t + (n : ℝ) + 1) * ∏ k ∈ Finset.range (n + 1), (t + (k : ℝ)))) ^ s =
      (-(t + (n : ℝ) + 1)) ^ s * (∏ k ∈ Finset.range (n + 1), (t + (k : ℝ))) ^ s := by
    rw [← neg_mul, mul_pow]
  rw [hlhs, hrhs] at hpow
  rw [mul_div_assoc', mul_div_assoc', div_eq_div_iff hne1 hne2]
  linear_combination ((Nat.factorial n : ℝ) ^ s) * hpow

/-! ## Part 2: Elementary decay bounds and summability of Cauchy transforms -/

/-- Upper bound `0 < commonKernel n s t ≤ (n!)^s / t^((n+1)*s)` for `t > 0`. -/
lemma commonKernel_le_pow_inv (n s : ℕ) {t : ℝ} (ht : 0 < t) :
    0 < commonKernel n s t ∧
      commonKernel n s t ≤ (Nat.factorial n : ℝ) ^ s / t ^ ((n + 1) * s) := by
  have hrf_ge : ∀ m : ℕ, t ^ m ≤ risingFac t m := by
    intro m
    induction m with
    | zero => simp [risingFac]
    | succ m ih =>
      unfold risingFac at ih ⊢
      rw [pow_succ, Finset.prod_range_succ]
      exact mul_le_mul ih (by linarith [Nat.cast_nonneg (α := ℝ) m]) ht.le
        (Finset.prod_nonneg (fun k _ => by positivity))
  have hrf_pos : 0 < risingFac t (n + 1) := lt_of_lt_of_le (pow_pos ht _) (hrf_ge (n + 1))
  refine ⟨div_pos (pow_pos (Nat.cast_pos.mpr (Nat.factorial_pos n)) s) (pow_pos hrf_pos s), ?_⟩
  unfold commonKernel
  rw [pow_mul]
  exact div_le_div_of_nonneg_left (by positivity) (pow_pos (pow_pos ht _) _)
    (pow_le_pow_left₀ (pow_nonneg ht.le _) (hrf_ge (n + 1)) s)

/-- Polynomial evaluation bound `|P(x)| ≤ C * (1 + |x|)^D` for `deg P ≤ D`. -/
lemma poly_abs_eval_le (P : ℚ[X]) {D : ℕ} (hD : P.natDegree ≤ D) (x : ℝ) :
    |(P.map (algebraMap ℚ ℝ)).eval x| ≤
      (∑ m ∈ Finset.range (D + 1), |(P.coeff m : ℝ)|) * (1 + |x|) ^ D := by
  have hdeg : (P.map (algebraMap ℚ ℝ)).natDegree ≤ D :=
    Polynomial.natDegree_map_le.trans hD
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg)]
  calc
    |∑ m ∈ Finset.range (D + 1), (P.map (algebraMap ℚ ℝ)).coeff m * x ^ m|
      ≤ ∑ m ∈ Finset.range (D + 1), |(P.map (algebraMap ℚ ℝ)).coeff m * x ^ m| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ m ∈ Finset.range (D + 1), |(P.coeff m : ℝ)| * (1 + |x|) ^ D := by
        apply Finset.sum_le_sum
        intro m hm
        simp only [Finset.mem_range] at hm
        rw [Polynomial.coeff_map, eq_ratCast, abs_mul, abs_pow]
        have h1 : |x| ^ m ≤ (1 + |x|) ^ m :=
          pow_le_pow_left₀ (abs_nonneg x) (by linarith) m
        have h2 : (1 + |x|) ^ m ≤ (1 + |x|) ^ D :=
          pow_le_pow_right₀ (by linarith [abs_nonneg x]) (by omega)
        exact mul_le_mul_of_nonneg_left (h1.trans h2) (abs_nonneg _)
    _ = (∑ m ∈ Finset.range (D + 1), |(P.coeff m : ℝ)|) * (1 + |x|) ^ D := by
        rw [← Finset.sum_mul]

/-- Absolute summability of `R_n(ν + θ) * |P(ν + θ + n/2)| * (ν + θ + n/2)^m` whenever
`deg P + m + 2 ≤ (n + 1) * s`. -/
lemma summable_kernel_poly_pow {n s D m : ℕ} {P : ℚ[X]} (hP : P.natDegree ≤ D)
    (hdeg : D + m + 2 ≤ (n + 1) * s) {θ : ℝ} (hθ : 0 < θ) :
    Summable (fun ν : ℕ =>
      commonKernel n s ((ν : ℝ) + θ) *
        |(P.map (algebraMap ℚ ℝ)).eval ((ν : ℝ) + θ + (n : ℝ) / 2)| *
        ((ν : ℝ) + θ + (n : ℝ) / 2) ^ m) := by
  set K : ℝ := 1 + (1 + (n : ℝ) / 2) / θ
  set e : ℕ := (n + 1) * s - D - m - 2
  have hmaj : Summable (fun ν : ℕ =>
      ((Nat.factorial n : ℝ) ^ s * (∑ r ∈ Finset.range (D + 1), |(P.coeff r : ℝ)|) * K ^ (D + m) *
        (θ ^ e)⁻¹) *
      (1 / ((ν : ℝ) + θ) ^ 2)) :=
    (summable_hurwitzZetaNat (by omega) hθ).mul_left _
  refine Summable.of_nonneg_of_le (fun ν => by
    have hk := (commonKernel_le_pow_inv n s (by positivity : 0 < (ν : ℝ) + θ)).1
    positivity) (fun ν => ?_) hmaj
  set t := (ν : ℝ) + θ
  have ht : 0 < t := by positivity
  have ht_ge : θ ≤ t := by dsimp [t]; linarith [Nat.cast_nonneg (α := ℝ) ν]
  have hkt := (commonKernel_le_pow_inv n s ht).2
  have hpoly := poly_abs_eval_le P hP (t + (n : ℝ) / 2)
  have h1x : 1 + |t + (n : ℝ) / 2| ≤ K * t := by
    rw [abs_of_pos (by positivity : 0 < t + (n : ℝ) / 2)]
    dsimp [K]
    have hdiv : (1 + (n : ℝ) / 2) / θ * t ≥ 1 + (n : ℝ) / 2 := by
      have : 1 ≤ t / θ := (one_le_div hθ).mpr ht_ge
      have hnonneg : 0 ≤ 1 + (n : ℝ) / 2 := by positivity
      calc
        (1 + (n : ℝ) / 2) / θ * t = (1 + (n : ℝ) / 2) * (t / θ) := by ring
        _ ≥ (1 + (n : ℝ) / 2) * 1 := mul_le_mul_of_nonneg_left this hnonneg
        _ = 1 + (n : ℝ) / 2 := mul_one _
    linarith
  have htm : t + (n : ℝ) / 2 ≤ K * t := by
    have habs : t + (n : ℝ) / 2 = |t + (n : ℝ) / 2| := (abs_of_pos (by positivity)).symm
    linarith
  have hpow_le : (1 + |t + (n : ℝ) / 2|) ^ D * (t + (n : ℝ) / 2) ^ m ≤ K ^ (D + m) * t ^ (D + m) := by
    calc
      (1 + |t + (n : ℝ) / 2|) ^ D * (t + (n : ℝ) / 2) ^ m
        ≤ (K * t) ^ D * (K * t) ^ m := mul_le_mul (pow_le_pow_left₀ (by positivity) h1x D)
            (pow_le_pow_left₀ (by positivity) htm m) (by positivity) (by positivity)
      _ = K ^ (D + m) * t ^ (D + m) := by rw [mul_pow, mul_pow, pow_add, pow_add]; ring
  have he_eq : (n + 1) * s = D + m + 2 + e := by omega
  have hte : θ ^ e ≤ t ^ e := pow_le_pow_left₀ hθ.le ht_ge e
  have hmain : commonKernel n s t * |(P.map (algebraMap ℚ ℝ)).eval (t + (n : ℝ) / 2)| * (t + (n : ℝ) / 2) ^ m ≤
      ((Nat.factorial n : ℝ) ^ s / t ^ ((n + 1) * s)) *
        ((∑ r ∈ Finset.range (D + 1), |(P.coeff r : ℝ)|) * (K ^ (D + m) * t ^ (D + m))) := by
    have h1 := mul_le_mul hkt hpoly (abs_nonneg _) (by positivity)
    have h2 := mul_le_mul_of_nonneg_right h1 (pow_nonneg (show 0 ≤ t + (n : ℝ) / 2 by positivity) m)
    refine h2.trans ?_
    have h3 : ((Nat.factorial n : ℝ) ^ s / t ^ ((n + 1) * s)) *
        ((∑ r ∈ Finset.range (D + 1), |(P.coeff r : ℝ)|) * (1 + |t + (n : ℝ) / 2|) ^ D) *
        (t + (n : ℝ) / 2) ^ m =
        ((Nat.factorial n : ℝ) ^ s / t ^ ((n + 1) * s)) *
        ((∑ r ∈ Finset.range (D + 1), |(P.coeff r : ℝ)|) *
          ((1 + |t + (n : ℝ) / 2|) ^ D * (t + (n : ℝ) / 2) ^ m)) := by ring
    rw [h3]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hpow_le (Finset.sum_nonneg (fun _ _ => abs_nonneg _)))
      (by positivity)
  refine hmain.trans ?_
  rw [he_eq, pow_add, pow_add]
  have hdiv_le : t ^ (D + m) / (t ^ (D + m) * t ^ 2 * t ^ e) ≤ (θ ^ e)⁻¹ * (1 / t ^ 2) := by
    have h1 : t ^ (D + m) / (t ^ (D + m) * t ^ 2 * t ^ e) = (t ^ e)⁻¹ * (1 / t ^ 2) := by
      field_simp
    rw [h1]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ (pow_pos hθ e) hte) (by positivity)
  have hSnonneg : 0 ≤ ∑ r ∈ Finset.range (D + 1), |(P.coeff r : ℝ)| :=
    Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hKpos : 0 < K := by positivity
  calc
    (Nat.factorial n : ℝ) ^ s / (t ^ (D + m) * t ^ 2 * t ^ e) *
        ((∑ r ∈ Finset.range (D + 1), |(P.coeff r : ℝ)|) * (K ^ (D + m) * t ^ (D + m)))
      = ((Nat.factorial n : ℝ) ^ s * (∑ r ∈ Finset.range (D + 1), |(P.coeff r : ℝ)|) * K ^ (D + m)) *
          (t ^ (D + m) / (t ^ (D + m) * t ^ 2 * t ^ e)) := by ring
    _ ≤ ((Nat.factorial n : ℝ) ^ s * (∑ r ∈ Finset.range (D + 1), |(P.coeff r : ℝ)|) * K ^ (D + m)) *
          ((θ ^ e)⁻¹ * (1 / t ^ 2)) :=
        mul_le_mul_of_nonneg_left hdiv_le (by positivity)
    _ = ((Nat.factorial n : ℝ) ^ s * (∑ r ∈ Finset.range (D + 1), |(P.coeff r : ℝ)|) * K ^ (D + m) *
          (θ ^ e)⁻¹) * (1 / t ^ 2) := by ring

/-! ## Part 3: Cauchy transforms and difference-quotient identity -/

/-- Two-sided Cauchy transform of a single orbit `θ`. -/
def cauchyOrbit (n s : ℕ) (θ : ℝ) (z : ℂ) : ℂ :=
  ∑' ν : ℕ, (commonKernel n s ((ν : ℝ) + θ) : ℂ) *
    (1 / (z - (((ν : ℝ) + θ + (n : ℝ) / 2 : ℝ) : ℂ)) +
     1 / (z + (((ν : ℝ) + θ + (n : ℝ) / 2 : ℝ) : ℂ)))

/-- Cauchy transform for denominator `b`. -/
def cauchyFb (n s : ℕ) (Θ : ℕ → Finset ℚ) (b : ℕ) (z : ℂ) : ℂ :=
  ∑ θ ∈ Θ b, cauchyOrbit n s (θ : ℝ) z

/-- Weighted two-sided Cauchy transform `F(z)`. -/
def cauchyF (n s : ℕ) (Bset : Finset ℕ) (Θ : ℕ → Finset ℚ) (P : ℕ → ℚ[X]) (z : ℂ) : ℂ :=
  ∑ b ∈ Bset, ∑ θ ∈ Θ b, ∑' ν : ℕ,
    ((commonKernel n s ((ν : ℝ) + (θ : ℝ)) *
      ((P b).map (algebraMap ℚ ℝ)).eval ((ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2) : ℝ) : ℂ) *
    (1 / (z - (((ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2 : ℝ) : ℂ)) +
     1 / (z + (((ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2 : ℝ) : ℂ)))

lemma norm_two_sided_cauchy_le (z : ℂ) (x : ℝ) (hx : ‖z‖ + 1 ≤ x) :
    ‖1 / (z - (x : ℂ)) + 1 / (z + (x : ℂ))‖ ≤ 2 := by
  have hx0 : 0 ≤ x := le_trans (by positivity) hx
  have h1 : 1 ≤ ‖z - (x : ℂ)‖ := by
    have := norm_sub_norm_le (x : ℂ) z
    rw [norm_sub_rev, Complex.norm_real, Real.norm_of_nonneg hx0] at this
    linarith
  have h2 : 1 ≤ ‖z + (x : ℂ)‖ := by
    have := norm_sub_norm_le (x : ℂ) (-z)
    rw [sub_neg_eq_add, add_comm, norm_neg, Complex.norm_real, Real.norm_of_nonneg hx0] at this
    linarith
  calc
    ‖1 / (z - (x : ℂ)) + 1 / (z + (x : ℂ))‖
      ≤ ‖1 / (z - (x : ℂ))‖ + ‖1 / (z + (x : ℂ))‖ := norm_add_le _ _
    _ = 1 / ‖z - (x : ℂ)‖ + 1 / ‖z + (x : ℂ)‖ := by simp
    _ ≤ 1 / 1 + 1 / 1 := add_le_add (one_div_le_one_div_of_le zero_lt_one h1)
        (one_div_le_one_div_of_le zero_lt_one h2)
    _ = 2 := by norm_num

lemma summable_cauchy_term {n s D : ℕ} {P : ℚ[X]} (hP : P.natDegree ≤ D)
    (hdeg : D + 2 ≤ (n + 1) * s) {θ : ℝ} (hθ : 0 < θ) (z : ℂ) :
    Summable (fun ν : ℕ =>
      ((commonKernel n s ((ν : ℝ) + θ) *
        ((P.map (algebraMap ℚ ℝ)).eval ((ν : ℝ) + θ + (n : ℝ) / 2)) : ℝ) : ℂ) *
      (1 / (z - (((ν : ℝ) + θ + (n : ℝ) / 2 : ℝ) : ℂ)) +
       1 / (z + (((ν : ℝ) + θ + (n : ℝ) / 2 : ℝ) : ℂ)))) := by
  have hbase := (summable_kernel_poly_pow (m := 0) hP (by omega) hθ).mul_left 2
  rw [← summable_norm_iff]
  set N : ℕ := Nat.ceil (‖z‖ + 1)
  have hN : ∀ ν ≥ N, ‖z‖ + 1 ≤ (ν : ℝ) + θ + (n : ℝ) / 2 := by
    intro ν hν
    have h1 : ‖z‖ + 1 ≤ (ν : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hν)
    linarith [Nat.cast_nonneg (α := ℝ) n]
  rw [← summable_nat_add_iff N]
  have hbaseN := (summable_nat_add_iff N).mpr hbase
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun ν => ?_) hbaseN
  have hkt : 0 < commonKernel n s (((ν + N : ℕ) : ℝ) + θ) :=
    (commonKernel_le_pow_inv n s (by positivity)).1
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hkt]
  have hle := norm_two_sided_cauchy_le z (((ν + N : ℕ) : ℝ) + θ + (n : ℝ) / 2)
    (hN (ν + N) (Nat.le_add_left N ν))
  have hmul := mul_le_mul_of_nonneg_left hle
    (mul_nonneg hkt.le (abs_nonneg ((P.map (algebraMap ℚ ℝ)).eval (((ν + N : ℕ) : ℝ) + θ + (n : ℝ) / 2))))
  simpa [pow_zero, mul_one, mul_comm, mul_left_comm, mul_assoc] using hmul

lemma poly_diff_quotient (Q : ℚ[X]) {D : ℕ} (hD : Q.natDegree ≤ D) (z x : ℂ) :
    (Q.map (algebraMap ℚ ℂ)).eval z - (Q.map (algebraMap ℚ ℂ)).eval x =
      (z - x) * ∑ r ∈ Finset.range D,
        (Q.coeff (r + 1) : ℂ) * ∑ a ∈ Finset.range (r + 1), z ^ a * x ^ (r - a) := by
  have hdegC : (Q.map (algebraMap ℚ ℂ)).natDegree ≤ D :=
    Polynomial.natDegree_map_le.trans hD
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdegC),
      Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdegC),
      ← Finset.sum_sub_distrib, Finset.sum_range_succ']
  simp only [pow_zero, mul_one, sub_self, add_zero, Polynomial.coeff_map, eq_ratCast]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [← mul_sub]
  have hgeom : (z - x) * ∑ a ∈ Finset.range (r + 1), z ^ a * x ^ (r - a) = z ^ (r + 1) - x ^ (r + 1) := by
    have h1 := geom_sum₂_mul z x (r + 1)
    rw [mul_comm] at h1
    convert h1 using 2
    apply Finset.sum_congr rfl
    intro a ha
    simp only [Finset.mem_range] at ha
    rw [show r + 1 - 1 - a = r - a by omega]
  rw [← hgeom]
  ring

/-- Difference-quotient identity: `F(z) = ∑ b, P_b(z) * f_b(z) + PiPoly(z)` off the grid. -/
theorem cauchyF_eq_sum_P_mul_cauchyFb_add_poly {n s D : ℕ} (Bset : Finset ℕ) (Θ : ℕ → Finset ℚ)
    (P : ℕ → ℚ[X])
    (hΘ : ∀ b ∈ Bset, ∀ θ ∈ Θ b, (0 : ℚ) < θ)
    (hPdeg : ∀ b ∈ Bset, (P b).natDegree ≤ D)
    (hPeven : ∀ b ∈ Bset, (P b).comp (-Polynomial.X) = P b)
    (hdeg : D + 2 ≤ (n + 1) * s) :
    ∃ PiPoly : ℂ[X], ∀ z : ℂ,
      (∀ b ∈ Bset, ∀ θ ∈ Θ b, ∀ ν : ℕ,
        z ≠ (((ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2 : ℝ) : ℂ) ∧
        z ≠ -(((ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2 : ℝ) : ℂ)) →
      cauchyF n s Bset Θ P z =
        (∑ b ∈ Bset, ((P b).map (algebraMap ℚ ℂ)).eval z * cauchyFb n s Θ b z) + PiPoly.eval z := by
  let PiPoly : ℂ[X] :=
    ∑ b ∈ Bset, ∑ θ ∈ Θ b,
      ∑ r ∈ Finset.range D, ∑ a ∈ Finset.range (r + 1),
        Polynomial.C (-(((P b).coeff (r + 1) : ℂ) *
          ∑' ν : ℕ, ((commonKernel n s ((ν : ℝ) + (θ : ℝ)) *
            ((((ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2) ^ (r - a) +
              (-((ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2)) ^ (r - a))) : ℝ) : ℂ))) *
        Polynomial.X ^ a
  refine ⟨PiPoly, fun z hz => ?_⟩
  unfold cauchyF cauchyFb
  have hPi_eval : PiPoly.eval z =
      ∑ b ∈ Bset, ∑ θ ∈ Θ b,
        ∑ r ∈ Finset.range D, ∑ a ∈ Finset.range (r + 1),
          (-(((P b).coeff (r + 1) : ℂ) *
            ∑' ν : ℕ, ((commonKernel n s ((ν : ℝ) + (θ : ℝ)) *
              ((((ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2) ^ (r - a) +
                (-((ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2)) ^ (r - a))) : ℝ) : ℂ))) * z ^ a := by
    dsimp [PiPoly]
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X]
  rw [hPi_eval, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro b hb
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro θ hθ
  have hθR : (0 : ℝ) < (θ : ℝ) := by exact_mod_cast hΘ b hb θ hθ
  unfold cauchyOrbit
  rw [← tsum_mul_left]
  have hsumm_ra : ∀ r ∈ Finset.range D, ∀ a ∈ Finset.range (r + 1),
      Summable (fun ν : ℕ =>
        (-(((P b).coeff (r + 1) : ℂ) *
          ((commonKernel n s ((ν : ℝ) + (θ : ℝ)) *
            ((((ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2) ^ (r - a) +
              (-((ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2)) ^ (r - a))) : ℝ) : ℂ))) * z ^ a) := by
    intro r hr a ha
    simp only [Finset.mem_range] at hr ha
    have hm : 0 + (r - a) + 2 ≤ (n + 1) * s := by omega
    have hbase := summable_kernel_poly_pow (P := 1) (D := 0) (m := r - a) (by simp) hm hθR
    have hbase2 : Summable (fun ν : ℕ =>
        (2 * (‖((P b).coeff (r + 1) : ℂ)‖ * ‖z ^ a‖)) *
        (commonKernel n s ((ν : ℝ) + (θ : ℝ)) *
          |(Polynomial.map (algebraMap ℚ ℝ) 1).eval ((ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2)| *
          ((ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2) ^ (r - a))) := hbase.mul_left _
    rw [← summable_norm_iff]
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun ν => ?_) hbase2
    have hkt : 0 < commonKernel n s ((ν : ℝ) + (θ : ℝ)) :=
      (commonKernel_le_pow_inv n s (by positivity)).1
    simp only [Polynomial.map_one, Polynomial.eval_one, abs_one, mul_one, norm_mul, norm_neg,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hkt]
    set x := (ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2
    have hx0 : 0 < x := by positivity
    have hsum_le : |x ^ (r - a) + (-x) ^ (r - a)| ≤ 2 * x ^ (r - a) := by
      calc
        |x ^ (r - a) + (-x) ^ (r - a)| ≤ |x ^ (r - a)| + |(-x) ^ (r - a)| := abs_add_le _ _
        _ = x ^ (r - a) + x ^ (r - a) := by rw [abs_pow, abs_pow, abs_neg, abs_of_pos hx0]
        _ = 2 * x ^ (r - a) := by ring
    have hle := mul_le_mul_of_nonneg_left hsum_le
      (mul_nonneg (norm_nonneg ((P b).coeff (r + 1) : ℂ)) hkt.le)
    have hle2 := mul_le_mul_of_nonneg_right hle (norm_nonneg (z ^ a))
    linarith
  have hsum_inner : ∑ r ∈ Finset.range D, ∑ a ∈ Finset.range (r + 1),
      (-(((P b).coeff (r + 1) : ℂ) *
        ∑' ν : ℕ, ((commonKernel n s ((ν : ℝ) + (θ : ℝ)) *
          ((((ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2) ^ (r - a) +
            (-((ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2)) ^ (r - a))) : ℝ) : ℂ))) * z ^ a =
      ∑' ν : ℕ, ∑ r ∈ Finset.range D, ∑ a ∈ Finset.range (r + 1),
        (-(((P b).coeff (r + 1) : ℂ) *
          ((commonKernel n s ((ν : ℝ) + (θ : ℝ)) *
            ((((ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2) ^ (r - a) +
              (-((ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2)) ^ (r - a))) : ℝ) : ℂ))) * z ^ a := by
    have h1 : ∀ r ∈ Finset.range D,
        ∑ a ∈ Finset.range (r + 1),
          (-(((P b).coeff (r + 1) : ℂ) *
            ∑' ν : ℕ, ((commonKernel n s ((ν : ℝ) + (θ : ℝ)) *
              ((((ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2) ^ (r - a) +
                (-((ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2)) ^ (r - a))) : ℝ) : ℂ))) * z ^ a =
        ∑' ν : ℕ, ∑ a ∈ Finset.range (r + 1),
          (-(((P b).coeff (r + 1) : ℂ) *
            ((commonKernel n s ((ν : ℝ) + (θ : ℝ)) *
              ((((ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2) ^ (r - a) +
                (-((ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2)) ^ (r - a))) : ℝ) : ℂ))) * z ^ a := by
      intro r hr
      rw [Summable.tsum_finsetSum (fun a ha => hsumm_ra r hr a ha)]
      apply Finset.sum_congr rfl
      intro a _
      rw [← tsum_mul_left, ← tsum_neg, ← tsum_mul_right]
    rw [Finset.sum_congr rfl h1, Summable.tsum_finsetSum (fun r hr =>
      summable_sum (fun a ha => hsumm_ra r hr a ha))]
  rw [hsum_inner]
  have hsumm_orb : Summable (fun ν : ℕ =>
      ((P b).map (algebraMap ℚ ℂ)).eval z *
        ((commonKernel n s ((ν : ℝ) + (θ : ℝ)) : ℂ) *
          (1 / (z - (((ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2 : ℝ) : ℂ)) +
           1 / (z + (((ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2 : ℝ) : ℂ))))) := by
    have h0 := summable_cauchy_term (n := n) (s := s) (P := 1) (D := 0) (by simp) (by omega) hθR z
    exact (h0.mul_left (((P b).map (algebraMap ℚ ℂ)).eval z)).congr (fun ν => by
      simp only [Polynomial.map_one, Polynomial.eval_one, mul_one])
  have hsumm_dq : Summable (fun ν : ℕ =>
      ∑ r ∈ Finset.range D, ∑ a ∈ Finset.range (r + 1),
        (-(((P b).coeff (r + 1) : ℂ) *
          ((commonKernel n s ((ν : ℝ) + (θ : ℝ)) *
            ((((ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2) ^ (r - a) +
              (-((ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2)) ^ (r - a))) : ℝ) : ℂ))) * z ^ a) :=
    summable_sum (fun r hr => summable_sum (fun a ha => hsumm_ra r hr a ha))
  rw [← hsumm_orb.tsum_add hsumm_dq]
  apply tsum_congr
  intro ν
  set x : ℝ := (ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2
  have hne1 : z - (x : ℂ) ≠ 0 := sub_ne_zero.mpr (hz b hb θ hθ ν).1
  have hne2 : z + (x : ℂ) ≠ 0 := by
    have := (hz b hb θ hθ ν).2
    intro h0; exact this (by linear_combination h0)
  have hPval_pos : ((((P b).map (algebraMap ℚ ℝ)).eval x : ℝ) : ℂ) = ((P b).map (algebraMap ℚ ℂ)).eval (x : ℂ) :=
    (eval_map_rat_complex (P b) x).symm
  have hPval_neg : ((P b).map (algebraMap ℚ ℂ)).eval (-(x : ℂ)) = ((P b).map (algebraMap ℚ ℂ)).eval (x : ℂ) := by
    have := congr_arg (fun p : ℚ[X] => (p.map (algebraMap ℚ ℂ)).eval (x : ℂ)) (hPeven b hb)
    simpa [Polynomial.map_comp, Polynomial.eval_comp] using this
  have hdq1 := poly_diff_quotient (P b) (hPdeg b hb) z (x : ℂ)
  have hdq2 := poly_diff_quotient (P b) (hPdeg b hb) z (-(x : ℂ))
  rw [hPval_neg] at hdq2
  have hfrac1 : ((P b).map (algebraMap ℚ ℂ)).eval (x : ℂ) / (z - (x : ℂ)) =
      ((P b).map (algebraMap ℚ ℂ)).eval z / (z - (x : ℂ)) -
        ∑ r ∈ Finset.range D, ((P b).coeff (r + 1) : ℂ) * ∑ a ∈ Finset.range (r + 1), z ^ a * (x : ℂ) ^ (r - a) := by
    field_simp
    linear_combination -hdq1
  have hfrac2 : ((P b).map (algebraMap ℚ ℂ)).eval (x : ℂ) / (z + (x : ℂ)) =
      ((P b).map (algebraMap ℚ ℂ)).eval z / (z + (x : ℂ)) -
        ∑ r ∈ Finset.range D, ((P b).coeff (r + 1) : ℂ) * ∑ a ∈ Finset.range (r + 1), z ^ a * (-(x : ℂ)) ^ (r - a) := by
    have hzx : z - -(x : ℂ) = z + (x : ℂ) := by ring
    rw [hzx] at hdq2
    field_simp
    linear_combination -hdq2
  have hcomb : ((P b).map (algebraMap ℚ ℂ)).eval (x : ℂ) * (1 / (z - (x : ℂ)) + 1 / (z + (x : ℂ))) =
      ((P b).map (algebraMap ℚ ℂ)).eval z * (1 / (z - (x : ℂ)) + 1 / (z + (x : ℂ))) -
      ∑ r ∈ Finset.range D, ∑ a ∈ Finset.range (r + 1),
        ((P b).coeff (r + 1) : ℂ) * ((x : ℂ) ^ (r - a) + (-(x : ℂ)) ^ (r - a)) * z ^ a := by
    have h1 : ((P b).map (algebraMap ℚ ℂ)).eval (x : ℂ) * (1 / (z - (x : ℂ)) + 1 / (z + (x : ℂ))) =
        ((P b).map (algebraMap ℚ ℂ)).eval (x : ℂ) / (z - (x : ℂ)) +
        ((P b).map (algebraMap ℚ ℂ)).eval (x : ℂ) / (z + (x : ℂ)) := by ring
    rw [h1, hfrac1, hfrac2]
    have hsum_add : (∑ r ∈ Finset.range D, ((P b).coeff (r + 1) : ℂ) *
          ∑ a ∈ Finset.range (r + 1), z ^ a * (x : ℂ) ^ (r - a)) +
        (∑ r ∈ Finset.range D, ((P b).coeff (r + 1) : ℂ) *
          ∑ a ∈ Finset.range (r + 1), z ^ a * (-(x : ℂ)) ^ (r - a)) =
        ∑ r ∈ Finset.range D, ∑ a ∈ Finset.range (r + 1),
          ((P b).coeff (r + 1) : ℂ) * ((x : ℂ) ^ (r - a) + (-(x : ℂ)) ^ (r - a)) * z ^ a := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro r _
      rw [← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _; ring
    linear_combination -hsum_add
  push_cast
  rw [hPval_pos, mul_assoc, hcomb, mul_sub, sub_eq_add_neg]
  congr 1
  · ring
  · rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro r _
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro a _
    ring

/-! ## Part 4: Discrepancy clearing `T₀`, shift multipliers `M_j`, and polynomial identity -/

/-- Clearing polynomial `T₀(X)` for all orbit endpoint discrepancies, degree `2 * U.card`. -/
def orbitDiscrepancyPoly (n : ℕ) (U : Finset ℚ) : ℚ[X] :=
  ∏ θ ∈ U, ((Polynomial.X - Polynomial.C (θ + (n : ℚ) / 2 - 1)) *
            (Polynomial.X + Polynomial.C (θ + (n : ℚ) / 2)))

lemma natDegree_orbitDiscrepancyPoly (n : ℕ) (U : Finset ℚ) :
    (orbitDiscrepancyPoly n U).natDegree = 2 * U.card := by
  unfold orbitDiscrepancyPoly
  have hmonic : ∀ θ ∈ U, ((Polynomial.X - Polynomial.C (θ + (n : ℚ) / 2 - 1)) *
      (Polynomial.X + Polynomial.C (θ + (n : ℚ) / 2))).Monic := fun θ _ =>
    (Polynomial.monic_X_sub_C _).mul (Polynomial.monic_X_add_C _)
  rw [Polynomial.natDegree_prod_of_monic (s := U)
    (f := fun θ => (Polynomial.X - Polynomial.C (θ + (n : ℚ) / 2 - 1)) *
      (Polynomial.X + Polynomial.C (θ + (n : ℚ) / 2))) hmonic]
  have hdeg : ∀ θ ∈ U, ((Polynomial.X - Polynomial.C (θ + (n : ℚ) / 2 - 1)) *
      (Polynomial.X + Polynomial.C (θ + (n : ℚ) / 2))).natDegree = 2 := by
    intro θ _
    rw [(Polynomial.monic_X_sub_C _).natDegree_mul (Polynomial.monic_X_add_C _),
        Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_add_C]
  rw [Finset.sum_congr rfl hdeg, Finset.sum_const, smul_eq_mul, mul_comm]

/-- First-order shift recurrence on a single orbit:
`T₀(z) * (A(z) * cauchyOrbit θ (z + 1) - B_*(z) * cauchyOrbit θ z)` equals a polynomial off the grid. -/
lemma shift_cauchyOrbit_eq_poly {n s : ℕ} (hn0 : 0 < n) (hs : 2 ≤ s) (U : Finset ℚ)
    {θ : ℚ} (hθU : θ ∈ U) (hθ : (0 : ℚ) < θ) :
    ∃ Q : ℂ[X], ∀ z : ℂ,
      (∀ ν : ℕ, z ≠ (((ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2 : ℝ) : ℂ) ∧
                z ≠ -(((ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2 : ℝ) : ℂ) ∧
                z + 1 ≠ (((ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2 : ℝ) : ℂ) ∧
                z + 1 ≠ -(((ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2 : ℝ) : ℂ)) →
      ((orbitDiscrepancyPoly n U).map (algebraMap ℚ ℂ)).eval z *
        (((shiftPolyA n s).map (algebraMap ℚ ℂ)).eval z * cauchyOrbit n s (θ : ℝ) (z + 1) -
         ((shiftPolyB n s).map (algebraMap ℚ ℂ)).eval z * cauchyOrbit n s (θ : ℝ) z) =
        Q.eval z := by
  have hθR : (0 : ℝ) < (θ : ℝ) := by exact_mod_cast hθ
  have hdegA : (shiftPolyA n s).natDegree ≤ s := by
    unfold shiftPolyA
    rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_add_C, mul_one]
  have hdegB : (shiftPolyB n s).natDegree ≤ s := by
    unfold shiftPolyB
    rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
  let Tother : ℚ[X] := ∏ θ' ∈ U.erase θ,
    ((Polynomial.X - Polynomial.C (θ' + (n : ℚ) / 2 - 1)) *
     (Polynomial.X + Polynomial.C (θ' + (n : ℚ) / 2)))
  let Qend : ℂ[X] :=
    (Tother.map (algebraMap ℚ ℂ)) * (
      (Polynomial.X + Polynomial.C (((θ : ℝ) + (n : ℝ) / 2 : ℝ) : ℂ)) *
        ((shiftPolyA n s).map (algebraMap ℚ ℂ)) * Polynomial.C (commonKernel n s (θ : ℝ) : ℂ) -
      (Polynomial.X - Polynomial.C (((θ : ℝ) + (n : ℝ) / 2 - 1 : ℝ) : ℂ)) *
        ((shiftPolyB n s).map (algebraMap ℚ ℂ)) * Polynomial.C (commonKernel n s (θ : ℝ) : ℂ))
  let Qdiff : ℂ[X] :=
    ∑ r ∈ Finset.range s, ∑ a ∈ Finset.range (r + 1),
      Polynomial.C (
        ((shiftPolyA n s).coeff (r + 1) : ℂ) *
          ∑' ν : ℕ, ((commonKernel n s (((ν : ℝ) + 1) + (θ : ℝ)) *
              (((ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2) ^ (r - a)) +
            commonKernel n s ((ν : ℝ) + (θ : ℝ)) *
              (-((ν : ℝ) + 1 + (θ : ℝ) + (n : ℝ) / 2)) ^ (r - a) : ℝ) : ℂ) -
        ((shiftPolyB n s).coeff (r + 1) : ℂ) *
          ∑' ν : ℕ, ((commonKernel n s ((ν : ℝ) + (θ : ℝ)) *
              (((ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2) ^ (r - a)) +
            commonKernel n s (((ν : ℝ) + 1) + (θ : ℝ)) *
              (-((ν : ℝ) + 1 + (θ : ℝ) + (n : ℝ) / 2)) ^ (r - a) : ℝ) : ℂ)) *
      Polynomial.X ^ a
  refine ⟨((orbitDiscrepancyPoly n U).map (algebraMap ℚ ℂ)) * Qdiff + Qend, fun z hz => ?_⟩
  have hdeg_s : s + 2 ≤ (n + 1) * s := by nlinarith
  have hsumm_pos : ∀ w : ℂ, Summable (fun ν : ℕ =>
      (commonKernel n s ((ν : ℝ) + (θ : ℝ)) : ℂ) / (w - (((ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2 : ℝ) : ℂ))) := by
    intro w
    have hbase := summable_kernel_poly_pow (n := n) (s := s) (P := 1) (D := 0) (m := 0) (by simp) (by omega) hθR
    rw [← summable_norm_iff]
    set N : ℕ := Nat.ceil (‖w‖ + 1)
    rw [← summable_nat_add_iff N]
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun ν => ?_)
      ((summable_nat_add_iff N).mpr hbase)
    have hkt : 0 < commonKernel n s (((ν + N : ℕ) : ℝ) + (θ : ℝ)) :=
      (commonKernel_le_pow_inv n s (by positivity)).1
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hkt]
    have h1 : ‖w‖ + 1 ≤ ((ν + N : ℕ) : ℝ) + (θ : ℝ) + (n : ℝ) / 2 := by
      have : ‖w‖ + 1 ≤ ((ν + N : ℕ) : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_add_left N ν)
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have h2 := norm_sub_norm_le ((((ν + N : ℕ) : ℝ) + (θ : ℝ) + (n : ℝ) / 2 : ℝ) : ℂ) w
    rw [norm_sub_rev, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h2
    have hdiv := div_le_self hkt.le (show 1 ≤ ‖w - ((((ν + N : ℕ) : ℝ) + (θ : ℝ) + (n : ℝ) / 2 : ℝ) : ℂ)‖ by linarith)
    simpa [Polynomial.map_one, Polynomial.eval_one, abs_one, pow_zero, mul_one] using hdiv
  have hsumm_neg : ∀ w : ℂ, Summable (fun ν : ℕ =>
      (commonKernel n s ((ν : ℝ) + (θ : ℝ)) : ℂ) / (w + (((ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2 : ℝ) : ℂ))) := by
    intro w
    refine (hsumm_pos (-w)).neg.congr (fun ν => ?_)
    have hden : -w - (((ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2 : ℝ) : ℂ) =
        -(w + (((ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2 : ℝ) : ℂ)) := by ring
    rw [hden, div_neg, neg_neg]
  have horb_split : ∀ w : ℂ, cauchyOrbit n s (θ : ℝ) w =
      (∑' ν : ℕ, (commonKernel n s ((ν : ℝ) + (θ : ℝ)) : ℂ) / (w - (((ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2 : ℝ) : ℂ))) +
      (∑' ν : ℕ, (commonKernel n s ((ν : ℝ) + (θ : ℝ)) : ℂ) / (w + (((ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2 : ℝ) : ℂ))) := by
    intro w
    unfold cauchyOrbit
    rw [← (hsumm_pos w).tsum_add (hsumm_neg w)]
    apply tsum_congr; intro ν; ring
  have hpos_shift : (∑' ν : ℕ, (commonKernel n s ((ν : ℝ) + (θ : ℝ)) : ℂ) /
        (z + 1 - (((ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2 : ℝ) : ℂ))) =
      (commonKernel n s (θ : ℝ) : ℂ) / (z - (((θ : ℝ) + (n : ℝ) / 2 - 1 : ℝ) : ℂ)) +
      ∑' ν : ℕ, (commonKernel n s (((ν : ℝ) + 1) + (θ : ℝ)) : ℂ) /
        (z - (((ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2 : ℝ) : ℂ)) := by
    rw [(hsumm_pos (z + 1)).tsum_eq_zero_add]
    congr 1
    · push_cast; ring_nf
    · apply tsum_congr; intro ν; push_cast; ring_nf
  have hneg_shift : (∑' ν : ℕ, (commonKernel n s ((ν : ℝ) + (θ : ℝ)) : ℂ) /
        (z + (((ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2 : ℝ) : ℂ))) =
      (commonKernel n s (θ : ℝ) : ℂ) / (z + (((θ : ℝ) + (n : ℝ) / 2 : ℝ) : ℂ)) +
      ∑' ν : ℕ, (commonKernel n s (((ν : ℝ) + 1) + (θ : ℝ)) : ℂ) /
        (z + (((ν : ℝ) + 1 + (θ : ℝ) + (n : ℝ) / 2 : ℝ) : ℂ)) := by
    rw [(hsumm_neg z).tsum_eq_zero_add]
    congr 1
    · simp
    · apply tsum_congr; intro ν; push_cast; ring_nf
  have hneg_z1 : (∑' ν : ℕ, (commonKernel n s ((ν : ℝ) + (θ : ℝ)) : ℂ) /
        (z + 1 + (((ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2 : ℝ) : ℂ))) =
      ∑' ν : ℕ, (commonKernel n s ((ν : ℝ) + (θ : ℝ)) : ℂ) /
        (z + (((ν : ℝ) + 1 + (θ : ℝ) + (n : ℝ) / 2 : ℝ) : ℂ)) := by
    apply tsum_congr; intro ν; push_cast; ring_nf
  have hsumm_q : ∀ (r a : ℕ), r < s → a ≤ r →
      Summable (fun ν : ℕ => ((commonKernel n s (((ν : ℝ) + 1) + (θ : ℝ)) *
          (((ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2) ^ (r - a)) +
        commonKernel n s ((ν : ℝ) + (θ : ℝ)) *
          (-((ν : ℝ) + 1 + (θ : ℝ) + (n : ℝ) / 2)) ^ (r - a) : ℝ) : ℂ)) ∧
      Summable (fun ν : ℕ => ((commonKernel n s ((ν : ℝ) + (θ : ℝ)) *
          (((ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2) ^ (r - a)) +
        commonKernel n s (((ν : ℝ) + 1) + (θ : ℝ)) *
          (-((ν : ℝ) + 1 + (θ : ℝ) + (n : ℝ) / 2)) ^ (r - a) : ℝ) : ℂ)) := by
    intro r a hr ha
    have hm : 0 + (r - a) + 2 ≤ (n + 1) * s := by omega
    have h1 := summable_kernel_poly_pow (n := n) (s := s) (P := 1) (D := 0) (m := r - a) (by simp) hm hθR
    have h1s := (summable_nat_add_iff 1).mpr h1
    have hnorm1 : Summable (fun ν : ℕ => commonKernel n s ((ν : ℝ) + (θ : ℝ)) *
        ((ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2) ^ (r - a)) := by simpa using h1
    have hnorm2 : Summable (fun ν : ℕ => commonKernel n s (((ν : ℝ) + 1) + (θ : ℝ)) *
        ((ν : ℝ) + 1 + (θ : ℝ) + (n : ℝ) / 2) ^ (r - a)) := by
      refine h1s.congr (fun ν => ?_)
      simp only [Polynomial.map_one, Polynomial.eval_one, abs_one, mul_one]; push_cast; ring_nf
    have hnorm3 : Summable (fun ν : ℕ => commonKernel n s (((ν : ℝ) + 1) + (θ : ℝ)) *
        ((ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2) ^ (r - a)) := by
      refine Summable.of_nonneg_of_le (fun ν =>
        mul_nonneg (commonKernel_le_pow_inv n s (by positivity)).1.le (by positivity)) (fun ν => ?_) hnorm2
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) _)
        (commonKernel_le_pow_inv n s (by positivity)).1.le
    have hnorm4 : Summable (fun ν : ℕ => commonKernel n s ((ν : ℝ) + (θ : ℝ)) *
        ((ν : ℝ) + 1 + (θ : ℝ) + (n : ℝ) / 2) ^ (r - a)) := by
      have hK : ∀ ν : ℕ, (ν : ℝ) + 1 + (θ : ℝ) + (n : ℝ) / 2 ≤
          (1 + 1 / (θ : ℝ)) * ((ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2) := by
        intro ν
        have h1' : (θ : ℝ) ≤ (ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2 := by
          linarith [Nat.cast_nonneg (α := ℝ) ν, Nat.cast_nonneg (α := ℝ) n]
        have h2' : 1 ≤ ((ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2) / (θ : ℝ) := (one_le_div hθR).mpr h1'
        have h3' : 1 ≤ (1 / (θ : ℝ)) * ((ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2) := by
          rw [one_div_mul_eq_div]; exact h2'
        linarith
      refine Summable.of_nonneg_of_le (fun ν =>
        mul_nonneg (commonKernel_le_pow_inv n s (by positivity)).1.le (by positivity)) (fun ν => ?_)
        (hnorm1.mul_left ((1 + 1 / (θ : ℝ)) ^ (r - a)))
      have hkt := (commonKernel_le_pow_inv n s (by positivity : 0 < (ν : ℝ) + (θ : ℝ))).1
      have hp := pow_le_pow_left₀ (by positivity) (hK ν) (r - a)
      rw [mul_pow] at hp
      have hm2 := mul_le_mul_of_nonneg_left hp hkt.le
      linarith
    constructor
    · rw [← summable_norm_iff]
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun ν => ?_) (hnorm3.add hnorm4)
      rw [Complex.norm_real, Real.norm_eq_abs]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_of_pos (mul_pos (commonKernel_le_pow_inv n s (by positivity)).1 (by positivity))]
      · rw [abs_mul, abs_of_pos (commonKernel_le_pow_inv n s (by positivity)).1, abs_pow, abs_neg,
            abs_of_pos (by positivity)]
    · rw [← summable_norm_iff]
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun ν => ?_) (hnorm1.add hnorm2)
      rw [Complex.norm_real, Real.norm_eq_abs]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_of_pos (mul_pos (commonKernel_le_pow_inv n s (by positivity)).1 (by positivity))]
      · rw [abs_mul, abs_of_pos (commonKernel_le_pow_inv n s (by positivity)).1, abs_pow, abs_neg,
            abs_of_pos (by positivity)]
  have hmain_sub : ((shiftPolyA n s).map (algebraMap ℚ ℂ)).eval z * cauchyOrbit n s (θ : ℝ) (z + 1) -
      ((shiftPolyB n s).map (algebraMap ℚ ℂ)).eval z * cauchyOrbit n s (θ : ℝ) z =
      Qdiff.eval z +
      (((shiftPolyA n s).map (algebraMap ℚ ℂ)).eval z * (commonKernel n s (θ : ℝ) : ℂ) /
          (z - (((θ : ℝ) + (n : ℝ) / 2 - 1 : ℝ) : ℂ)) -
       ((shiftPolyB n s).map (algebraMap ℚ ℂ)).eval z * (commonKernel n s (θ : ℝ) : ℂ) /
          (z + (((θ : ℝ) + (n : ℝ) / 2 : ℝ) : ℂ))) := by
    rw [horb_split (z + 1), horb_split z, hpos_shift, hneg_shift, hneg_z1]
    set Az := ((shiftPolyA n s).map (algebraMap ℚ ℂ)).eval z
    set Bz := ((shiftPolyB n s).map (algebraMap ℚ ℂ)).eval z
    have hQdiff_tsum : Qdiff.eval z = ∑' ν : ℕ,
        (Az * (commonKernel n s (((ν : ℝ) + 1) + (θ : ℝ)) : ℂ) / (z - (((ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2 : ℝ) : ℂ)) +
         Az * (commonKernel n s ((ν : ℝ) + (θ : ℝ)) : ℂ) / (z + (((ν : ℝ) + 1 + (θ : ℝ) + (n : ℝ) / 2 : ℝ) : ℂ)) -
         Bz * (commonKernel n s ((ν : ℝ) + (θ : ℝ)) : ℂ) / (z - (((ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2 : ℝ) : ℂ)) -
         Bz * (commonKernel n s (((ν : ℝ) + 1) + (θ : ℝ)) : ℂ) / (z + (((ν : ℝ) + 1 + (θ : ℝ) + (n : ℝ) / 2 : ℝ) : ℂ))) := by
      dsimp [Qdiff]
      simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_X]
      have hsumm_term : ∀ r ∈ Finset.range s, ∀ a ∈ Finset.range (r + 1),
          Summable (fun ν : ℕ => (((shiftPolyA n s).coeff (r + 1) : ℂ) *
              ((commonKernel n s (((ν : ℝ) + 1) + (θ : ℝ)) *
                  (((ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2) ^ (r - a)) +
                commonKernel n s ((ν : ℝ) + (θ : ℝ)) *
                  (-((ν : ℝ) + 1 + (θ : ℝ) + (n : ℝ) / 2)) ^ (r - a) : ℝ) : ℂ) -
            ((shiftPolyB n s).coeff (r + 1) : ℂ) *
              ((commonKernel n s ((ν : ℝ) + (θ : ℝ)) *
                  (((ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2) ^ (r - a)) +
                commonKernel n s (((ν : ℝ) + 1) + (θ : ℝ)) *
                  (-((ν : ℝ) + 1 + (θ : ℝ) + (n : ℝ) / 2)) ^ (r - a) : ℝ) : ℂ)) * z ^ a) := by
        intro r hr a ha
        simp only [Finset.mem_range] at hr ha
        have hsq := hsumm_q r a hr (by omega)
        exact ((hsq.1.mul_left _).sub (hsq.2.mul_left _)).mul_right _
      have hswap1 : ∀ r ∈ Finset.range s,
          ∑ a ∈ Finset.range (r + 1),
            ((((shiftPolyA n s).coeff (r + 1) : ℂ) *
              ∑' ν : ℕ, ((commonKernel n s (((ν : ℝ) + 1) + (θ : ℝ)) *
                  (((ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2) ^ (r - a)) +
                commonKernel n s ((ν : ℝ) + (θ : ℝ)) *
                  (-((ν : ℝ) + 1 + (θ : ℝ) + (n : ℝ) / 2)) ^ (r - a) : ℝ) : ℂ) -
            ((shiftPolyB n s).coeff (r + 1) : ℂ) *
              ∑' ν : ℕ, ((commonKernel n s ((ν : ℝ) + (θ : ℝ)) *
                  (((ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2) ^ (r - a)) +
                commonKernel n s (((ν : ℝ) + 1) + (θ : ℝ)) *
                  (-((ν : ℝ) + 1 + (θ : ℝ) + (n : ℝ) / 2)) ^ (r - a) : ℝ) : ℂ)) * z ^ a) =
          ∑' ν : ℕ, ∑ a ∈ Finset.range (r + 1),
            ((((shiftPolyA n s).coeff (r + 1) : ℂ) *
              ((commonKernel n s (((ν : ℝ) + 1) + (θ : ℝ)) *
                  (((ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2) ^ (r - a)) +
                commonKernel n s ((ν : ℝ) + (θ : ℝ)) *
                  (-((ν : ℝ) + 1 + (θ : ℝ) + (n : ℝ) / 2)) ^ (r - a) : ℝ) : ℂ) -
            ((shiftPolyB n s).coeff (r + 1) : ℂ) *
              ((commonKernel n s ((ν : ℝ) + (θ : ℝ)) *
                  (((ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2) ^ (r - a)) +
                commonKernel n s (((ν : ℝ) + 1) + (θ : ℝ)) *
                  (-((ν : ℝ) + 1 + (θ : ℝ) + (n : ℝ) / 2)) ^ (r - a) : ℝ) : ℂ)) * z ^ a) := by
        intro r hr
        rw [Summable.tsum_finsetSum (fun a ha => hsumm_term r hr a ha)]
        apply Finset.sum_congr rfl
        intro a ha
        simp only [Finset.mem_range] at hr ha
        have hsq := hsumm_q r a hr (by omega)
        rw [← tsum_mul_left, ← tsum_mul_left, ← (hsq.1.mul_left _).tsum_sub (hsq.2.mul_left _),
            ← tsum_mul_right]
      rw [Finset.sum_congr rfl hswap1,
          ← Summable.tsum_finsetSum (fun r hr => summable_sum (fun a ha => hsumm_term r hr a ha))]
      apply tsum_congr
      intro ν
      set x : ℝ := (ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2
      set y : ℝ := -((ν : ℝ) + 1 + (θ : ℝ) + (n : ℝ) / 2)
      have hzx : z - (x : ℂ) ≠ 0 := sub_ne_zero.mpr (hz ν).1
      have hzy : z - (y : ℂ) ≠ 0 := by
        have hne := (hz (ν + 1)).2.1
        intro h0
        apply hne
        dsimp [y] at h0
        push_cast at h0 ⊢
        linear_combination h0
      have hzy_eq : z + (((ν : ℝ) + 1 + (θ : ℝ) + (n : ℝ) / 2 : ℝ) : ℂ) = z - (y : ℂ) := by
        dsimp [y]; push_cast; ring
      rw [hzy_eq]
      have hAx := poly_diff_quotient (shiftPolyA n s) hdegA z (x : ℂ)
      have hBx := poly_diff_quotient (shiftPolyB n s) hdegB z (x : ℂ)
      have hAy := poly_diff_quotient (shiftPolyA n s) hdegA z (y : ℂ)
      have hBy := poly_diff_quotient (shiftPolyB n s) hdegB z (y : ℂ)
      have hrel_pos : ((shiftPolyA n s).map (algebraMap ℚ ℂ)).eval (x : ℂ) *
            (commonKernel n s (((ν : ℝ) + 1) + (θ : ℝ)) : ℂ) =
          ((shiftPolyB n s).map (algebraMap ℚ ℂ)).eval (x : ℂ) *
            (commonKernel n s ((ν : ℝ) + (θ : ℝ)) : ℂ) := by
        have hr := shiftA_mul_commonKernel_real n s (t := ((ν : ℝ) + 1) + (θ : ℝ)) (by linarith [Nat.cast_nonneg (α := ℝ) ν])
        have h1' : (((ν : ℝ) + 1) + (θ : ℝ)) + (n : ℝ) / 2 - 1 = x := by dsimp [x]; ring
        have h2' : (((ν : ℝ) + 1) + (θ : ℝ)) - 1 = (ν : ℝ) + (θ : ℝ) := by ring
        rw [h1', h2'] at hr
        rw [eval_map_rat_complex, eval_map_rat_complex]
        exact_mod_cast hr
      have hrel_neg : ((shiftPolyA n s).map (algebraMap ℚ ℂ)).eval (y : ℂ) *
            (commonKernel n s ((ν : ℝ) + (θ : ℝ)) : ℂ) =
          ((shiftPolyB n s).map (algebraMap ℚ ℂ)).eval (y : ℂ) *
            (commonKernel n s (((ν : ℝ) + 1) + (θ : ℝ)) : ℂ) := by
        have hr := shiftA_mul_commonKernel_neg_real n s (t := (ν : ℝ) + (θ : ℝ)) (by positivity)
        have h1' : -(((ν : ℝ) + (θ : ℝ)) + 1 + (n : ℝ) / 2) = y := by dsimp [y]; ring
        have h2' : (ν : ℝ) + (θ : ℝ) + 1 = ((ν : ℝ) + 1) + (θ : ℝ) := by ring
        rw [h1', h2'] at hr
        rw [eval_map_rat_complex, eval_map_rat_complex]
        exact_mod_cast hr
      have hLHS_eq :
          ∑ r ∈ Finset.range s, ∑ a ∈ Finset.range (r + 1),
            ((((shiftPolyA n s).coeff (r + 1) : ℂ) *
              ((commonKernel n s (((ν : ℝ) + 1) + (θ : ℝ)) * (x ^ (r - a)) +
                commonKernel n s ((ν : ℝ) + (θ : ℝ)) * (y ^ (r - a)) : ℝ) : ℂ) -
            ((shiftPolyB n s).coeff (r + 1) : ℂ) *
              ((commonKernel n s ((ν : ℝ) + (θ : ℝ)) * (x ^ (r - a)) +
                commonKernel n s (((ν : ℝ) + 1) + (θ : ℝ)) * (y ^ (r - a)) : ℝ) : ℂ)) * z ^ a) =
          (commonKernel n s (((ν : ℝ) + 1) + (θ : ℝ)) : ℂ) *
            (∑ r ∈ Finset.range s, ((shiftPolyA n s).coeff (r + 1) : ℂ) * ∑ a ∈ Finset.range (r + 1), z ^ a * (x : ℂ) ^ (r - a)) +
          (commonKernel n s ((ν : ℝ) + (θ : ℝ)) : ℂ) *
            (∑ r ∈ Finset.range s, ((shiftPolyA n s).coeff (r + 1) : ℂ) * ∑ a ∈ Finset.range (r + 1), z ^ a * (y : ℂ) ^ (r - a)) -
          (commonKernel n s ((ν : ℝ) + (θ : ℝ)) : ℂ) *
            (∑ r ∈ Finset.range s, ((shiftPolyB n s).coeff (r + 1) : ℂ) * ∑ a ∈ Finset.range (r + 1), z ^ a * (x : ℂ) ^ (r - a)) -
          (commonKernel n s (((ν : ℝ) + 1) + (θ : ℝ)) : ℂ) *
            (∑ r ∈ Finset.range s, ((shiftPolyB n s).coeff (r + 1) : ℂ) * ∑ a ∈ Finset.range (r + 1), z ^ a * (y : ℂ) ^ (r - a)) := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro r _
        apply Finset.sum_congr rfl; intro a _
        push_cast; ring
      rw [hLHS_eq]
      dsimp [Az, Bz]
      field_simp
      linear_combination
        (commonKernel n s (((ν : ℝ) + 1) + (θ : ℝ)) : ℂ) * (z - (y : ℂ)) * (-hAx) +
        (commonKernel n s ((ν : ℝ) + (θ : ℝ)) : ℂ) * (z - (x : ℂ)) * (-hAy) +
        (commonKernel n s ((ν : ℝ) + (θ : ℝ)) : ℂ) * (z - (y : ℂ)) * hBx +
        (commonKernel n s (((ν : ℝ) + 1) + (θ : ℝ)) : ℂ) * (z - (x : ℂ)) * hBy +
        (z - (y : ℂ)) * (-hrel_pos) +
        (z - (x : ℂ)) * (-hrel_neg)
    rw [hQdiff_tsum]
    have hs1 : Summable (fun ν : ℕ => Az * ((commonKernel n s (((ν : ℝ) + 1) + (θ : ℝ)) : ℂ) /
        (z - (((ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2 : ℝ) : ℂ)))) := by
      have h := ((summable_nat_add_iff 1).mpr (hsumm_pos (z + 1))).mul_left Az
      refine h.congr (fun ν => ?_); push_cast; ring_nf
    have hs2 : Summable (fun ν : ℕ => Az * ((commonKernel n s ((ν : ℝ) + (θ : ℝ)) : ℂ) /
        (z + (((ν : ℝ) + 1 + (θ : ℝ) + (n : ℝ) / 2 : ℝ) : ℂ)))) := by
      have h := (hsumm_neg (z + 1)).mul_left Az
      refine h.congr (fun ν => ?_); push_cast; ring_nf
    have hs3 : Summable (fun ν : ℕ => Bz * ((commonKernel n s ((ν : ℝ) + (θ : ℝ)) : ℂ) /
        (z - (((ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2 : ℝ) : ℂ)))) :=
      (hsumm_pos z).mul_left Bz
    have hs4 : Summable (fun ν : ℕ => Bz * ((commonKernel n s (((ν : ℝ) + 1) + (θ : ℝ)) : ℂ) /
        (z + (((ν : ℝ) + 1 + (θ : ℝ) + (n : ℝ) / 2 : ℝ) : ℂ)))) := by
      have h := ((summable_nat_add_iff 1).mpr (hsumm_neg z)).mul_left Bz
      refine h.congr (fun ν => ?_); push_cast; ring_nf
    have hcomb_tsum :
        Az * (∑' ν : ℕ, (commonKernel n s (((ν : ℝ) + 1) + (θ : ℝ)) : ℂ) /
          (z - (((ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2 : ℝ) : ℂ))) +
        Az * (∑' ν : ℕ, (commonKernel n s ((ν : ℝ) + (θ : ℝ)) : ℂ) /
          (z + (((ν : ℝ) + 1 + (θ : ℝ) + (n : ℝ) / 2 : ℝ) : ℂ))) -
        Bz * (∑' ν : ℕ, (commonKernel n s ((ν : ℝ) + (θ : ℝ)) : ℂ) /
          (z - (((ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2 : ℝ) : ℂ))) -
        Bz * (∑' ν : ℕ, (commonKernel n s (((ν : ℝ) + 1) + (θ : ℝ)) : ℂ) /
          (z + (((ν : ℝ) + 1 + (θ : ℝ) + (n : ℝ) / 2 : ℝ) : ℂ))) =
        ∑' ν : ℕ, (Az * (commonKernel n s (((ν : ℝ) + 1) + (θ : ℝ)) : ℂ) /
            (z - (((ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2 : ℝ) : ℂ)) +
          Az * (commonKernel n s ((ν : ℝ) + (θ : ℝ)) : ℂ) /
            (z + (((ν : ℝ) + 1 + (θ : ℝ) + (n : ℝ) / 2 : ℝ) : ℂ)) -
          Bz * (commonKernel n s ((ν : ℝ) + (θ : ℝ)) : ℂ) /
            (z - (((ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2 : ℝ) : ℂ)) -
          Bz * (commonKernel n s (((ν : ℝ) + 1) + (θ : ℝ)) : ℂ) /
            (z + (((ν : ℝ) + 1 + (θ : ℝ) + (n : ℝ) / 2 : ℝ) : ℂ))) := by
      rw [← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left,
          ← hs1.tsum_add hs2, ← (hs1.add hs2).tsum_sub hs3, ← ((hs1.add hs2).sub hs3).tsum_sub hs4]
      apply tsum_congr; intro ν; ring
    linear_combination hcomb_tsum
  rw [hmain_sub, Polynomial.eval_add, Polynomial.eval_mul, mul_add]
  congr 1
  have hTsplit : orbitDiscrepancyPoly n U =
      ((Polynomial.X - Polynomial.C (θ + (n : ℚ) / 2 - 1)) *
       (Polynomial.X + Polynomial.C (θ + (n : ℚ) / 2))) * Tother := by
    unfold orbitDiscrepancyPoly
    exact (Finset.mul_prod_erase U _ hθU).symm
  have hne_a : z - (((θ : ℝ) + (n : ℝ) / 2 - 1 : ℝ) : ℂ) ≠ 0 := by
    have := (hz 0).2.2.1
    intro h0; apply this; push_cast at h0 ⊢; linear_combination h0
  have hne_b : z + (((θ : ℝ) + (n : ℝ) / 2 : ℝ) : ℂ) ≠ 0 := by
    have := (hz 0).2.1
    intro h0; apply this; push_cast at h0 ⊢; linear_combination h0
  rw [hTsplit]
  dsimp [Qend]
  simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_X,
    Polynomial.map_C, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_C, eq_ratCast]
  push_cast at hne_a hne_b ⊢
  set da : ℂ := z - ((θ : ℂ) + (n : ℂ) / 2 - 1)
  set db : ℂ := z + ((θ : ℂ) + (n : ℂ) / 2)
  set Tval : ℂ := (Tother.map (algebraMap ℚ ℂ)).eval z
  set Aval : ℂ := ((shiftPolyA n s).map (algebraMap ℚ ℂ)).eval z
  set Bval : ℂ := ((shiftPolyB n s).map (algebraMap ℚ ℂ)).eval z
  set Kval : ℂ := (commonKernel n s (θ : ℝ) : ℂ)
  calc
    da * db * Tval * (Aval * Kval / da - Bval * Kval / db)
      = Tval * (db * (da * (Aval * Kval / da)) - da * (db * (Bval * Kval / db))) := by ring
    _ = Tval * (db * (Aval * Kval) - da * (Bval * Kval)) := by
          rw [mul_div_cancel₀ _ hne_a, mul_div_cancel₀ _ hne_b]
    _ = Tval * (db * Aval * Kval - da * Bval * Kval) := by ring

/-- Polynomial shift multiplier `M_j(X) = T₀^*(X) / H_j(X)` for `0 ≤ j ≤ k`. -/
def shiftMultiplier (n s k : ℕ) (U : Finset ℚ) (j : ℕ) : ℚ[X] :=
  (∏ l ∈ Finset.range j,
      ((shiftPolyA n s).comp (Polynomial.X + Polynomial.C (l : ℚ))) ^ 2 *
        (orbitDiscrepancyPoly n U).comp (Polynomial.X + Polynomial.C (l : ℚ))) *
  (∏ l ∈ Finset.Ico j k,
      (shiftPolyA n s).comp (Polynomial.X + Polynomial.C (l : ℚ)) *
        (shiftPolyB n s).comp (Polynomial.X + Polynomial.C (l : ℚ)) *
        (orbitDiscrepancyPoly n U).comp (Polynomial.X + Polynomial.C (l : ℚ)))

lemma natDegree_shiftMultiplier_le {n s k j : ℕ} (U : Finset ℚ) (hjk : j ≤ k) :
    (shiftMultiplier n s k U j).natDegree ≤ k * (2 * s + 2 * U.card) := by
  have hdegA : ∀ l : ℕ, ((shiftPolyA n s).comp (Polynomial.X + Polynomial.C (l : ℚ))).natDegree ≤ s := by
    intro l
    exact Polynomial.natDegree_comp_le.trans (by
      unfold shiftPolyA; rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_add_C, Polynomial.natDegree_X_add_C]; omega)
  have hdegB : ∀ l : ℕ, ((shiftPolyB n s).comp (Polynomial.X + Polynomial.C (l : ℚ))).natDegree ≤ s := by
    intro l
    exact Polynomial.natDegree_comp_le.trans (by
      unfold shiftPolyB; rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_add_C]; omega)
  have hdegT : ∀ l : ℕ, ((orbitDiscrepancyPoly n U).comp (Polynomial.X + Polynomial.C (l : ℚ))).natDegree ≤ 2 * U.card := by
    intro l
    exact Polynomial.natDegree_comp_le.trans (by
      rw [natDegree_orbitDiscrepancyPoly, Polynomial.natDegree_X_add_C, mul_one])
  unfold shiftMultiplier
  refine Polynomial.natDegree_mul_le.trans ?_
  have h1 : (∏ l ∈ Finset.range j,
      ((shiftPolyA n s).comp (Polynomial.X + Polynomial.C (l : ℚ))) ^ 2 *
        (orbitDiscrepancyPoly n U).comp (Polynomial.X + Polynomial.C (l : ℚ))).natDegree ≤
      j * (2 * s + 2 * U.card) := by
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    calc
      ∑ l ∈ Finset.range j, (((shiftPolyA n s).comp (Polynomial.X + Polynomial.C (l : ℚ))) ^ 2 *
          (orbitDiscrepancyPoly n U).comp (Polynomial.X + Polynomial.C (l : ℚ))).natDegree
        ≤ ∑ _l ∈ Finset.range j, (2 * s + 2 * U.card) := by
          apply Finset.sum_le_sum; intro l _
          refine Polynomial.natDegree_mul_le.trans (Nat.add_le_add ?_ (hdegT l))
          exact Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left 2 (hdegA l))
      _ = j * (2 * s + 2 * U.card) := by simp
  have h2 : (∏ l ∈ Finset.Ico j k,
      (shiftPolyA n s).comp (Polynomial.X + Polynomial.C (l : ℚ)) *
        (shiftPolyB n s).comp (Polynomial.X + Polynomial.C (l : ℚ)) *
        (orbitDiscrepancyPoly n U).comp (Polynomial.X + Polynomial.C (l : ℚ))).natDegree ≤
      (k - j) * (2 * s + 2 * U.card) := by
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    calc
      ∑ l ∈ Finset.Ico j k, ((shiftPolyA n s).comp (Polynomial.X + Polynomial.C (l : ℚ)) *
          (shiftPolyB n s).comp (Polynomial.X + Polynomial.C (l : ℚ)) *
          (orbitDiscrepancyPoly n U).comp (Polynomial.X + Polynomial.C (l : ℚ))).natDegree
        ≤ ∑ _l ∈ Finset.Ico j k, (2 * s + 2 * U.card) := by
          apply Finset.sum_le_sum; intro l _
          refine Polynomial.natDegree_mul_le.trans (Nat.add_le_add ?_ (hdegT l))
          have := Polynomial.natDegree_mul_le.trans (Nat.add_le_add (hdegA l) (hdegB l))
          omega
      _ = (k - j) * (2 * s + 2 * U.card) := by simp [Nat.card_Ico]
  calc
    _ ≤ j * (2 * s + 2 * U.card) + (k - j) * (2 * s + 2 * U.card) := Nat.add_le_add h1 h2
    _ = (j + (k - j)) * (2 * s + 2 * U.card) := by ring
    _ = k * (2 * s + 2 * U.card) := by rw [Nat.add_sub_of_le hjk]

lemma shiftMultiplier_ne_zero (n s k j : ℕ) (U : Finset ℚ) :
    shiftMultiplier n s k U j ≠ 0 := by
  have hAm : ∀ l : ℕ, ((shiftPolyA n s).comp (Polynomial.X + Polynomial.C (l : ℚ))).Monic := fun l => by
    unfold shiftPolyA
    rw [Polynomial.pow_comp, Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp, add_assoc, ← Polynomial.C_add]
    exact (Polynomial.monic_X_add_C _).pow s
  have hBm : ∀ l : ℕ, ((shiftPolyB n s).comp (Polynomial.X + Polynomial.C (l : ℚ))).Monic := fun l => by
    unfold shiftPolyB
    rw [Polynomial.pow_comp, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp]
    have hre : Polynomial.X + Polynomial.C (l : ℚ) - Polynomial.C ((n : ℚ) / 2) =
        Polynomial.X + Polynomial.C ((l : ℚ) - (n : ℚ) / 2) := by rw [Polynomial.C_sub]; ring
    rw [hre]
    exact (Polynomial.monic_X_add_C _).pow s
  have hTm : ∀ l : ℕ, ((orbitDiscrepancyPoly n U).comp (Polynomial.X + Polynomial.C (l : ℚ))).Monic := fun l => by
    unfold orbitDiscrepancyPoly
    rw [Polynomial.prod_comp]
    apply Polynomial.monic_prod_of_monic
    intro θ _
    simp only [Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp]
    have h1 : Polynomial.X + Polynomial.C (l : ℚ) - Polynomial.C (θ + (n : ℚ) / 2 - 1) =
        Polynomial.X + Polynomial.C ((l : ℚ) - (θ + (n : ℚ) / 2 - 1)) := by
      simp only [Polynomial.C_sub, Polynomial.C_add]; ring
    have h2 : Polynomial.X + Polynomial.C (l : ℚ) + Polynomial.C (θ + (n : ℚ) / 2) =
        Polynomial.X + Polynomial.C ((l : ℚ) + (θ + (n : ℚ) / 2)) := by
      simp only [Polynomial.C_add]; ring
    rw [h1, h2]
    exact (Polynomial.monic_X_add_C _).mul (Polynomial.monic_X_add_C _)
  have hmonic : (shiftMultiplier n s k U j).Monic := by
    unfold shiftMultiplier
    exact (Polynomial.monic_prod_of_monic _ _ (fun l _ => ((hAm l).pow 2).mul (hTm l))).mul
      (Polynomial.monic_prod_of_monic _ _ (fun l _ => ((hAm l).mul (hBm l)).mul (hTm l)))
  exact hmonic.ne_zero

/-- Ratio identity: `M_j(z) * R_hat(z + j) = M_0(z) * R_hat(z)` for `j ≤ k` off kernel poles. -/
lemma shiftMultiplier_mul_centeredKernelC {n s k : ℕ} (U : Finset ℚ) {j : ℕ} (hjk : j ≤ k) (z : ℂ)
    (hpoles : ∀ l ≤ j, risingFacC (z + (l : ℂ) - (n : ℂ) / 2) (n + 1) ≠ 0) :
    ((shiftMultiplier n s k U j).map (algebraMap ℚ ℂ)).eval z * centeredKernelC n s (z + (j : ℂ)) =
      ((shiftMultiplier n s k U 0).map (algebraMap ℚ ℂ)).eval z * centeredKernelC n s z := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hjk' : j ≤ k := by omega
    have hstep := shiftA_mul_centeredKernelC n s (z + (j : ℂ))
      (hpoles j (by omega)) (by simpa [add_assoc] using hpoles (j + 1) le_rfl)
    have hM1 : ((shiftMultiplier n s k U (j + 1)).map (algebraMap ℚ ℂ)).eval z *
        centeredKernelC n s (z + ((j + 1 : ℕ) : ℂ)) =
        ((shiftMultiplier n s k U j).map (algebraMap ℚ ℂ)).eval z *
        centeredKernelC n s (z + (j : ℂ)) := by
      unfold shiftMultiplier
      rw [Finset.prod_range_succ]
      have hIco : Finset.Ico j k = insert j (Finset.Ico (j + 1) k) := by
        ext l; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hIco, Finset.prod_insert (by simp)]
      simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_comp, Polynomial.map_add,
        Polynomial.map_X, Polynomial.map_C, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
        eq_ratCast, Rat.cast_natCast]
      have hz1 : z + ((j + 1 : ℕ) : ℂ) = z + (j : ℂ) + 1 := by push_cast; ring
      rw [hz1]
      set P1 := ((∏ l ∈ Finset.range j,
          ((shiftPolyA n s).comp (Polynomial.X + Polynomial.C (l : ℚ))) ^ 2 *
            (orbitDiscrepancyPoly n U).comp (Polynomial.X + Polynomial.C (l : ℚ))).map (algebraMap ℚ ℂ)).eval z
      set P2 := ((∏ l ∈ Finset.Ico (j + 1) k,
          (shiftPolyA n s).comp (Polynomial.X + Polynomial.C (l : ℚ)) *
            (shiftPolyB n s).comp (Polynomial.X + Polynomial.C (l : ℚ)) *
            (orbitDiscrepancyPoly n U).comp (Polynomial.X + Polynomial.C (l : ℚ))).map (algebraMap ℚ ℂ)).eval z
      set Tj := ((orbitDiscrepancyPoly n U).map (algebraMap ℚ ℂ)).eval (z + (j : ℂ))
      set Aj := ((shiftPolyA n s).map (algebraMap ℚ ℂ)).eval (z + (j : ℂ))
      set Bj := ((shiftPolyB n s).map (algebraMap ℚ ℂ)).eval (z + (j : ℂ))
      calc
        P1 * (Aj ^ 2 * Tj) * P2 * centeredKernelC n s (z + (j : ℂ) + 1)
          = P1 * Aj * Tj * P2 * (Aj * centeredKernelC n s (z + (j : ℂ) + 1)) := by ring
        _ = P1 * Aj * Tj * P2 * (Bj * centeredKernelC n s (z + (j : ℂ))) := by rw [hstep]
        _ = P1 * (Aj * Bj * Tj * P2) * centeredKernelC n s (z + (j : ℂ)) := by ring
    rw [hM1]
    exact ih hjk' (fun l hl => hpoles l (by omega))

/-- Iterated shift identity for `cauchyFb`. -/
lemma shiftMultiplier_mul_cauchyFb_eq_poly {n s k : ℕ} (hn0 : 0 < n) (hs : 2 ≤ s)
    (Bset : Finset ℕ) (Θ : ℕ → Finset ℚ)
    (hΘ : ∀ b ∈ Bset, ∀ θ ∈ Θ b, (0 : ℚ) < θ)
    {b : ℕ} (hb : b ∈ Bset) {j : ℕ} (hjk : j ≤ k) :
    ∃ R : ℂ[X], ∀ z : ℂ,
      (∀ θ ∈ Θ b, ∀ l ≤ j, ∀ ν : ℕ,
        z + (l : ℂ) ≠ (((ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2 : ℝ) : ℂ) ∧
        z + (l : ℂ) ≠ -(((ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2 : ℝ) : ℂ)) →
      ((shiftMultiplier n s k (Bset.biUnion Θ) j).map (algebraMap ℚ ℂ)).eval z * cauchyFb n s Θ b (z + (j : ℂ)) =
        ((shiftMultiplier n s k (Bset.biUnion Θ) 0).map (algebraMap ℚ ℂ)).eval z * cauchyFb n s Θ b z +
          R.eval z := by
  set U := Bset.biUnion Θ
  induction j with
  | zero => exact ⟨0, fun z _ => by simp⟩
  | succ j ih =>
    rcases ih (by omega) with ⟨Rprev, hRprev⟩
    have hQ : ∀ θ : Θ b, ∃ Q : ℂ[X], ∀ w : ℂ,
        (∀ ν : ℕ, w ≠ (((ν : ℝ) + (θ.1 : ℝ) + (n : ℝ) / 2 : ℝ) : ℂ) ∧
                  w ≠ -(((ν : ℝ) + (θ.1 : ℝ) + (n : ℝ) / 2 : ℝ) : ℂ) ∧
                  w + 1 ≠ (((ν : ℝ) + (θ.1 : ℝ) + (n : ℝ) / 2 : ℝ) : ℂ) ∧
                  w + 1 ≠ -(((ν : ℝ) + (θ.1 : ℝ) + (n : ℝ) / 2 : ℝ) : ℂ)) →
        ((orbitDiscrepancyPoly n U).map (algebraMap ℚ ℂ)).eval w *
          (((shiftPolyA n s).map (algebraMap ℚ ℂ)).eval w * cauchyOrbit n s (θ.1 : ℝ) (w + 1) -
           ((shiftPolyB n s).map (algebraMap ℚ ℂ)).eval w * cauchyOrbit n s (θ.1 : ℝ) w) = Q.eval w :=
      fun θ => shift_cauchyOrbit_eq_poly hn0 hs U (Finset.mem_biUnion.mpr ⟨b, hb, θ.2⟩) (hΘ b hb θ.1 θ.2)
    choose Qθ hQθ using hQ
    let P1 : ℚ[X] := ∏ l ∈ Finset.range j,
      ((shiftPolyA n s).comp (Polynomial.X + Polynomial.C (l : ℚ))) ^ 2 *
        (orbitDiscrepancyPoly n U).comp (Polynomial.X + Polynomial.C (l : ℚ))
    let P2 : ℚ[X] := ∏ l ∈ Finset.Ico (j + 1) k,
      (shiftPolyA n s).comp (Polynomial.X + Polynomial.C (l : ℚ)) *
        (shiftPolyB n s).comp (Polynomial.X + Polynomial.C (l : ℚ)) *
        (orbitDiscrepancyPoly n U).comp (Polynomial.X + Polynomial.C (l : ℚ))
    let Qstep : ℂ[X] :=
      (P1.map (algebraMap ℚ ℂ)) * (((shiftPolyA n s).comp (Polynomial.X + Polynomial.C (j : ℚ))).map (algebraMap ℚ ℂ)) *
      (P2.map (algebraMap ℚ ℂ)) * (∑ θ : Θ b, (Qθ θ).comp (Polynomial.X + Polynomial.C (j : ℂ)))
    refine ⟨Rprev + Qstep, fun z hz => ?_⟩
    have hprev := hRprev z (fun θ hθ l hl ν => hz θ hθ l (by omega) ν)
    have hstep_sum :
        ((shiftMultiplier n s k U (j + 1)).map (algebraMap ℚ ℂ)).eval z * cauchyFb n s Θ b (z + ((j + 1 : ℕ) : ℂ)) -
        ((shiftMultiplier n s k U j).map (algebraMap ℚ ℂ)).eval z * cauchyFb n s Θ b (z + (j : ℂ)) =
        Qstep.eval z := by
      have hMdiff : ∀ (f1 f2 : ℂ),
          ((shiftMultiplier n s k U (j + 1)).map (algebraMap ℚ ℂ)).eval z * f1 -
          ((shiftMultiplier n s k U j).map (algebraMap ℚ ℂ)).eval z * f2 =
          (P1.map (algebraMap ℚ ℂ)).eval z *
            (((shiftPolyA n s).map (algebraMap ℚ ℂ)).eval (z + (j : ℂ))) *
            (P2.map (algebraMap ℚ ℂ)).eval z *
            (((orbitDiscrepancyPoly n U).map (algebraMap ℚ ℂ)).eval (z + (j : ℂ)) *
              (((shiftPolyA n s).map (algebraMap ℚ ℂ)).eval (z + (j : ℂ)) * f1 -
               ((shiftPolyB n s).map (algebraMap ℚ ℂ)).eval (z + (j : ℂ)) * f2)) := by
        intro f1 f2
        unfold shiftMultiplier
        rw [Finset.prod_range_succ]
        have hIco : Finset.Ico j k = insert j (Finset.Ico (j + 1) k) := by
          ext l; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hIco, Finset.prod_insert (by simp)]
        dsimp [P1, P2]
        simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_comp, Polynomial.map_add,
          Polynomial.map_X, Polynomial.map_C, Polynomial.eval_mul, Polynomial.eval_pow,
          Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
          eq_ratCast, Rat.cast_natCast]
        ring
      rw [hMdiff]
      have hz1 : z + ((j + 1 : ℕ) : ℂ) = z + (j : ℂ) + 1 := by push_cast; ring
      rw [hz1]
      unfold cauchyFb
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum,
          ← Finset.sum_attach (Θ b)]
      dsimp [Qstep]
      simp only [Polynomial.eval_mul, Polynomial.eval_finsetSum, Polynomial.eval_comp,
        Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, Polynomial.map_comp,
        Polynomial.map_add, Polynomial.map_X, Polynomial.map_C, eq_ratCast, Rat.cast_natCast]
      congr 1
      apply Finset.sum_congr rfl
      intro θ _
      apply hQθ θ (z + (j : ℂ))
      intro ν
      have h1 := hz θ.1 θ.2 j (by omega) ν
      have h2 := hz θ.1 θ.2 (j + 1) le_rfl ν
      have hadd : z + ((j + 1 : ℕ) : ℂ) = z + (j : ℂ) + 1 := by push_cast; ring
      rw [hadd] at h2
      exact ⟨h1.1, h1.2, h2.1, h2.2⟩
    rw [Polynomial.eval_add]
    linear_combination hprev + hstep_sum

/-- Main shift elimination identity (`paper.tex` eq. (3)):
`∑_{j=0}^k q_tilde_j(z) * M_j(z) * F(z + j) = C(z)` for a polynomial `C ∈ ℂ[X]`. -/
theorem shift_elimination_eq_poly {n s D k : ℕ} (hn0 : 0 < n) (hs : 2 ≤ s)
    (Bset : Finset ℕ) (Θ : ℕ → Finset ℚ) (P : ℕ → ℚ[X])
    (hΘ : ∀ b ∈ Bset, ∀ θ ∈ Θ b, (0 : ℚ) < θ)
    (hPdeg : ∀ b ∈ Bset, (P b).natDegree ≤ D)
    (hPeven : ∀ b ∈ Bset, (P b).comp (-Polynomial.X) = P b)
    (hdeg : D + 2 ≤ (n + 1) * s)
    (qTilde : Fin (k + 1) → ℚ[X])
    (hannih : ∀ b ∈ Bset, ∑ j : Fin (k + 1), qTilde j * (P b).comp (Polynomial.X + Polynomial.C (j.1 : ℚ)) = 0) :
    ∃ C : ℂ[X], ∀ z : ℂ,
      (∀ b ∈ Bset, ∀ θ ∈ Θ b, ∀ l ≤ k, ∀ ν : ℕ,
        z + (l : ℂ) ≠ (((ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2 : ℝ) : ℂ) ∧
        z + (l : ℂ) ≠ -(((ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2 : ℝ) : ℂ)) →
      ∑ j : Fin (k + 1),
        ((qTilde j).map (algebraMap ℚ ℂ)).eval z *
          ((shiftMultiplier n s k (Bset.biUnion Θ) j.1).map (algebraMap ℚ ℂ)).eval z *
          cauchyF n s Bset Θ P (z + (j.1 : ℂ)) = C.eval z := by
  rcases cauchyF_eq_sum_P_mul_cauchyFb_add_poly Bset Θ P hΘ hPdeg hPeven hdeg with ⟨PiPoly, hPi⟩
  choose R hR using fun (b : Bset) (j : Fin (k + 1)) =>
    shiftMultiplier_mul_cauchyFb_eq_poly hn0 hs Bset Θ hΘ b.2 (Nat.lt_succ_iff.mp j.2)
  set U := Bset.biUnion Θ
  let C : ℂ[X] :=
    ∑ j : Fin (k + 1),
      ((qTilde j).map (algebraMap ℚ ℂ)) *
        ((∑ b : Bset, (((P b.1).comp (Polynomial.X + Polynomial.C (j.1 : ℚ))).map (algebraMap ℚ ℂ)) * R b j) +
         ((shiftMultiplier n s k U j.1).map (algebraMap ℚ ℂ)) * PiPoly.comp (Polynomial.X + Polynomial.C (j.1 : ℂ)))
  refine ⟨C, fun z hz => ?_⟩
  have hterm : ∀ j : Fin (k + 1),
      ((qTilde j).map (algebraMap ℚ ℂ)).eval z *
        ((shiftMultiplier n s k U j.1).map (algebraMap ℚ ℂ)).eval z *
        cauchyF n s Bset Θ P (z + (j.1 : ℂ)) =
      (∑ b ∈ Bset,
        ((qTilde j).map (algebraMap ℚ ℂ)).eval z *
          ((P b).map (algebraMap ℚ ℂ)).eval (z + (j.1 : ℂ)) *
          (((shiftMultiplier n s k U 0).map (algebraMap ℚ ℂ)).eval z * cauchyFb n s Θ b z)) +
      ((qTilde j).map (algebraMap ℚ ℂ)).eval z *
        ((∑ b : Bset, ((P b.1).map (algebraMap ℚ ℂ)).eval (z + (j.1 : ℂ)) * (R b j).eval z) +
         ((shiftMultiplier n s k U j.1).map (algebraMap ℚ ℂ)).eval z * PiPoly.eval (z + (j.1 : ℂ))) := by
    intro j
    rw [hPi (z + (j.1 : ℂ)) (fun b hb θ hθ ν => hz b hb θ hθ j.1 (Nat.lt_succ_iff.mp j.2) ν)]
    rw [mul_add, mul_add, ← Finset.sum_attach Bset, Finset.mul_sum, Finset.mul_sum]
    have hsplit : ∑ b ∈ Bset.attach,
        ((qTilde j).map (algebraMap ℚ ℂ)).eval z *
          ((shiftMultiplier n s k U j.1).map (algebraMap ℚ ℂ)).eval z *
          (((P b.1).map (algebraMap ℚ ℂ)).eval (z + (j.1 : ℂ)) * cauchyFb n s Θ b.1 (z + (j.1 : ℂ))) =
        (∑ b ∈ Bset.attach,
          ((qTilde j).map (algebraMap ℚ ℂ)).eval z *
            ((P b.1).map (algebraMap ℚ ℂ)).eval (z + (j.1 : ℂ)) *
            (((shiftMultiplier n s k U 0).map (algebraMap ℚ ℂ)).eval z * cauchyFb n s Θ b.1 z)) +
        ∑ b : Bset,
          ((qTilde j).map (algebraMap ℚ ℂ)).eval z *
            (((P b.1).map (algebraMap ℚ ℂ)).eval (z + (j.1 : ℂ)) * (R b j).eval z) := by
      have huniv : (Finset.univ : Finset Bset) = Bset.attach := Finset.univ_eq_attach Bset
      rw [huniv, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro b _
      have hRbj := hR b j z (fun θ hθ l hl ν => hz b.1 b.2 θ hθ l (hl.trans (Nat.lt_succ_iff.mp j.2)) ν)
      calc
        ((qTilde j).map (algebraMap ℚ ℂ)).eval z *
            ((shiftMultiplier n s k U j.1).map (algebraMap ℚ ℂ)).eval z *
            (((P b.1).map (algebraMap ℚ ℂ)).eval (z + (j.1 : ℂ)) * cauchyFb n s Θ b.1 (z + (j.1 : ℂ)))
          = ((qTilde j).map (algebraMap ℚ ℂ)).eval z * ((P b.1).map (algebraMap ℚ ℂ)).eval (z + (j.1 : ℂ)) *
              (((shiftMultiplier n s k U j.1).map (algebraMap ℚ ℂ)).eval z * cauchyFb n s Θ b.1 (z + (j.1 : ℂ))) := by ring
        _ = ((qTilde j).map (algebraMap ℚ ℂ)).eval z * ((P b.1).map (algebraMap ℚ ℂ)).eval (z + (j.1 : ℂ)) *
              (((shiftMultiplier n s k U 0).map (algebraMap ℚ ℂ)).eval z * cauchyFb n s Θ b.1 z + (R b j).eval z) := by rw [hRbj]
        _ = _ := by ring
    rw [hsplit, Finset.sum_attach Bset (fun b =>
          ((qTilde j).map (algebraMap ℚ ℂ)).eval z *
            ((P b).map (algebraMap ℚ ℂ)).eval (z + (j.1 : ℂ)) *
            (((shiftMultiplier n s k U 0).map (algebraMap ℚ ℂ)).eval z * cauchyFb n s Θ b z))]
    ring
  rw [Finset.sum_congr rfl (fun j _ => hterm j), Finset.sum_add_distrib]
  have hfirst0 : ∑ j : Fin (k + 1), ∑ b ∈ Bset,
      ((qTilde j).map (algebraMap ℚ ℂ)).eval z *
        ((P b).map (algebraMap ℚ ℂ)).eval (z + (j.1 : ℂ)) *
        (((shiftMultiplier n s k U 0).map (algebraMap ℚ ℂ)).eval z * cauchyFb n s Θ b z) = 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro b hb
    rw [← Finset.sum_mul]
    have ha := congr_arg (fun p : ℚ[X] => (p.map (algebraMap ℚ ℂ)).eval z) (hannih b hb)
    simp only [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_comp, Polynomial.map_add,
      Polynomial.map_X, Polynomial.map_C, Polynomial.map_zero, Polynomial.eval_finsetSum,
      Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_C, Polynomial.eval_zero, eq_ratCast, Rat.cast_natCast] at ha
    rw [ha, zero_mul]
  rw [hfirst0, zero_add]
  dsimp [C]
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_add,
    Polynomial.eval_comp, Polynomial.eval_X, Polynomial.eval_C, Polynomial.map_comp,
    Polynomial.map_add, Polynomial.map_X, Polynomial.map_C, eq_ratCast, Rat.cast_natCast]

end OddZetaCount
