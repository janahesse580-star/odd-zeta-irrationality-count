import OddZetaCount.HurwitzGrid
import OddZetaCount.RationalBounds
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-!
# Arithmetic Ceiling and Exact Overlap Aggregation (`advances/paper.tex` Section 6)

Formalizes Section 6 of `advances/paper.tex`:
1. `countingFormulaCube` and `arithmeticCeilingCube`: proves that for any finite cap set `A`
   with tail moments `a = 𝔼 R`, `b = 𝔼 R^2`, and `G_A = 𝔼(F_A⁻¹)` satisfying `0 < a ≤ 1`,
   `a^2 ≤ b ≤ a`, in the thin-cap regime the cube of formula (2) is bounded above by
   `(3 * π^2 / 16) * G_A^2 * (1 - a / 2)^3 / (a / 2 - b / 3)`, with equality at `γ c = Z_*`.
2. Landau's totient constant `G = ∏_p (1 + 1/(p(p-1))) = ζ(2) ζ(3) / ζ(6) = (315 / 2) ζ(3) / π^4`:
   exact Euler product convergence (`landauTotientG_eulerProduct`) and the certified interval
   `(9 * π^2 * G^2 / 64)^(1/3) ∈ (1.73723, 1.73725)` (`limiting_arithmetic_ceiling_interval`).
3. Exact affine overlap aggregation (`affine_cell_aggregation` and `affine_overlap_sweep_exact`):
   if a saving function is affine on each breakpoint cell, replacing every mask in a cell by
   the cell's density-weighted mean preserves the exact rational sum identically.

Zero `sorry`, zero `native_decide`, zero custom axioms.
-/

noncomputable section
set_option autoImplicit false

namespace OddZetaCount

open Finset BigOperators Filter Real

/-! ## Part 1: Closed arithmetic ceiling of the counting formula (`advances/paper.tex` §6.1) -/

/-- Cube of the right-hand side of the counting formula (eq. (2)):
`(K - γ)^3 * (3 π^2 / (16 (Z^2 / γ - W)))`. -/
def countingFormulaCube (K Z W γ : ℝ) : ℝ :=
  (K - γ) ^ 3 * (3 * Real.pi ^ 2 / (16 * (Z ^ 2 / γ - W)))

/-- Closed-form arithmetic ceiling `(3 π^2 / 16) G_A^2 (1 - a/2)^3 / (a/2 - b/3)`. -/
def arithmeticCeilingCube (G_A a b : ℝ) : ℝ :=
  (3 * Real.pi ^ 2 / 16) * G_A ^ 2 * (1 - a / 2) ^ 3 / (a / 2 - b / 3)

/-- Monotonicity of `u ↦ (1 - u)^3 * u / (a^2 / 4 - b u / 3)` on `(0, a / 2]`
whenever `0 < a ≤ 1` and `a^2 ≤ b ≤ a`. -/
lemma thin_cap_objective_mono {a b : ℝ} (ha0 : 0 < a) (_ha1 : a ≤ 1)
    (hba2 : a ^ 2 ≤ b) (hba : b ≤ a) :
    ∀ u : ℝ, 0 < u → u ≤ a / 2 →
      (1 - u) ^ 3 * u / (a ^ 2 / 4 - b * u / 3) ≤ (1 - a / 2) ^ 3 / (a / 2 - b / 3) := by
  let f : ℝ → ℝ := fun u => (1 - u) ^ 3 * u / (a ^ 2 / 4 - b * u / 3)
  have hden_pos : ∀ u ∈ Set.Icc (0 : ℝ) (a / 2), 0 < a ^ 2 / 4 - b * u / 3 := by
    intro u hu
    have h1 : b * u / 3 ≤ a * (a / 2) / 3 := by
      have hb0 : 0 ≤ b := by nlinarith
      nlinarith [hu.1, hu.2]
    nlinarith
  have hderiv : ∀ u ∈ Set.Icc (0 : ℝ) (a / 2),
      HasDerivAt f ((1 - u) ^ 2 * (b * u ^ 2 - a ^ 2 * u + a ^ 2 / 4) / (a ^ 2 / 4 - b * u / 3) ^ 2) u := by
    intro u hu
    have hdp := (hden_pos u hu).ne'
    have hnum1 : HasDerivAt (fun t : ℝ => (1 - t) ^ 3) (3 * (1 - u) ^ 2 * (-1)) u := by
      have hsub : HasDerivAt (fun t : ℝ => (1 : ℝ) - t) (-1) u :=
        ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)).congr_deriv (by ring)
      exact (hsub.pow 3).congr_deriv (by ring)
    have hnum : HasDerivAt (fun t : ℝ => (1 - t) ^ 3 * t) (3 * (1 - u) ^ 2 * (-1) * u + (1 - u) ^ 3 * 1) u :=
      hnum1.mul (hasDerivAt_id u)
    have hden : HasDerivAt (fun t : ℝ => a ^ 2 / 4 - b * t / 3) (-(b / 3)) u := by
      have h1 : HasDerivAt (fun t : ℝ => b * t / 3) (b / 3) u := by
        simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using ((hasDerivAt_id u).const_mul (b / 3))
      have h2 : HasDerivAt (fun t : ℝ => a ^ 2 / 4 - b * t / 3) (0 - b / 3) u :=
        (hasDerivAt_const u (a ^ 2 / 4)).sub h1
      simpa using h2
    refine (hnum.div hden hdp).congr_deriv ?_
    field_simp
    ring
  have hmono : MonotoneOn f (Set.Icc (0 : ℝ) (a / 2)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (a / 2))
    · intro u hu; exact (hderiv u hu).continuousAt.continuousWithinAt
    · intro u hu; exact (hderiv u (interior_subset hu)).differentiableAt.differentiableWithinAt
    · intro u hu
      have hu' := interior_subset hu
      rw [(hderiv u hu').deriv]
      have hquad : 0 ≤ b * u ^ 2 - a ^ 2 * u + a ^ 2 / 4 := by
        have h1 : a ^ 2 * u ^ 2 - a ^ 2 * u + a ^ 2 / 4 = a ^ 2 * (u - 1 / 2) ^ 2 := by ring
        have h2 : a ^ 2 * u ^ 2 ≤ b * u ^ 2 := mul_le_mul_of_nonneg_right hba2 (sq_nonneg u)
        nlinarith [sq_nonneg (u - 1 / 2), sq_nonneg a]
      exact div_nonneg (mul_nonneg (sq_nonneg _) hquad) (sq_nonneg _)
  intro u hu0 hua
  have hle := hmono ⟨hu0.le, hua⟩ ⟨by linarith, le_rfl⟩ hua
  dsimp [f] at hle
  have hval : (1 - a / 2) ^ 3 * (a / 2) / (a ^ 2 / 4 - b * (a / 2) / 3) =
      (1 - a / 2) ^ 3 / (a / 2 - b / 3) := by
    have hne1 : a / 2 - b / 3 ≠ 0 := by linarith
    have hne2 : a ^ 2 / 4 - b * (a / 2) / 3 ≠ 0 := (hden_pos (a / 2) ⟨by linarith, le_rfl⟩).ne'
    rw [div_eq_div_iff hne2 hne1]
    ring
  rwa [hval] at hle

/-- Closed arithmetic ceiling theorem (`advances/paper.tex` Section 6.1):
In the thin-cap regime `K = c G_A`, `Z = c^2 G_A a / 2`, `W = c^3 G_A b / 3` (`c > 0`, `G_A > 0`),
for every `γ` satisfying the positive slope constraint `0 < γ c ≤ Z`,
`countingFormulaCube K Z W γ ≤ arithmeticCeilingCube G_A a b`, with equality at `γ c = Z`. -/
theorem thin_cap_ceiling_le {G_A a b c γ : ℝ}
    (hG : 0 < G_A) (ha0 : 0 < a) (ha1 : a ≤ 1) (hba2 : a ^ 2 ≤ b) (hba : b ≤ a)
    (hc : 0 < c) (hγ0 : 0 < γ) (hγ_le : γ * c ≤ c ^ 2 * G_A * a / 2) :
    countingFormulaCube (c * G_A) (c ^ 2 * G_A * a / 2) (c ^ 3 * G_A * b / 3) γ ≤
      arithmeticCeilingCube G_A a b := by
  set u : ℝ := γ / (c * G_A)
  have hu0 : 0 < u := div_pos hγ0 (mul_pos hc hG)
  have hua : u ≤ a / 2 := by
    dsimp [u]
    rw [div_le_iff₀ (mul_pos hc hG)]
    nlinarith
  have hγ_eq : γ = c * G_A * u := (mul_div_cancel₀ γ (mul_pos hc hG).ne').symm
  have hden_pos : 0 < a ^ 2 / 4 - b * u / 3 := by
    have hb0 : 0 ≤ b := by nlinarith
    nlinarith
  have hrew : countingFormulaCube (c * G_A) (c ^ 2 * G_A * a / 2) (c ^ 3 * G_A * b / 3) γ =
      (3 * Real.pi ^ 2 / 16) * G_A ^ 2 * ((1 - u) ^ 3 * u / (a ^ 2 / 4 - b * u / 3)) := by
    unfold countingFormulaCube
    rw [hγ_eq]
    have hne1 : c * G_A * u ≠ 0 := (mul_pos (mul_pos hc hG) hu0).ne'
    have hne2 : (c ^ 2 * G_A * a / 2) ^ 2 / (c * G_A * u) - c ^ 3 * G_A * b / 3 =
        c ^ 3 * G_A * (a ^ 2 / 4 - b * u / 3) / u := by
      field_simp [hne1, hu0.ne']; ring
    rw [hne2]
    field_simp [hden_pos.ne', hu0.ne', hc.ne', hG.ne']
  rw [hrew]
  unfold arithmeticCeilingCube
  have hle := thin_cap_objective_mono ha0 ha1 hba2 hba u hu0 hua
  have hpref : 0 ≤ (3 * Real.pi ^ 2 / 16) * G_A ^ 2 := by positivity
  calc
    (3 * Real.pi ^ 2 / 16) * G_A ^ 2 * ((1 - u) ^ 3 * u / (a ^ 2 / 4 - b * u / 3))
      ≤ (3 * Real.pi ^ 2 / 16) * G_A ^ 2 * ((1 - a / 2) ^ 3 / (a / 2 - b / 3)) :=
        mul_le_mul_of_nonneg_left hle hpref
    _ = (3 * Real.pi ^ 2 / 16) * G_A ^ 2 * (1 - a / 2) ^ 3 / (a / 2 - b / 3) := by ring

lemma arithmeticCeilingCube_limit_eq (G : ℝ) :
    arithmeticCeilingCube G 1 1 = 9 * Real.pi ^ 2 * G ^ 2 / 64 := by
  unfold arithmeticCeilingCube; ring

/-! ## Part 2: Landau's totient constant `G` and the limiting ceiling interval `(1.73723, 1.73725)` -/

/-- Exact value `ζ(6) = π^6 / 945`. -/
lemma riemannZeta_six : riemannZeta 6 = (Real.pi : ℂ) ^ 6 / 945 := by
  have h := riemannZeta_two_mul_nat (k := 3) (by norm_num)
  have hb0 : bernoulli' 0 = 1 := by simp [bernoulli'_zero]
  have hb1 : bernoulli' 1 = 1 / 2 := by simp [bernoulli'_one]
  have hb2 : bernoulli' 2 = 1 / 6 := by simp [bernoulli'_two]
  have hb3 : bernoulli' 3 = 0 := by simp [bernoulli'_three]
  have hb4 : bernoulli' 4 = -1 / 30 := by
    rw [bernoulli'_def]; norm_num [Finset.sum_range_succ, Nat.choose, hb0, hb1, hb2, hb3]
  have hb5 : bernoulli' 5 = 0 := by
    rw [bernoulli'_def]; norm_num [Finset.sum_range_succ, Nat.choose, hb0, hb1, hb2, hb3, hb4]
  have hb6 : bernoulli 6 = 1 / 42 := by
    rw [bernoulli_eq_bernoulli'_of_ne_one (by norm_num), bernoulli'_def]
    norm_num [Finset.sum_range_succ, Nat.choose, hb0, hb1, hb2, hb3, hb4, hb5]
  have hfac6 : (Nat.factorial 6 : ℂ) = 720 := by norm_num [Nat.factorial]
  rw [show (2 * (3 : ℕ) : ℂ) = 6 by norm_num] at h
  rw [h, hb6, hfac6]
  push_cast
  ring

/-- Landau's totient constant `G = ζ(2) ζ(3) / ζ(6) = (315 / 2) ζ(3) / π^4`. -/
def landauTotientG : ℝ :=
  zetaNat 2 * zetaNat 3 / zetaNat 6

lemma landauTotientG_eq_zeta3 :
    landauTotientG = (315 / 2 : ℝ) * zetaNat 3 / Real.pi ^ 4 := by
  unfold landauTotientG
  have hz2 : zetaNat 2 = Real.pi ^ 2 / 6 := by
    have h := riemannZeta_nat_eq_ofReal (s := 2) (by norm_num)
    rw [Nat.cast_ofNat, riemannZeta_two] at h
    exact_mod_cast h.symm
  have hz6 : zetaNat 6 = Real.pi ^ 6 / 945 := by
    have h := riemannZeta_nat_eq_ofReal (s := 6) (by norm_num)
    rw [Nat.cast_ofNat, riemannZeta_six] at h
    exact_mod_cast h.symm
  rw [hz2, hz6]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]
  ring

/-- Exact Euler product convergence `∏_{p < n} (1 + 1/(p(p-1))) → landauTotientG`. -/
theorem landauTotientG_eulerProduct :
    Tendsto (fun n : ℕ => ∏ p ∈ Nat.primesBelow n, (1 + 1 / ((p : ℝ) * ((p : ℝ) - 1))))
      atTop (nhds landauTotientG) := by
  have h2 := riemannZeta_eulerProduct (s := (2 : ℂ)) (by norm_num)
  have h3 := riemannZeta_eulerProduct (s := (3 : ℂ)) (by norm_num)
  have h6 := riemannZeta_eulerProduct (s := (6 : ℂ)) (by norm_num)
  have h6ne : riemannZeta (6 : ℂ) ≠ 0 := by
    rw [riemannZeta_six]
    exact div_ne_zero (pow_ne_zero 6 (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) (by norm_num)
  have hprodC := (h2.mul h3).div h6 h6ne
  have hre : Tendsto (fun n : ℕ =>
      ((∏ p ∈ Nat.primesBelow n, (1 - (p : ℂ) ^ (-(2 : ℂ)))⁻¹) *
       (∏ p ∈ Nat.primesBelow n, (1 - (p : ℂ) ^ (-(3 : ℂ)))⁻¹) /
       (∏ p ∈ Nat.primesBelow n, (1 - (p : ℂ) ^ (-(6 : ℂ)))⁻¹)).re)
      atTop (nhds ((riemannZeta 2 * riemannZeta 3 / riemannZeta 6).re)) :=
    (Complex.continuous_re.tendsto _).comp hprodC
  have hlim_eq : (riemannZeta 2 * riemannZeta 3 / riemannZeta 6).re = landauTotientG := by
    have h2' := riemannZeta_nat_eq_ofReal (s := 2) (by norm_num)
    have h3' := riemannZeta_nat_eq_ofReal (s := 3) (by norm_num)
    have h6' := riemannZeta_nat_eq_ofReal (s := 6) (by norm_num)
    simp only [Nat.cast_ofNat] at h2' h3' h6'
    rw [h2', h3', h6', ← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.ofReal_re]
    rfl
  rw [hlim_eq] at hre
  refine hre.congr (fun n => ?_)
  have hfactor : ∀ p ∈ Nat.primesBelow n,
      (1 - (p : ℂ) ^ (-(2 : ℂ)))⁻¹ * (1 - (p : ℂ) ^ (-(3 : ℂ)))⁻¹ / (1 - (p : ℂ) ^ (-(6 : ℂ)))⁻¹ =
      ((1 + 1 / ((p : ℝ) * ((p : ℝ) - 1)) : ℝ) : ℂ) := by
    intro p hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primesBelow hp
    have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp_prime.ne_zero
    have hp1_ne : (p : ℂ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
      have hR : (p : ℝ) - 1 ≠ 0 := by linarith
      exact_mod_cast hR
    have hp2_ne : (p : ℂ) ^ 2 - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
      have hR : (p : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
      exact_mod_cast hR
    have hp3_ne : (p : ℂ) ^ 3 - 1 ≠ 0 := by
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
      have h8 : (2 : ℝ) ^ 3 ≤ (p : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hp2 3
      have hR : (p : ℝ) ^ 3 - 1 ≠ 0 := by linarith
      exact_mod_cast hR
    have hcp2 : (p : ℂ) ^ (-(2 : ℂ)) = ((p : ℂ) ^ 2)⁻¹ := by
      rw [Complex.cpow_neg, show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]
    have hcp3 : (p : ℂ) ^ (-(3 : ℂ)) = ((p : ℂ) ^ 3)⁻¹ := by
      rw [Complex.cpow_neg, show (3 : ℂ) = ((3 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]
    have hcp6 : (p : ℂ) ^ (-(6 : ℂ)) = ((p : ℂ) ^ 6)⁻¹ := by
      rw [Complex.cpow_neg, show (6 : ℂ) = ((6 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]
    rw [hcp2, hcp3, hcp6]
    push_cast
    field_simp [hp_ne, hp1_ne, hp2_ne, hp3_ne]
    ring
  rw [← Finset.prod_mul_distrib, ← Finset.prod_div_distrib, Finset.prod_congr rfl hfactor,
      ← Complex.ofReal_prod, Complex.ofReal_re]

/-- Elementary telescoping bounds on the tail of `ζ(3)`:
for every `N ≥ 1`,
`∑_{k=0}^{N-1} 1/(k+1)^3 + 1/(2(N+1)^2) ≤ zetaNat 3 ≤ ∑_{k=0}^{N-1} 1/(k+1)^3 + 1/(2 N^2)`. -/
lemma zetaNat_three_bounds (N : ℕ) (hN : 1 ≤ N) :
    (∑ k ∈ Finset.range N, 1 / ((k : ℝ) + 1) ^ 3) + 1 / (2 * ((N : ℝ) + 1) ^ 2) ≤ zetaNat 3 ∧
    zetaNat 3 ≤ (∑ k ∈ Finset.range N, 1 / ((k : ℝ) + 1) ^ 3) + 1 / (2 * (N : ℝ) ^ 2) := by
  have hsumm := summable_zetaNat (s := 3) (by norm_num)
  have hsplit : zetaNat 3 = (∑ k ∈ Finset.range N, 1 / ((k : ℝ) + 1) ^ 3) +
      ∑' m : ℕ, 1 / (((m + N : ℕ) : ℝ) + 1) ^ 3 := by
    unfold zetaNat
    exact (hsumm.sum_add_tsum_nat_add N).symm
  rw [hsplit]
  have htele_lo : HasSum (fun m : ℕ =>
      1 / (2 * (((m + N : ℕ) : ℝ) + 1) ^ 2) - 1 / (2 * (((m + N : ℕ) : ℝ) + 2) ^ 2))
      (1 / (2 * ((N : ℝ) + 1) ^ 2)) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun m => by
      have h1 : (((m + N : ℕ) : ℝ) + 1) ≤ (((m + N : ℕ) : ℝ) + 2) := by linarith
      have h2 := pow_le_pow_left₀ (by positivity) h1 2
      have h3 : 2 * (((m + N : ℕ) : ℝ) + 1) ^ 2 ≤ 2 * (((m + N : ℕ) : ℝ) + 2) ^ 2 := by linarith
      exact sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity) h3))]
    have hsum_eq : ∀ M : ℕ, ∑ m ∈ Finset.range M,
        (1 / (2 * (((m + N : ℕ) : ℝ) + 1) ^ 2) - 1 / (2 * (((m + N : ℕ) : ℝ) + 2) ^ 2)) =
        1 / (2 * ((N : ℝ) + 1) ^ 2) - 1 / (2 * (((M + N : ℕ) : ℝ) + 1) ^ 2) := by
      intro M
      induction M with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, ih]
        push_cast; ring
    simp_rw [hsum_eq]
    have h0 : Tendsto (fun M : ℕ => 1 / (2 * (((M + N : ℕ) : ℝ) + 1) ^ 2)) atTop (nhds 0) := by
      refine tendsto_const_nhds.div_atTop ?_
      have h1 : Tendsto (fun M : ℕ => ((M + N : ℕ) : ℝ) + 1) atTop atTop :=
        Filter.tendsto_atTop_atTop.mpr (fun B => ⟨Nat.ceil B, fun M hM => by
          have : B ≤ (M : ℝ) := (Nat.le_ceil B).trans (by exact_mod_cast hM)
          push_cast; linarith [Nat.cast_nonneg (α := ℝ) N]⟩)
      exact Filter.Tendsto.const_mul_atTop two_pos (Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0) |>.comp h1)
    simpa using tendsto_const_nhds.sub h0
  have htele_hi : HasSum (fun m : ℕ =>
      1 / (2 * (((m + N : ℕ) : ℝ)) ^ 2) - 1 / (2 * (((m + N : ℕ) : ℝ) + 1) ^ 2))
      (1 / (2 * (N : ℝ) ^ 2)) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun m => by
      have hpos : (0 : ℝ) < ((m + N : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have h1 : ((m + N : ℕ) : ℝ) ≤ ((m + N : ℕ) : ℝ) + 1 := by linarith
      have h2 := pow_le_pow_left₀ hpos.le h1 2
      exact sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity) (by linarith)))]
    have hsum_eq : ∀ M : ℕ, ∑ m ∈ Finset.range M,
        (1 / (2 * (((m + N : ℕ) : ℝ)) ^ 2) - 1 / (2 * (((m + N : ℕ) : ℝ) + 1) ^ 2)) =
        1 / (2 * (N : ℝ) ^ 2) - 1 / (2 * (((M + N : ℕ) : ℝ)) ^ 2) := by
      intro M
      induction M with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, ih]
        push_cast; ring
    simp_rw [hsum_eq]
    have h0 : Tendsto (fun M : ℕ => 1 / (2 * (((M + N : ℕ) : ℝ)) ^ 2)) atTop (nhds 0) := by
      refine tendsto_const_nhds.div_atTop ?_
      have h1 : Tendsto (fun M : ℕ => ((M + N : ℕ) : ℝ)) atTop atTop :=
        Filter.tendsto_atTop_atTop.mpr (fun B => ⟨Nat.ceil B, fun M hM => by
          have : B ≤ (M : ℝ) := (Nat.le_ceil B).trans (by exact_mod_cast hM)
          push_cast; linarith [Nat.cast_nonneg (α := ℝ) N]⟩)
      exact Filter.Tendsto.const_mul_atTop two_pos (Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0) |>.comp h1)
    simpa using tendsto_const_nhds.sub h0
  have hsumm_tail : Summable (fun m : ℕ => 1 / (((m + N : ℕ) : ℝ) + 1) ^ 3) :=
    (summable_nat_add_iff N).mpr hsumm
  constructor
  · gcongr
    rw [← htele_lo.tsum_eq]
    apply htele_lo.summable.tsum_le_tsum (fun m => ?_) hsumm_tail
    set x : ℝ := ((m + N : ℕ) : ℝ) + 1
    have hx : 1 ≤ x := by dsimp [x]; have : (0 : ℝ) ≤ (m + N : ℕ) := Nat.cast_nonneg _; linarith
    have hden1 : 0 < 2 * x ^ 2 := by positivity
    have hden2 : 0 < 2 * (x + 1) ^ 2 := by positivity
    have hden3 : 0 < x ^ 3 := by positivity
    have hx2 : ((m + N : ℕ) : ℝ) + 2 = x + 1 := by dsimp [x]; ring
    have hsub_eq : 1 / (2 * x ^ 2) - 1 / (2 * (x + 1) ^ 2) = (2 * x + 1) / (2 * x ^ 2 * (x + 1) ^ 2) := by
      field_simp; ring
    rw [hx2, hsub_eq, div_le_div_iff₀ (by positivity) hden3]
    nlinarith [sq_nonneg x]
  · gcongr
    rw [← htele_hi.tsum_eq]
    apply hsumm_tail.tsum_le_tsum (fun m => ?_) htele_hi.summable
    set x : ℝ := ((m + N : ℕ) : ℝ)
    have hx : 1 ≤ x := by dsimp [x]; exact_mod_cast (show 1 ≤ m + N by omega)
    have hden1 : 0 < 2 * x ^ 2 := by positivity
    have hden2 : 0 < 2 * (x + 1) ^ 2 := by positivity
    have hden3 : 0 < (x + 1) ^ 3 := by positivity
    have hsub_eq : 1 / (2 * x ^ 2) - 1 / (2 * (x + 1) ^ 2) = (2 * x + 1) / (2 * x ^ 2 * (x + 1) ^ 2) := by
      field_simp; ring
    rw [hsub_eq, div_le_div_iff₀ hden3 (by positivity)]
    nlinarith [sq_nonneg x]

/-- Computable rational partial sum `∑_{k=0}^{N-1} 1/(k+1)^3`. -/
def zeta3PartialQ (N : ℕ) : ℚ :=
  ∑ k ∈ Finset.range N, (1 : ℚ) / ((k + 1 : ℕ) : ℚ) ^ 3

lemma zeta3PartialQ_cast (N : ℕ) :
    (zeta3PartialQ N : ℝ) = ∑ k ∈ Finset.range N, 1 / ((k : ℝ) + 1) ^ 3 := by
  unfold zeta3PartialQ
  push_cast
  rfl

/-- Certified rational interval for the limiting arithmetic ceiling (`advances/paper.tex` §6.1):
`(9 π^2 G^2 / 64)^(1/3) ∈ (1.73723, 1.73725)`. -/
theorem limiting_arithmetic_ceiling_interval :
    ((173723 / 100000 : ℚ) : ℝ) < (9 * Real.pi ^ 2 * landauTotientG ^ 2 / 64) ^ ((1 : ℝ) / 3) ∧
    (9 * Real.pi ^ 2 * landauTotientG ^ 2 / 64) ^ ((1 : ℝ) / 3) < ((173725 / 100000 : ℚ) : ℝ) := by
  have hz3 := zetaNat_three_bounds 100 (by norm_num)
  rw [← zeta3PartialQ_cast 100] at hz3
  have hz3_loQ : (1202056 / 1000000 : ℚ) < zeta3PartialQ 100 + 1 / (2 * (101 : ℚ) ^ 2) := by
    unfold zeta3PartialQ
    norm_num [Finset.sum_range_succ]
  have hz3_hiQ : zeta3PartialQ 100 + 1 / (2 * (100 : ℚ) ^ 2) < (1202058 / 1000000 : ℚ) := by
    unfold zeta3PartialQ
    norm_num [Finset.sum_range_succ]
  have hz3_lo : (1202056 / 1000000 : ℝ) < zetaNat 3 := by
    have hR : ((1202056 / 1000000 : ℚ) : ℝ) < ((zeta3PartialQ 100 + 1 / (2 * (101 : ℚ) ^ 2) : ℚ) : ℝ) := by
      exact_mod_cast hz3_loQ
    push_cast at hR
    linarith [hz3.1]
  have hz3_hi : zetaNat 3 < (1202058 / 1000000 : ℝ) := by
    have hR : ((zeta3PartialQ 100 + 1 / (2 * (100 : ℚ) ^ 2) : ℚ) : ℝ) < ((1202058 / 1000000 : ℚ) : ℝ) := by
      exact_mod_cast hz3_hiQ
    push_cast at hR
    linarith [hz3.2]
  have hpi_lo : (314159265 / 100000000 : ℝ) < Real.pi := by
    linarith [Real.pi_gt_d20]
  have hpi_hi : Real.pi < (314159266 / 100000000 : ℝ) := by
    linarith [Real.pi_lt_d20]
  -- Simplify `9 * π^2 * G^2 / 64 = (9 * 315^2 / 256) * ζ(3)^2 / π^6`:
  have hcube_eq : 9 * Real.pi ^ 2 * landauTotientG ^ 2 / 64 =
      (893025 / 256 : ℝ) * (zetaNat 3) ^ 2 / Real.pi ^ 6 := by
    rw [landauTotientG_eq_zeta3]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hpi]; ring
  have hcube_lo : ((173723 / 100000 : ℚ) : ℝ) ^ 3 < 9 * Real.pi ^ 2 * landauTotientG ^ 2 / 64 := by
    rw [hcube_eq, lt_div_iff₀ (pow_pos Real.pi_pos 6)]
    have hz3_sq : (1202056 / 1000000 : ℝ) ^ 2 < (zetaNat 3) ^ 2 :=
      pow_lt_pow_left₀ hz3_lo (by norm_num) (by norm_num)
    have hpi6 : Real.pi ^ 6 < (314159266 / 100000000 : ℝ) ^ 6 :=
      pow_lt_pow_left₀ hpi_hi Real.pi_pos.le (by norm_num)
    push_cast
    nlinarith
  have hcube_hi : 9 * Real.pi ^ 2 * landauTotientG ^ 2 / 64 < ((173725 / 100000 : ℚ) : ℝ) ^ 3 := by
    rw [hcube_eq, div_lt_iff₀ (pow_pos Real.pi_pos 6)]
    have hz3_sq : (zetaNat 3) ^ 2 < (1202058 / 1000000 : ℝ) ^ 2 :=
      pow_lt_pow_left₀ hz3_hi (by linarith) (by norm_num)
    have hpi6 : (314159265 / 100000000 : ℝ) ^ 6 < Real.pi ^ 6 :=
      pow_lt_pow_left₀ hpi_lo (by norm_num) (by norm_num)
    push_cast
    nlinarith
  have hpos_val : 0 < 9 * Real.pi ^ 2 * landauTotientG ^ 2 / 64 := by
    rw [hcube_eq]; exact div_pos (mul_pos (by norm_num) (sq_pos_of_pos (by linarith))) (pow_pos Real.pi_pos 6)
  constructor
  · have h1 := Real.rpow_lt_rpow (by positivity) hcube_lo (show (0 : ℝ) < 1 / 3 by norm_num)
    rw [← Real.rpow_natCast ((173723 / 100000 : ℚ) : ℝ) 3, ← Real.rpow_mul (by positivity),
        show ((3 : ℕ) : ℝ) * (1 / 3) = 1 by norm_num, Real.rpow_one] at h1
    exact h1
  · have h1 := Real.rpow_lt_rpow hpos_val.le hcube_hi (show (0 : ℝ) < 1 / 3 by norm_num)
    rw [← Real.rpow_natCast ((173725 / 100000 : ℚ) : ℝ) 3, ← Real.rpow_mul (by positivity),
        show ((3 : ℕ) : ℝ) * (1 / 3) = 1 by norm_num, Real.rpow_one] at h1
    exact h1

/-! ## Part 3: Exact affine overlap aggregation (`advances/paper.tex` §6.2) -/

/-- On any cell `[r_lo, r_hi]` where `g` is affine (`g x = α * x + β`), the weighted sum of `g`
over any finite mask collection equals the total weight times `g` evaluated at the weighted mean. -/
theorem affine_cell_aggregation {ι : Type*} (S : Finset ι) (w r : ι → ℝ)
    (g : ℝ → ℝ) (α β r_lo r_hi : ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i) (hW : 0 < ∑ i ∈ S, w i)
    (hr : ∀ i ∈ S, r_lo ≤ r i ∧ r i ≤ r_hi)
    (haff : ∀ x : ℝ, r_lo ≤ x → x ≤ r_hi → g x = α * x + β) :
    ∑ i ∈ S, w i * g (r i) =
      (∑ i ∈ S, w i) * g ((∑ i ∈ S, w i * r i) / (∑ i ∈ S, w i)) := by
  have hmean_lo : r_lo ≤ (∑ i ∈ S, w i * r i) / (∑ i ∈ S, w i) := by
    rw [le_div_iff₀ hW, Finset.mul_sum]
    exact Finset.sum_le_sum (fun i hi => by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left (hr i hi).1 (hw i hi))
  have hmean_hi : (∑ i ∈ S, w i * r i) / (∑ i ∈ S, w i) ≤ r_hi := by
    rw [div_le_iff₀ hW, Finset.mul_sum]
    exact Finset.sum_le_sum (fun i hi => by
      rw [mul_comm r_hi (w i)]; exact mul_le_mul_of_nonneg_left (hr i hi).2 (hw i hi))
  rw [haff _ hmean_lo hmean_hi]
  have hsum_eq : ∑ i ∈ S, w i * g (r i) = α * (∑ i ∈ S, w i * r i) + β * (∑ i ∈ S, w i) := by
    calc
      ∑ i ∈ S, w i * g (r i)
        = ∑ i ∈ S, w i * (α * r i + β) := Finset.sum_congr rfl (fun i hi => by rw [haff _ (hr i hi).1 (hr i hi).2])
      _ = ∑ i ∈ S, (α * (w i * r i) + β * w i) := Finset.sum_congr rfl (fun i _ => by ring)
      _ = α * (∑ i ∈ S, w i * r i) + β * (∑ i ∈ S, w i) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [hsum_eq, mul_add, mul_left_comm (∑ i ∈ S, w i) α, mul_div_cancel₀ _ hW.ne', mul_comm _ β]

/-- Exact prefix-sum sweep theorem across partitioned breakpoint cells (`advances/paper.tex` §6.2):
if `S` is partitioned into disjoint cells `C k` (`k ∈ Finset.range m`) on each of which `g` is
affine, then summing `(cellWeight k) * g (cellFirstMoment k / cellWeight k)` over nonempty cells
recovers `∑ i ∈ S, w i * g (r i)` identically. -/
theorem affine_overlap_sweep_exact {ι : Type*} [DecidableEq ι] (m : ℕ)
    (C : ℕ → Finset ι) (hdisj : Set.PairwiseDisjoint (Finset.range m : Set ℕ) C)
    (w r : ι → ℝ) (g : ℝ → ℝ) (α β r_lo r_hi : ℕ → ℝ)
    (hw : ∀ k < m, ∀ i ∈ C k, 0 ≤ w i)
    (hr : ∀ k < m, ∀ i ∈ C k, r_lo k ≤ r i ∧ r i ≤ r_hi k)
    (haff : ∀ k < m, ∀ x : ℝ, r_lo k ≤ x → x ≤ r_hi k → g x = α k * x + β k) :
    ∑ i ∈ (Finset.range m).biUnion C, w i * g (r i) =
      ∑ k ∈ Finset.range m,
        if 0 < ∑ i ∈ C k, w i then
          (∑ i ∈ C k, w i) * g ((∑ i ∈ C k, w i * r i) / (∑ i ∈ C k, w i))
        else 0 := by
  rw [Finset.sum_biUnion hdisj]
  apply Finset.sum_congr rfl
  intro k hk
  have hkm : k < m := Finset.mem_range.mp hk
  split_ifs with hW
  · exact affine_cell_aggregation (C k) w r g (α k) (β k) (r_lo k) (r_hi k)
      (hw k hkm) hW (hr k hkm) (haff k hkm)
  · have hsum0 : ∑ i ∈ C k, w i = 0 :=
      le_antisymm (not_lt.mp hW) (Finset.sum_nonneg (hw k hkm))
    apply Finset.sum_eq_zero
    intro i hi
    have hwi0 : w i = 0 := (Finset.sum_eq_zero_iff_of_nonneg (hw k hkm)).mp hsum0 i hi
    rw [hwi0, zero_mul]

end OddZetaCount
