import OddZetaCount.CauchyShift
import Mathlib.Tactic

/-!
# Residue Limits, Nonvanishing of `C(z)`, and Lemma 2 (`paper.tex` Section 3, Part 2)

Completes the proof of Lemma 2 (Nonvanishing) of `paper.tex` Section 3:
1. `tendsto_residue_single_orbit` and `tendsto_residue_cauchyF`: exact residue limits of `cauchyF`
   at positive and negative grid points `±(ν₀ + θ₀ + n/2)`.
2. `shift_poly_C_ne_zero`: assuming `C = 0` leads to a 1-periodic solution `h_i(z)` of the
   `k × k` Casoratian system whose residue limits on an active orbit `ℤ + θ₀` force
   `P_sharp θ₀ = ∑ c_i S_i = -P_sharp θ₀`, contradicting `P_sharp θ₀ ≠ 0`.
3. `natDegree_basisV`, `mem_span_basisV_of_natDegree_lt`, `cauchyF_imag_decay`, and
   `norm_poly_imag_eventually_ge`.
4. `nonvanishing_lemma`: if `D + d + 2 ≤ (n + 1) * s` where
   `d = (k * D - R.card) + k * (2 * s + 2 * |U|) + 1`, then
   `∃ j < d, zetaLinearForm n s Bset Θ P (basisV n j) ≠ 0`.
-/

noncomputable section
set_option autoImplicit false

namespace OddZetaCount

open Finset BigOperators Polynomial Filter Complex Matrix

/-! ## Part 1: Residue limits of `cauchyF` at grid points -/

private lemma grid_gap_of_mem_Ioc {θ θ₀ : ℚ} (hθ0 : (0 : ℚ) < θ) (hθ1 : θ ≤ 1)
    (hθ₀0 : (0 : ℚ) < θ₀) (hθ₀1 : θ₀ ≤ 1) :
    ∃ δ : ℝ, 0 < δ ∧
      (∀ (a b : ℕ), (a ≠ b ∨ θ ≠ θ₀) → δ ≤ |((a : ℝ) + (θ₀ : ℝ)) - ((b : ℝ) + (θ : ℝ))|) ∧
      (∀ (a b n : ℕ), δ ≤ ((a : ℝ) + (θ₀ : ℝ) + (n : ℝ) / 2) + ((b : ℝ) + (θ : ℝ) + (n : ℝ) / 2)) := by
  have hθ_pos : (0 : ℝ) < (θ : ℝ) := by exact_mod_cast hθ0
  have hθ_le1 : (θ : ℝ) ≤ 1 := by exact_mod_cast hθ1
  have hθ₀_pos : (0 : ℝ) < (θ₀ : ℝ) := by exact_mod_cast hθ₀0
  have hθ₀_le1 : (θ₀ : ℝ) ≤ 1 := by exact_mod_cast hθ₀1
  have hlt1 : |(θ : ℝ) - (θ₀ : ℝ)| < 1 := by rw [abs_lt]; constructor <;> linarith
  let δ : ℝ := min (min (θ : ℝ) (θ₀ : ℝ))
    (if θ = θ₀ then 1 / 2 else min |(θ : ℝ) - (θ₀ : ℝ)| (1 - |(θ : ℝ) - (θ₀ : ℝ)|))
  have hδpos : 0 < δ := by
    dsimp [δ]
    apply lt_min (lt_min hθ_pos hθ₀_pos)
    split_ifs with h
    · norm_num
    · exact lt_min (abs_pos.mpr (sub_ne_zero.mpr (by exact_mod_cast h))) (by linarith)
  have hδ_le_half : δ ≤ 1 / 2 := by
    dsimp [δ]
    refine (min_le_right _ _).trans ?_
    split_ifs
    · exact le_rfl
    · by_cases h : |(θ : ℝ) - (θ₀ : ℝ)| ≤ 1 / 2
      · exact (min_le_left _ _).trans h
      · exact (min_le_right _ _).trans (by linarith)
  refine ⟨δ, hδpos, ?_, ?_⟩
  · intro a b hab
    have hsub_eq : ((a : ℝ) + (θ₀ : ℝ)) - ((b : ℝ) + (θ : ℝ)) =
        (((a : ℤ) - (b : ℤ) : ℤ) : ℝ) + ((θ₀ : ℝ) - (θ : ℝ)) := by push_cast; ring
    rw [hsub_eq]
    set m : ℤ := (a : ℤ) - (b : ℤ)
    set r : ℝ := (θ₀ : ℝ) - (θ : ℝ)
    have hr_abs : |r| = |(θ : ℝ) - (θ₀ : ℝ)| := by
      dsimp [r]; rw [← abs_neg]; congr 1; ring
    have hδ_comp : δ ≤ 1 - |(θ : ℝ) - (θ₀ : ℝ)| := by
      dsimp [δ]
      refine (min_le_right _ _).trans ?_
      split_ifs with h
      · subst h; simp; norm_num
      · exact min_le_right _ _
    by_cases hm0 : m = 0
    · have hθne : θ ≠ θ₀ := hab.resolve_left (by omega)
      rw [hm0, Int.cast_zero, zero_add, hr_abs]
      dsimp [δ]
      refine (min_le_right _ _).trans ?_
      simp only [hθne, ↓reduceIte]
      exact min_le_left _ _
    · by_cases hm1 : m = 1
      · rw [hm1, Int.cast_one]
        have hpos1 : 0 < 1 + r := by linarith [hr_abs ▸ hlt1, neg_abs_le r]
        rw [abs_of_pos hpos1]
        have := neg_abs_le r
        rw [hr_abs] at this
        linarith
      · by_cases hmm1 : m = -1
        · rw [hmm1, Int.cast_neg, Int.cast_one]
          have hneg1 : -1 + r < 0 := by linarith [hr_abs ▸ hlt1, le_abs_self r]
          rw [abs_of_neg hneg1]
          have := le_abs_self r
          rw [hr_abs] at this
          linarith
        · have hm2Z : (2 : ℤ) ≤ |m| := by
            rcases lt_or_gt_of_ne hm0 with hlt | hgt
            · rw [abs_of_neg hlt]; omega
            · rw [abs_of_pos hgt]; omega
          have hm2 : (2 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast hm2Z
          have htri := abs_sub_abs_le_abs_add (m : ℝ) r
          have hr1 : |r| ≤ 1 := by linarith [hr_abs ▸ hlt1]
          linarith
  · intro a b n
    have hδθ : δ ≤ (θ₀ : ℝ) := (min_le_left _ _).trans (min_le_right _ _)
    linarith [Nat.cast_nonneg (α := ℝ) a, Nat.cast_nonneg (α := ℝ) b, Nat.cast_nonneg (α := ℝ) n]

/-- Single-orbit residue limit of `ε * ∑'_ν R_n(ν+θ) P(x_ν) (1/(x₀+ε-x_ν) + 1/(x₀+ε+x_ν))`. -/
private lemma tendsto_residue_single_orbit {n s D : ℕ} {P : ℚ[X]} (hP : P.natDegree ≤ D)
    (hdeg : D + 2 ≤ (n + 1) * s)
    {θ θ₀ : ℚ} (hθ0 : (0 : ℚ) < θ) (hθ1 : θ ≤ 1) (hθ₀0 : (0 : ℚ) < θ₀) (hθ₀1 : θ₀ ≤ 1)
    (ν₀ : ℕ) (sgn : Bool) :
    let x₀ : ℝ := if sgn then ((ν₀ : ℝ) + (θ₀ : ℝ) + (n : ℝ) / 2) else -((ν₀ : ℝ) + (θ₀ : ℝ) + (n : ℝ) / 2)
    Tendsto (fun ε : ℝ => (ε : ℂ) * ∑' ν : ℕ,
        ((commonKernel n s ((ν : ℝ) + (θ : ℝ)) *
          ((P.map (algebraMap ℚ ℝ)).eval ((ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2)) : ℝ) : ℂ) *
        (1 / (((x₀ : ℂ) + (ε : ℂ)) - (((ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2 : ℝ) : ℂ)) +
         1 / (((x₀ : ℂ) + (ε : ℂ)) + (((ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2 : ℝ) : ℂ))))
      (nhdsWithin 0 {(0 : ℝ)}ᶜ)
      (nhds (if θ = θ₀ then
        ((commonKernel n s ((ν₀ : ℝ) + (θ₀ : ℝ)) *
          ((P.map (algebraMap ℚ ℝ)).eval ((ν₀ : ℝ) + (θ₀ : ℝ) + (n : ℝ) / 2)) : ℝ) : ℂ) else 0)) := by
  intro x₀
  have hθR : (0 : ℝ) < (θ : ℝ) := by exact_mod_cast hθ0
  have hθ₀R : (0 : ℝ) < (θ₀ : ℝ) := by exact_mod_cast hθ₀0
  rcases grid_gap_of_mem_Ioc hθ0 hθ1 hθ₀0 hθ₀1 with ⟨δ, hδpos, hgap_same, hgap_opp⟩
  have hbase : Summable (fun ν : ℕ => commonKernel n s ((ν : ℝ) + (θ : ℝ)) *
      |(P.map (algebraMap ℚ ℝ)).eval ((ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2)|) := by
    simpa [pow_zero, mul_one] using summable_kernel_poly_pow (m := 0) hP hdeg hθR
  set M : ℝ := (4 / δ) * ∑' ν : ℕ, commonKernel n s ((ν : ℝ) + (θ : ℝ)) *
      |(P.map (algebraMap ℚ ℝ)).eval ((ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2)|
  have hM0 : 0 ≤ M := mul_nonneg (by positivity) (tsum_nonneg (fun ν =>
    mul_nonneg (commonKernel_le_pow_inv n s (by positivity)).1.le (abs_nonneg _)))
  have hrest_lim : Tendsto (fun ε : ℝ => (ε : ℂ) * ∑' ν : ℕ, if ν = ν₀ then (0 : ℂ) else
      ((commonKernel n s ((ν : ℝ) + (θ : ℝ)) *
        ((P.map (algebraMap ℚ ℝ)).eval ((ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2)) : ℝ) : ℂ) *
      (1 / (((x₀ : ℂ) + (ε : ℂ)) - (((ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2 : ℝ) : ℂ)) +
       1 / (((x₀ : ℂ) + (ε : ℂ)) + (((ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2 : ℝ) : ℂ))))
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 0) := by
    rw [Metric.tendsto_nhds]
    intro η hη
    set r₀ : ℝ := min (δ / 2) (η / (M + 1))
    have hr₀ : 0 < r₀ := lt_min (by positivity) (by positivity)
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) hr₀)] with ε hε
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hε
    have hε_half : |ε| < δ / 2 := lt_of_lt_of_le hε (min_le_left _ _)
    have hε_eta : |ε| < η / (M + 1) := lt_of_lt_of_le hε (min_le_right _ _)
    rw [dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hterm_le : ∀ ν : ℕ, ‖if ν = ν₀ then (0 : ℂ) else
        ((commonKernel n s ((ν : ℝ) + (θ : ℝ)) *
          ((P.map (algebraMap ℚ ℝ)).eval ((ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2)) : ℝ) : ℂ) *
        (1 / (((x₀ : ℂ) + (ε : ℂ)) - (((ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2 : ℝ) : ℂ)) +
         1 / (((x₀ : ℂ) + (ε : ℂ)) + (((ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2 : ℝ) : ℂ)))‖ ≤
        (4 / δ) * (commonKernel n s ((ν : ℝ) + (θ : ℝ)) *
          |(P.map (algebraMap ℚ ℝ)).eval ((ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2)|) := by
      intro ν
      have hkt : 0 < commonKernel n s ((ν : ℝ) + (θ : ℝ)) :=
        (commonKernel_le_pow_inv n s (by positivity)).1
      by_cases hν : ν = ν₀
      · subst hν
        simp only [↓reduceIte, norm_zero]
        exact mul_nonneg (by positivity) (mul_nonneg hkt.le (abs_nonneg _))
      · simp only [hν, ↓reduceIte]
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hkt]
        have h1 : δ ≤ |x₀ - ((ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2)| := by
          dsimp [x₀]; cases sgn
          · simp only [Bool.false_eq_true, ↓reduceIte]
            have hneg : -((ν₀ : ℝ) + (θ₀ : ℝ) + (n : ℝ) / 2) - ((ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2) =
                -(((ν₀ : ℝ) + (θ₀ : ℝ) + (n : ℝ) / 2) + ((ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2)) := by ring
            rw [hneg, abs_neg, abs_of_pos (by positivity)]
            exact hgap_opp ν₀ ν n
          · simp only [↓reduceIte]
            have hsub : ((ν₀ : ℝ) + (θ₀ : ℝ) + (n : ℝ) / 2) - ((ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2) =
                ((ν₀ : ℝ) + (θ₀ : ℝ)) - ((ν : ℝ) + (θ : ℝ)) := by ring
            rw [hsub]
            exact hgap_same ν₀ ν (Or.inl (Ne.symm hν))
        have h2 : δ ≤ |x₀ + ((ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2)| := by
          dsimp [x₀]; cases sgn
          · simp only [Bool.false_eq_true, ↓reduceIte]
            have hsub : -((ν₀ : ℝ) + (θ₀ : ℝ) + (n : ℝ) / 2) + ((ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2) =
                -(((ν₀ : ℝ) + (θ₀ : ℝ)) - ((ν : ℝ) + (θ : ℝ))) := by ring
            rw [hsub, abs_neg]
            exact hgap_same ν₀ ν (Or.inl (Ne.symm hν))
          · simp only [↓reduceIte, abs_of_pos (by positivity : 0 < ((ν₀ : ℝ) + (θ₀ : ℝ) + (n : ℝ) / 2) +
                ((ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2))]
            exact hgap_opp ν₀ ν n
        have hden1 : δ / 2 ≤ ‖((x₀ : ℂ) + (ε : ℂ)) - (((ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2 : ℝ) : ℂ)‖ := by
          have hre : ((x₀ : ℂ) + (ε : ℂ)) - (((ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2 : ℝ) : ℂ) =
              ((x₀ - ((ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2) + ε : ℝ) : ℂ) := by push_cast; ring
          rw [hre, Complex.norm_real, Real.norm_eq_abs]
          have := abs_sub_abs_le_abs_add (x₀ - ((ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2)) ε
          linarith
        have hden2 : δ / 2 ≤ ‖((x₀ : ℂ) + (ε : ℂ)) + (((ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2 : ℝ) : ℂ)‖ := by
          have hre : ((x₀ : ℂ) + (ε : ℂ)) + (((ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2 : ℝ) : ℂ) =
              ((x₀ + ((ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2) + ε : ℝ) : ℂ) := by push_cast; ring
          rw [hre, Complex.norm_real, Real.norm_eq_abs]
          have := abs_sub_abs_le_abs_add (x₀ + ((ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2)) ε
          linarith
        have hsum_norm : ‖1 / (((x₀ : ℂ) + (ε : ℂ)) - (((ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2 : ℝ) : ℂ)) +
            1 / (((x₀ : ℂ) + (ε : ℂ)) + (((ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2 : ℝ) : ℂ))‖ ≤ 4 / δ := by
          have htri := norm_add_le
            (1 / (((x₀ : ℂ) + (ε : ℂ)) - (((ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2 : ℝ) : ℂ)))
            (1 / (((x₀ : ℂ) + (ε : ℂ)) + (((ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2 : ℝ) : ℂ)))
          simp only [norm_div, norm_one] at htri
          have hd1 := one_div_le_one_div_of_le (show 0 < δ / 2 by positivity) hden1
          have hd2 := one_div_le_one_div_of_le (show 0 < δ / 2 by positivity) hden2
          have hsum4 : 1 / (δ / 2) + 1 / (δ / 2) = 4 / δ := by field_simp; ring
          linarith
        have hmul := mul_le_mul_of_nonneg_left hsum_norm
          (mul_nonneg hkt.le (abs_nonneg ((P.map (algebraMap ℚ ℝ)).eval ((ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2))))
        linarith
    have hsumm_norm : Summable (fun ν : ℕ => ‖if ν = ν₀ then (0 : ℂ) else
        ((commonKernel n s ((ν : ℝ) + (θ : ℝ)) *
          ((P.map (algebraMap ℚ ℝ)).eval ((ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2)) : ℝ) : ℂ) *
        (1 / (((x₀ : ℂ) + (ε : ℂ)) - (((ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2 : ℝ) : ℂ)) +
         1 / (((x₀ : ℂ) + (ε : ℂ)) + (((ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2 : ℝ) : ℂ)))‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le (hbase.mul_left (4 / δ))
    have hbound_sum : ‖∑' ν : ℕ, if ν = ν₀ then (0 : ℂ) else
        ((commonKernel n s ((ν : ℝ) + (θ : ℝ)) *
          ((P.map (algebraMap ℚ ℝ)).eval ((ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2)) : ℝ) : ℂ) *
        (1 / (((x₀ : ℂ) + (ε : ℂ)) - (((ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2 : ℝ) : ℂ)) +
         1 / (((x₀ : ℂ) + (ε : ℂ)) + (((ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2 : ℝ) : ℂ)))‖ ≤ M := by
      refine (norm_tsum_le_tsum_norm hsumm_norm).trans ?_
      dsimp [M]
      rw [← tsum_mul_left]
      exact hsumm_norm.tsum_le_tsum hterm_le (hbase.mul_left (4 / δ))
    calc
      |ε| * ‖∑' ν : ℕ, if ν = ν₀ then (0 : ℂ) else _‖ ≤ |ε| * M :=
        mul_le_mul_of_nonneg_left hbound_sum (abs_nonneg ε)
      _ ≤ |ε| * (M + 1) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg ε)
      _ < (η / (M + 1)) * (M + 1) := mul_lt_mul_of_pos_right hε_eta (by linarith)
      _ = η := div_mul_cancel₀ η (by linarith)
  have hmain_lim : Tendsto (fun ε : ℝ => (ε : ℂ) *
      (((commonKernel n s ((ν₀ : ℝ) + (θ : ℝ)) *
        ((P.map (algebraMap ℚ ℝ)).eval ((ν₀ : ℝ) + (θ : ℝ) + (n : ℝ) / 2)) : ℝ) : ℂ) *
        (1 / (((x₀ : ℂ) + (ε : ℂ)) - (((ν₀ : ℝ) + (θ : ℝ) + (n : ℝ) / 2 : ℝ) : ℂ)) +
         1 / (((x₀ : ℂ) + (ε : ℂ)) + (((ν₀ : ℝ) + (θ : ℝ) + (n : ℝ) / 2 : ℝ) : ℂ)))))
      (nhdsWithin 0 {(0 : ℝ)}ᶜ)
      (nhds (if θ = θ₀ then
        ((commonKernel n s ((ν₀ : ℝ) + (θ₀ : ℝ)) *
          ((P.map (algebraMap ℚ ℝ)).eval ((ν₀ : ℝ) + (θ₀ : ℝ) + (n : ℝ) / 2)) : ℝ) : ℂ) else 0)) := by
    by_cases hθeq : θ = θ₀
    · subst hθeq
      simp only [↓reduceIte]
      set c := ((commonKernel n s ((ν₀ : ℝ) + (θ : ℝ)) *
        ((P.map (algebraMap ℚ ℝ)).eval ((ν₀ : ℝ) + (θ : ℝ) + (n : ℝ) / 2)) : ℝ) : ℂ)
      set a := ((ν₀ : ℝ) + (θ : ℝ) + (n : ℝ) / 2 : ℝ)
      have ha_pos : 0 < a := by positivity
      have hcont_other : Tendsto (fun ε : ℝ => c * ((ε : ℂ) / (if sgn then ((2 * a : ℝ) : ℂ) + (ε : ℂ) else -((2 * a : ℝ) : ℂ) + (ε : ℂ))))
          (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 0) := by
        have hden_ne : (if sgn then ((2 * a : ℝ) : ℂ) + (0 : ℂ) else -((2 * a : ℝ) : ℂ) + (0 : ℂ)) ≠ 0 := by
          cases sgn <;> simp [ha_pos.ne']
        have hc : ContinuousAt (fun ε : ℝ => c * ((ε : ℂ) / (if sgn then ((2 * a : ℝ) : ℂ) + (ε : ℂ) else -((2 * a : ℝ) : ℂ) + (ε : ℂ)))) 0 := by
          refine continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.div ?_ hden_ne)
          cases sgn <;> exact continuousAt_const.add Complex.continuous_ofReal.continuousAt
        simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
      have htot := (tendsto_const_nhds (x := c)).add hcont_other
      rw [add_zero] at htot
      refine htot.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have hεC : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε
      dsimp only [x₀]; cases sgn
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hx1 : ((-(((ν₀ : ℝ) + (θ : ℝ) + (n : ℝ) / 2 : ℝ) : ℂ)) + (ε : ℂ)) +
            (((ν₀ : ℝ) + (θ : ℝ) + (n : ℝ) / 2 : ℝ) : ℂ) = (ε : ℂ) := by ring
        have hx2 : ((-(((ν₀ : ℝ) + (θ : ℝ) + (n : ℝ) / 2 : ℝ) : ℂ)) + (ε : ℂ)) -
            (((ν₀ : ℝ) + (θ : ℝ) + (n : ℝ) / 2 : ℝ) : ℂ) = -((2 * a : ℝ) : ℂ) + (ε : ℂ) := by
          dsimp [a]; push_cast; ring
        have hcast_neg : ((-(ν₀ + θ + (n : ℝ) / 2) : ℝ) : ℂ) = -(((ν₀ : ℝ) + (θ : ℝ) + (n : ℝ) / 2 : ℝ) : ℂ) := by
          push_cast; ring
        rw [hcast_neg, hx1, hx2]
        have hrew : ∀ (u v w : ℂ), v ≠ 0 → u + u * (v / w) = v * (u * (1 / w + 1 / v)) := fun u v w hv => by
          rw [mul_add, mul_add, mul_one_div, mul_one_div, mul_comm v (u / v), div_mul_cancel₀ u hv]
          ring
        exact hrew _ _ _ hεC
      · simp only [↓reduceIte]
        have hx1 : ((((ν₀ : ℝ) + (θ : ℝ) + (n : ℝ) / 2 : ℝ) : ℂ) + (ε : ℂ)) -
            (((ν₀ : ℝ) + (θ : ℝ) + (n : ℝ) / 2 : ℝ) : ℂ) = (ε : ℂ) := by ring
        have hx2 : ((((ν₀ : ℝ) + (θ : ℝ) + (n : ℝ) / 2 : ℝ) : ℂ) + (ε : ℂ)) +
            (((ν₀ : ℝ) + (θ : ℝ) + (n : ℝ) / 2 : ℝ) : ℂ) = ((2 * a : ℝ) : ℂ) + (ε : ℂ) := by
          dsimp [a]; push_cast; ring
        rw [hx1, hx2]
        have hrew : ∀ (u v w : ℂ), v ≠ 0 → u + u * (v / w) = v * (u * (1 / v + 1 / w)) := fun u v w hv => by
          rw [mul_add, mul_add, mul_one_div, mul_one_div, mul_comm v (u / v), div_mul_cancel₀ u hv]
          ring
        exact hrew _ _ _ hεC
    · simp only [hθeq, ↓reduceIte]
      have hne1 : (x₀ : ℂ) - (((ν₀ : ℝ) + (θ : ℝ) + (n : ℝ) / 2 : ℝ) : ℂ) ≠ 0 := by
        have h1 : δ ≤ |x₀ - ((ν₀ : ℝ) + (θ : ℝ) + (n : ℝ) / 2)| := by
          dsimp [x₀]; cases sgn
          · simp only [Bool.false_eq_true, ↓reduceIte]
            have hneg : -((ν₀ : ℝ) + (θ₀ : ℝ) + (n : ℝ) / 2) - ((ν₀ : ℝ) + (θ : ℝ) + (n : ℝ) / 2) =
                -(((ν₀ : ℝ) + (θ₀ : ℝ) + (n : ℝ) / 2) + ((ν₀ : ℝ) + (θ : ℝ) + (n : ℝ) / 2)) := by ring
            rw [hneg, abs_neg, abs_of_pos (by positivity)]; exact hgap_opp ν₀ ν₀ n
          · simp only [↓reduceIte]
            have hsub : ((ν₀ : ℝ) + (θ₀ : ℝ) + (n : ℝ) / 2) - ((ν₀ : ℝ) + (θ : ℝ) + (n : ℝ) / 2) =
                ((ν₀ : ℝ) + (θ₀ : ℝ)) - ((ν₀ : ℝ) + (θ : ℝ)) := by ring
            rw [hsub]; exact hgap_same ν₀ ν₀ (Or.inr hθeq)
        have hneR : x₀ - ((ν₀ : ℝ) + (θ : ℝ) + (n : ℝ) / 2) ≠ 0 := by
          intro h0; rw [h0, abs_zero] at h1; linarith
        exact_mod_cast hneR
      have hne2 : (x₀ : ℂ) + (((ν₀ : ℝ) + (θ : ℝ) + (n : ℝ) / 2 : ℝ) : ℂ) ≠ 0 := by
        have h2 : δ ≤ |x₀ + ((ν₀ : ℝ) + (θ : ℝ) + (n : ℝ) / 2)| := by
          dsimp [x₀]; cases sgn
          · simp only [Bool.false_eq_true, ↓reduceIte]
            have hsub : -((ν₀ : ℝ) + (θ₀ : ℝ) + (n : ℝ) / 2) + ((ν₀ : ℝ) + (θ : ℝ) + (n : ℝ) / 2) =
                -(((ν₀ : ℝ) + (θ₀ : ℝ)) - ((ν₀ : ℝ) + (θ : ℝ))) := by ring
            rw [hsub, abs_neg]; exact hgap_same ν₀ ν₀ (Or.inr hθeq)
          · simp only [↓reduceIte, abs_of_pos (by positivity : 0 < ((ν₀ : ℝ) + (θ₀ : ℝ) + (n : ℝ) / 2) +
                ((ν₀ : ℝ) + (θ : ℝ) + (n : ℝ) / 2))]
            exact hgap_opp ν₀ ν₀ n
        have hneR : x₀ + ((ν₀ : ℝ) + (θ : ℝ) + (n : ℝ) / 2) ≠ 0 := by
          intro h0; rw [h0, abs_zero] at h2; linarith
        exact_mod_cast hneR
      have hc : ContinuousAt (fun ε : ℝ => (ε : ℂ) *
          (((commonKernel n s ((ν₀ : ℝ) + (θ : ℝ)) *
            ((P.map (algebraMap ℚ ℝ)).eval ((ν₀ : ℝ) + (θ : ℝ) + (n : ℝ) / 2)) : ℝ) : ℂ) *
            (1 / (((x₀ : ℂ) + (ε : ℂ)) - (((ν₀ : ℝ) + (θ : ℝ) + (n : ℝ) / 2 : ℝ) : ℂ)) +
             1 / (((x₀ : ℂ) + (ε : ℂ)) + (((ν₀ : ℝ) + (θ : ℝ) + (n : ℝ) / 2 : ℝ) : ℂ))))) 0 := by
        refine Complex.continuous_ofReal.continuousAt.mul (continuousAt_const.mul ?_)
        refine ContinuousAt.add ?_ ?_
        · exact continuousAt_const.div ((continuousAt_const.add Complex.continuous_ofReal.continuousAt).sub continuousAt_const)
            (by simpa using hne1)
        · exact continuousAt_const.div ((continuousAt_const.add Complex.continuous_ofReal.continuousAt).add continuousAt_const)
            (by simpa using hne2)
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hcomb := hmain_lim.add hrest_lim
  rw [add_zero] at hcomb
  refine hcomb.congr' (Filter.Eventually.of_forall (fun ε => ?_))
  have hsplit := (summable_cauchy_term hP hdeg hθR ((x₀ : ℂ) + (ε : ℂ))).tsum_eq_add_tsum_ite ν₀
  rw [← mul_add, ← hsplit]

/-- Exact residue limits of `cauchyF` at `±(ν₀ + θ₀ + n/2)`. -/
lemma tendsto_residue_cauchyF {n s D : ℕ} (Bset : Finset ℕ) (Θ : ℕ → Finset ℚ) (P : ℕ → ℚ[X])
    (hΘ_rg : ∀ b ∈ Bset, ∀ θ ∈ Θ b, (0 : ℚ) < θ ∧ θ ≤ 1)
    (hPdeg : ∀ b ∈ Bset, (P b).natDegree ≤ D)
    (hdeg : D + 2 ≤ (n + 1) * s)
    {θ₀ : ℚ} (hθ₀ : θ₀ ∈ Bset.biUnion Θ) (ν₀ : ℕ) :
    Tendsto (fun ε : ℝ => (ε : ℂ) * cauchyF n s Bset Θ P
        ((((ν₀ : ℝ) + (θ₀ : ℝ) + (n : ℝ) / 2 : ℝ) : ℂ) + (ε : ℂ)))
      (nhdsWithin 0 {(0 : ℝ)}ᶜ)
      (nhds ((commonKernel n s ((ν₀ : ℝ) + (θ₀ : ℝ)) *
        ((aggregatePoly Bset Θ P θ₀).map (algebraMap ℚ ℝ)).eval ((ν₀ : ℝ) + (θ₀ : ℝ) + (n : ℝ) / 2) : ℝ) : ℂ)) ∧
    Tendsto (fun ε : ℝ => (ε : ℂ) * cauchyF n s Bset Θ P
        ((-(((ν₀ : ℝ) + (θ₀ : ℝ) + (n : ℝ) / 2 : ℝ) : ℂ)) + (ε : ℂ)))
      (nhdsWithin 0 {(0 : ℝ)}ᶜ)
      (nhds ((commonKernel n s ((ν₀ : ℝ) + (θ₀ : ℝ)) *
        ((aggregatePoly Bset Θ P θ₀).map (algebraMap ℚ ℝ)).eval ((ν₀ : ℝ) + (θ₀ : ℝ) + (n : ℝ) / 2) : ℝ) : ℂ)) := by
  rcases Finset.mem_biUnion.mp hθ₀ with ⟨b₀, hb₀, hθ₀b₀⟩
  have hθ₀_rg := hΘ_rg b₀ hb₀ θ₀ hθ₀b₀
  have hboth : ∀ (sgn : Bool),
      Tendsto (fun ε : ℝ => (ε : ℂ) * cauchyF n s Bset Θ P
          (((if sgn then ((ν₀ : ℝ) + (θ₀ : ℝ) + (n : ℝ) / 2) else -((ν₀ : ℝ) + (θ₀ : ℝ) + (n : ℝ) / 2) : ℝ) : ℂ) + (ε : ℂ)))
        (nhdsWithin 0 {(0 : ℝ)}ᶜ)
        (nhds ((commonKernel n s ((ν₀ : ℝ) + (θ₀ : ℝ)) *
          ((aggregatePoly Bset Θ P θ₀).map (algebraMap ℚ ℝ)).eval ((ν₀ : ℝ) + (θ₀ : ℝ) + (n : ℝ) / 2) : ℝ) : ℂ)) := by
    intro sgn
    have hsum := tendsto_finsetSum Bset (fun b hb =>
      tendsto_finsetSum (Θ b) (fun θ hθ =>
        tendsto_residue_single_orbit (hPdeg b hb) hdeg (hΘ_rg b hb θ hθ).1 (hΘ_rg b hb θ hθ).2
          hθ₀_rg.1 hθ₀_rg.2 ν₀ sgn))
    have hval : ∑ b ∈ Bset, ∑ θ ∈ Θ b, (if θ = θ₀ then
        ((commonKernel n s ((ν₀ : ℝ) + (θ₀ : ℝ)) *
          ((P b).map (algebraMap ℚ ℝ)).eval ((ν₀ : ℝ) + (θ₀ : ℝ) + (n : ℝ) / 2) : ℝ) : ℂ) else 0) =
        ((commonKernel n s ((ν₀ : ℝ) + (θ₀ : ℝ)) *
          ((aggregatePoly Bset Θ P θ₀).map (algebraMap ℚ ℝ)).eval ((ν₀ : ℝ) + (θ₀ : ℝ) + (n : ℝ) / 2) : ℝ) : ℂ) := by
      unfold aggregatePoly
      rw [Polynomial.map_sum, Polynomial.eval_finsetSum, Finset.mul_sum, Complex.ofReal_sum, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro b _
      by_cases hmem : θ₀ ∈ Θ b
      · rw [Finset.sum_eq_single θ₀]
        · simp [hmem]
        · intro θ _ hne; simp [hne]
        · intro hnot; exact (hnot hmem).elim
      · rw [Finset.sum_eq_zero]
        · simp [hmem]
        · intro θ hθ; simp [show θ ≠ θ₀ from fun h => hmem (h ▸ hθ)]
    rw [hval] at hsum
    refine hsum.congr' (Filter.Eventually.of_forall (fun ε => ?_))
    unfold cauchyF
    simp only [Finset.mul_sum]
  exact ⟨by simpa using hboth true, by simpa [Complex.ofReal_neg] using hboth false⟩

/-! ## Part 2: Nonvanishing of `C(z)` via periodic residue contradiction -/

/-- Nonvanishing of the shift polynomial `C` (`paper.tex` Lemma 2). -/
theorem shift_poly_C_ne_zero {n s D k : ℕ} (hn : Even n) (hs : Odd s)
    (Bset : Finset ℕ) (Θ : ℕ → Finset ℚ) (P : ℕ → ℚ[X])
    (hΘ_rg : ∀ b ∈ Bset, ∀ θ ∈ Θ b, (0 : ℚ) < θ ∧ θ ≤ 1)
    (hΘ_sym : ∀ b ∈ Bset, ∀ θ ∈ Θ b, θ < 1 → 1 - θ ∈ Θ b)
    (hPdeg : ∀ b ∈ Bset, (P b).natDegree ≤ D)
    (hPeven : ∀ b ∈ Bset, (P b).comp (-Polynomial.X) = P b)
    (hdeg : D + 2 ≤ (n + 1) * s)
    (S : Fin k → ℚ[X]) (hSli : LinearIndependent ℚ S)
    (hPspan : ∀ b ∈ Bset, ∃ c : Fin k → ℚ, P b = ∑ i : Fin k, Polynomial.C (c i) * S i)
    (qTilde : Fin (k + 1) → ℚ[X])
    (hq_last : qTilde (Fin.last k) ≠ 0)
    (hq_annih : ∀ i : Fin k, ∑ j : Fin (k + 1), qTilde j * (S i).comp (Polynomial.X + Polynomial.C (j.1 : ℚ)) = 0)
    {θ₀ : ℚ} (hθ₀ : θ₀ ∈ Bset.biUnion Θ) (hPsharp_ne : aggregatePoly Bset Θ P θ₀ ≠ 0)
    {C : ℂ[X]}
    (hC : ∀ z : ℂ,
      (∀ b ∈ Bset, ∀ θ ∈ Θ b, ∀ l ≤ k, ∀ ν : ℕ,
        z + (l : ℂ) ≠ (((ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2 : ℝ) : ℂ) ∧
        z + (l : ℂ) ≠ -(((ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2 : ℝ) : ℂ)) →
      ∑ j : Fin (k + 1),
        ((qTilde j).map (algebraMap ℚ ℂ)).eval z *
          ((shiftMultiplier n s k (Bset.biUnion Θ) j.1).map (algebraMap ℚ ℂ)).eval z *
          cauchyF n s Bset Θ P (z + (j.1 : ℂ)) = C.eval z) :
    C ≠ 0 := by
  intro hC0
  set U := Bset.biUnion Θ
  let Y : ℂ → ℂ := fun z => cauchyF n s Bset Θ P z / centeredKernelC n s z
  let Mc : ℂ → Matrix (Fin k) (Fin k) ℂ := fun z =>
    Matrix.of fun j i => ((S i).map (algebraMap ℚ ℂ)).eval (z + (j.1 : ℂ))
  let hvec : ℂ → Fin k → ℂ := fun z => (Mc z)⁻¹.mulVec (fun j => Y (z + (j.1 : ℂ)))
  have hdet_eq : ∀ z : ℂ, (Mc z).det = ((casoratianMat S).det.map (algebraMap ℚ ℂ)).eval z := by
    intro z
    let φ : ℚ[X] →+* ℂ := (Polynomial.evalRingHom z).comp (Polynomial.mapRingHom (algebraMap ℚ ℂ))
    have h1 : Mc z = (casoratianMat S).map φ := by
      ext j i
      simp [Mc, casoratianMat, φ, Polynomial.eval_comp, Polynomial.map_comp]
    rw [h1]
    exact (RingHom.map_det φ (casoratianMat S)).symm
  let Bbad : ℚ[X] := (casoratianMat S).det * qTilde (Fin.last k) * shiftMultiplier n s k U 0
  have hBbad_ne : Bbad ≠ 0 :=
    mul_ne_zero (mul_ne_zero (casoratian_det_ne_zero S hSli) hq_last) (shiftMultiplier_ne_zero n s k 0 U)
  have hper : ∀ z : ℂ,
      (∀ b ∈ Bset, ∀ θ ∈ Θ b, ∀ l ≤ k, ∀ ν : ℕ,
        z + (l : ℂ) ≠ (((ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2 : ℝ) : ℂ) ∧
        z + (l : ℂ) ≠ -(((ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2 : ℝ) : ℂ)) →
      (∀ l ≤ k, risingFacC (z + (l : ℂ) - (n : ℂ) / 2) (n + 1) ≠ 0) →
      (Bbad.map (algebraMap ℚ ℂ)).eval z ≠ 0 →
      ((casoratianMat S).det.map (algebraMap ℚ ℂ)).eval (z + 1) ≠ 0 →
      hvec (z + 1) = hvec z := by
    intro z hzgrid hzpoles hBne hdet1
    have hfac_ne : ((Nat.factorial n : ℂ) ^ s) ≠ 0 :=
      pow_ne_zero s (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
    have hRne : ∀ l ≤ k, centeredKernelC n s (z + (l : ℂ)) ≠ 0 := fun l hl =>
      div_ne_zero hfac_ne (pow_ne_zero s (hzpoles l hl))
    have hdet0 : (Mc z).det ≠ 0 := by
      rw [hdet_eq]; intro h0; apply hBne; dsimp [Bbad]; simp [h0]
    have hqlast0 : ((qTilde (Fin.last k)).map (algebraMap ℚ ℂ)).eval z ≠ 0 := by
      intro h0; apply hBne; dsimp [Bbad]; simp [h0]
    have hM0ne : ((shiftMultiplier n s k U 0).map (algebraMap ℚ ℂ)).eval z ≠ 0 := by
      intro h0; apply hBne; dsimp [Bbad]; simp [h0]
    have hYrec : ∑ j : Fin (k + 1), ((qTilde j).map (algebraMap ℚ ℂ)).eval z * Y (z + (j.1 : ℂ)) = 0 := by
      have hCz := hC z hzgrid
      rw [hC0, Polynomial.eval_zero] at hCz
      have hmul : ((shiftMultiplier n s k U 0).map (algebraMap ℚ ℂ)).eval z * centeredKernelC n s z *
          ∑ j : Fin (k + 1), ((qTilde j).map (algebraMap ℚ ℂ)).eval z * Y (z + (j.1 : ℂ)) = 0 := by
        rw [Finset.mul_sum]
        convert hCz using 2 with j
        have hMj := shiftMultiplier_mul_centeredKernelC (s := s) (k := k) U (Nat.lt_succ_iff.mp j.2) z
          (fun l hl => hzpoles l (hl.trans (Nat.lt_succ_iff.mp j.2)))
        have hRj := hRne j.1 (Nat.lt_succ_iff.mp j.2)
        dsimp [Y]
        calc
          ((shiftMultiplier n s k U 0).map (algebraMap ℚ ℂ)).eval z * centeredKernelC n s z *
              (((qTilde j).map (algebraMap ℚ ℂ)).eval z *
                (cauchyF n s Bset Θ P (z + (j.1 : ℂ)) / centeredKernelC n s (z + (j.1 : ℂ))))
            = ((qTilde j).map (algebraMap ℚ ℂ)).eval z *
                ((((shiftMultiplier n s k U 0).map (algebraMap ℚ ℂ)).eval z * centeredKernelC n s z) *
                  (cauchyF n s Bset Θ P (z + (j.1 : ℂ)) / centeredKernelC n s (z + (j.1 : ℂ)))) := by ring
          _ = ((qTilde j).map (algebraMap ℚ ℂ)).eval z *
                ((((shiftMultiplier n s k U j.1).map (algebraMap ℚ ℂ)).eval z * centeredKernelC n s (z + (j.1 : ℂ))) *
                  (cauchyF n s Bset Θ P (z + (j.1 : ℂ)) / centeredKernelC n s (z + (j.1 : ℂ)))) := by rw [← hMj]
          _ = ((qTilde j).map (algebraMap ℚ ℂ)).eval z *
                ((shiftMultiplier n s k U j.1).map (algebraMap ℚ ℂ)).eval z *
                cauchyF n s Bset Θ P (z + (j.1 : ℂ)) := by field_simp
      exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero hM0ne (by simpa using hRne 0 (Nat.zero_le k)))
    have hsol : ∀ j : Fin k, ∑ i : Fin k, ((S i).map (algebraMap ℚ ℂ)).eval (z + (j.1 : ℂ)) * hvec z i =
        Y (z + (j.1 : ℂ)) := by
      intro j
      have hmv : (Mc z).mulVec (hvec z) = fun r : Fin k => Y (z + (r.1 : ℂ)) := by
        dsimp [hvec]
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet0), Matrix.one_mulVec]
      exact congr_fun hmv j
    have hsol_k : ∑ i : Fin k, ((S i).map (algebraMap ℚ ℂ)).eval (z + (k : ℂ)) * hvec z i = Y (z + (k : ℂ)) := by
      have hSrec : ∑ j : Fin (k + 1), ((qTilde j).map (algebraMap ℚ ℂ)).eval z *
          (∑ i : Fin k, ((S i).map (algebraMap ℚ ℂ)).eval (z + (j.1 : ℂ)) * hvec z i) = 0 := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_eq_zero
        intro i _
        have hi := congr_arg (fun p : ℚ[X] => (p.map (algebraMap ℚ ℂ)).eval z) (hq_annih i)
        simp only [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_comp, Polynomial.map_add,
          Polynomial.map_X, Polynomial.map_C, Polynomial.map_zero, Polynomial.eval_finsetSum,
          Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X,
          Polynomial.eval_C, Polynomial.eval_zero, eq_ratCast, Rat.cast_natCast] at hi
        calc
          ∑ j : Fin (k + 1), ((qTilde j).map (algebraMap ℚ ℂ)).eval z *
              (((S i).map (algebraMap ℚ ℂ)).eval (z + (j.1 : ℂ)) * hvec z i)
            = (∑ j : Fin (k + 1), ((qTilde j).map (algebraMap ℚ ℂ)).eval z *
                ((S i).map (algebraMap ℚ ℂ)).eval (z + (j.1 : ℂ))) * hvec z i := by
                rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro j _; ring
          _ = 0 := by rw [hi, zero_mul]
      rw [Fin.sum_univ_castSucc] at hYrec hSrec
      have hcast_eq : ∑ j : Fin k, ((qTilde j.castSucc).map (algebraMap ℚ ℂ)).eval z *
          (∑ i : Fin k, ((S i).map (algebraMap ℚ ℂ)).eval (z + (j.1 : ℂ)) * hvec z i) =
          ∑ j : Fin k, ((qTilde j.castSucc).map (algebraMap ℚ ℂ)).eval z * Y (z + (j.1 : ℂ)) :=
        Finset.sum_congr rfl (fun j _ => by rw [hsol j])
      have hlast_mul : ((qTilde (Fin.last k)).map (algebraMap ℚ ℂ)).eval z *
          ((∑ i : Fin k, ((S i).map (algebraMap ℚ ℂ)).eval (z + (k : ℂ)) * hvec z i) - Y (z + (k : ℂ))) = 0 := by
        simp only [Fin.val_last, Fin.val_castSucc] at hYrec hSrec
        linear_combination hSrec - hYrec - hcast_eq
      exact sub_eq_zero.mp ((mul_eq_zero.mp hlast_mul).resolve_left hqlast0)
    have hmv1 : (Mc (z + 1)).mulVec (hvec z) = fun j : Fin k => Y ((z + 1) + (j.1 : ℂ)) := by
      ext j
      simp only [Mc, Matrix.mulVec, dotProduct, Matrix.of_apply]
      have hadd : (z + 1) + (j.1 : ℂ) = z + ((j.1 + 1 : ℕ) : ℂ) := by push_cast; ring
      rw [hadd]
      by_cases hj : j.1 + 1 < k
      · exact hsol ⟨j.1 + 1, hj⟩
      · have hjk : j.1 + 1 = k := by omega
        rw [hjk]; exact hsol_k
    have hdet1' : (Mc (z + 1)).det ≠ 0 := by rw [hdet_eq]; exact hdet1
    have hinv := congr_arg (Mc (z + 1))⁻¹.mulVec hmv1
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet1'), Matrix.one_mulVec] at hinv
    exact hinv.symm
  have hper_step : ∀ (x : ℝ) (M : ℕ),
      ∀ᶠ ε : ℝ in nhdsWithin 0 {(0 : ℝ)}ᶜ,
        hvec ((x : ℂ) + (M : ℂ) + (ε : ℂ)) = hvec ((x : ℂ) + (ε : ℂ)) := by
    intro x M
    have havoid_pt : ∀ (y : ℝ),
        ∀ᶠ ε : ℝ in nhdsWithin 0 {(0 : ℝ)}ᶜ,
          (∀ b ∈ Bset, ∀ θ ∈ Θ b, ∀ l ≤ k, ∀ ν : ℕ,
            ((y : ℂ) + (ε : ℂ)) + (l : ℂ) ≠ (((ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2 : ℝ) : ℂ) ∧
            ((y : ℂ) + (ε : ℂ)) + (l : ℂ) ≠ -(((ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2 : ℝ) : ℂ)) ∧
          (∀ l ≤ k, risingFacC (((y : ℂ) + (ε : ℂ)) + (l : ℂ) - (n : ℂ) / 2) (n + 1) ≠ 0) ∧
          (Bbad.map (algebraMap ℚ ℂ)).eval ((y : ℂ) + (ε : ℂ)) ≠ 0 ∧
          ((casoratianMat S).det.map (algebraMap ℚ ℂ)).eval (((y : ℂ) + (ε : ℂ)) + 1) ≠ 0 := by
      intro y
      have hpoly_ev : ∀ (Q : ℚ[X]), Q ≠ 0 → ∀ (c : ℝ),
          ∀ᶠ ε : ℝ in nhdsWithin 0 {(0 : ℝ)}ᶜ,
            (Q.map (algebraMap ℚ ℂ)).eval ((c : ℂ) + (ε : ℂ)) ≠ 0 := by
        intro Q hQ c
        have hQR : Q.map (algebraMap ℚ ℝ) ≠ 0 := Polynomial.map_ne_zero hQ
        let R_roots : Finset ℝ := (Q.map (algebraMap ℚ ℝ)).roots.toFinset.image (fun r => r - c)
        have hmem : ((R_roots \ {0} : Finset ℝ) : Set ℝ)ᶜ ∈ nhds (0 : ℝ) :=
          (Finset.finite_toSet _).isClosed.isOpen_compl.mem_nhds (by simp)
        filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with ε hε hε0
        intro h0
        have h0R : (Q.map (algebraMap ℚ ℝ)).eval (c + ε) = 0 := by
          have h1 := eval_map_rat_complex Q (c + ε)
          push_cast at h1
          rw [h1] at h0
          exact_mod_cast h0
        have hmemR : ε ∈ R_roots := by
          dsimp [R_roots]
          rw [Finset.mem_image]
          exact ⟨c + ε, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hQR).mpr h0R), by ring⟩
        simp only [Set.mem_compl_iff, Finset.mem_coe, Finset.mem_sdiff, Finset.mem_singleton] at hε
        exact hε ⟨hmemR, hε0⟩
      let Nmax : ℕ := Nat.ceil (|y| + (k : ℝ) + (n : ℝ) + 4)
      let badGrid : Finset ℝ :=
        (Bset.biUnion (fun b => (Θ b).biUnion (fun θ =>
          (Finset.range (k + 1)).biUnion (fun l =>
            (Finset.range (Nmax + 1)).biUnion (fun ν =>
              {((ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2) - y - (l : ℝ),
               -((ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2) - y - (l : ℝ)}))))) ∪
        ((Finset.range (k + 1)).biUnion (fun l =>
          (Finset.range (n + 1)).image (fun r : ℕ => (n : ℝ) / 2 - (r : ℝ) - y - (l : ℝ))))
      have hbad_mem : ((badGrid \ {0} : Finset ℝ) : Set ℝ)ᶜ ∈ nhds (0 : ℝ) :=
        (Finset.finite_toSet _).isClosed.isOpen_compl.mem_nhds (by simp)
      have hball : Metric.ball (0 : ℝ) 1 ∈ nhds (0 : ℝ) := Metric.ball_mem_nhds 0 zero_lt_one
      have hp1 := hpoly_ev Bbad hBbad_ne y
      have hp2 := hpoly_ev (casoratianMat S).det (casoratian_det_ne_zero S hSli) (y + 1)
      filter_upwards [nhdsWithin_le_nhds hbad_mem, nhdsWithin_le_nhds hball, self_mem_nhdsWithin, hp1, hp2]
        with ε hεbad hεball hε0 hB1 hD1
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hεball
      simp only [Set.mem_compl_iff, Finset.mem_coe, Finset.mem_sdiff, Finset.mem_singleton] at hεbad
      refine ⟨?_, ?_, hB1, ?_⟩
      · intro b hb θ hθ l hl ν
        have hθpos : (0 : ℝ) < (θ : ℝ) := by exact_mod_cast (hΘ_rg b hb θ hθ).1
        have hν_check : ∀ (sgn : Bool),
            ((y : ℂ) + (ε : ℂ)) + (l : ℂ) ≠
              if sgn then (((ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2 : ℝ) : ℂ)
              else -(((ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2 : ℝ) : ℂ) := by
          intro sgn heq
          have heqR : y + ε + (l : ℝ) = if sgn then ((ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2)
              else -((ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2) := by
            cases sgn
            · simp only [Bool.false_eq_true, ↓reduceIte] at heq ⊢
              exact Complex.ofReal_inj.mp (by push_cast at heq ⊢; exact heq)
            · simp only [↓reduceIte] at heq ⊢
              exact Complex.ofReal_inj.mp (by push_cast at heq ⊢; exact heq)
          have hν_le : ν ≤ Nmax := by
            have h1 : (ν : ℝ) ≤ |y| + (k : ℝ) + (n : ℝ) + 4 := by
              have hlR : (l : ℝ) ≤ (k : ℝ) := by exact_mod_cast hl
              cases sgn
              · simp only [Bool.false_eq_true, ↓reduceIte] at heqR
                have := neg_abs_le y; have := neg_abs_le ε
                linarith [Nat.cast_nonneg (α := ℝ) n]
              · simp only [↓reduceIte] at heqR
                have := le_abs_self y; have := le_abs_self ε
                linarith [Nat.cast_nonneg (α := ℝ) n]
            exact_mod_cast h1.trans (Nat.le_ceil _)
          apply hεbad
          refine ⟨Finset.mem_union_left _ ?_, hε0⟩
          rw [Finset.mem_biUnion]; refine ⟨b, hb, ?_⟩
          rw [Finset.mem_biUnion]; refine ⟨θ, hθ, ?_⟩
          rw [Finset.mem_biUnion]; refine ⟨l, Finset.mem_range.mpr (by omega), ?_⟩
          rw [Finset.mem_biUnion]; refine ⟨ν, Finset.mem_range.mpr (by omega), ?_⟩
          cases sgn
          · simp only [Bool.false_eq_true, ↓reduceIte] at heqR
            simp only [Finset.mem_insert, Finset.mem_singleton]; right; linarith
          · simp only [↓reduceIte] at heqR
            simp only [Finset.mem_insert, Finset.mem_singleton]; left; linarith
        exact ⟨hν_check true, hν_check false⟩
      · intro l hl
        unfold risingFacC
        rw [Finset.prod_ne_zero_iff]
        intro r hr h0
        have h0R : y + ε + (l : ℝ) - (n : ℝ) / 2 + (r : ℝ) = 0 :=
          Complex.ofReal_inj.mp (by push_cast; exact h0)
        apply hεbad
        refine ⟨Finset.mem_union_right _ ?_, hε0⟩
        rw [Finset.mem_biUnion]; refine ⟨l, Finset.mem_range.mpr (by omega), ?_⟩
        rw [Finset.mem_image]; refine ⟨r, hr, by linarith⟩
      · have hre : (((y : ℂ) + (ε : ℂ)) + 1) = ((y + 1 : ℝ) : ℂ) + (ε : ℂ) := by push_cast; ring
        rwa [hre]
    induction M with
    | zero => exact Filter.Eventually.of_forall (fun _ => by simp)
    | succ M ih =>
      filter_upwards [ih, havoid_pt (x + (M : ℝ))] with ε hih hav
      have h1 := hper ((x : ℂ) + (M : ℂ) + (ε : ℂ))
        (by simpa [add_assoc, add_comm, add_left_comm] using hav.1)
        (by simpa [add_assoc, add_comm, add_left_comm] using hav.2.1)
        (by simpa [add_assoc, add_comm, add_left_comm] using hav.2.2.1)
        (by simpa [add_assoc, add_comm, add_left_comm] using hav.2.2.2)
      have hre : (x : ℂ) + ((M + 1 : ℕ) : ℂ) + (ε : ℂ) = ((x : ℂ) + (M : ℂ) + (ε : ℂ)) + 1 := by
        push_cast; ring
      rw [hre, h1, hih]
  let θ₁ : ℚ := if θ₀ < 1 then 1 - θ₀ else 1
  have hθ₁_mem : θ₁ ∈ U := by
    rcases Finset.mem_biUnion.mp hθ₀ with ⟨b₀, hb₀, hθ₀b₀⟩
    dsimp [θ₁]
    split_ifs with hlt
    · exact Finset.mem_biUnion.mpr ⟨b₀, hb₀, hΘ_sym b₀ hb₀ θ₀ hθ₀b₀ hlt⟩
    · have heq1 : θ₀ = 1 := le_antisymm (hΘ_rg b₀ hb₀ θ₀ hθ₀b₀).2 (not_lt.mp hlt)
      rwa [← heq1]
  have hPsharp_sym : aggregatePoly Bset Θ P θ₁ = aggregatePoly Bset Θ P θ₀ := by
    unfold aggregatePoly
    congr 1; ext b; simp only [Finset.mem_filter]
    refine and_congr_right (fun hb => ?_)
    dsimp [θ₁]
    split_ifs with hlt
    · constructor
      · intro h1
        have hlt1 : 1 - θ₀ < 1 := by
          rcases Finset.mem_biUnion.mp hθ₀ with ⟨b₀, hb₀, hθ₀b₀⟩
          linarith [(hΘ_rg b₀ hb₀ θ₀ hθ₀b₀).1]
        have h2 := hΘ_sym b hb (1 - θ₀) h1 hlt1
        rwa [sub_sub_cancel] at h2
      · intro h0; exact hΘ_sym b hb θ₀ h0 hlt
    · rcases Finset.mem_biUnion.mp hθ₀ with ⟨b₀, hb₀, hθ₀b₀⟩
      have heq1 : θ₀ = 1 := le_antisymm (hΘ_rg b₀ hb₀ θ₀ hθ₀b₀).2 (not_lt.mp hlt)
      rw [heq1]
  have hPsharp_even : (aggregatePoly Bset Θ P θ₀).comp (-Polynomial.X) = aggregatePoly Bset Θ P θ₀ := by
    unfold aggregatePoly
    rw [Polynomial.sum_comp]
    apply Finset.sum_congr rfl
    intro b hb
    exact hPeven b (Finset.mem_filter.mp hb).1
  have hN₀ : ∃ N₀ : ℕ, ∀ x : ℝ, (N₀ : ℝ) ≤ |x| →
      ((casoratianMat S).det.map (algebraMap ℚ ℂ)).eval (x : ℂ) ≠ 0 := by
    have hneR : (casoratianMat S).det.map (algebraMap ℚ ℝ) ≠ 0 :=
      Polynomial.map_ne_zero (casoratian_det_ne_zero S hSli)
    let Rfin : Finset ℝ := ((casoratianMat S).det.map (algebraMap ℚ ℝ)).roots.toFinset
    let Mmax : ℝ := ∑ r ∈ Rfin, |r|
    refine ⟨Nat.ceil Mmax + 1, fun x hx h0 => ?_⟩
    have h0R : ((casoratianMat S).det.map (algebraMap ℚ ℝ)).eval x = 0 := by
      rw [eval_map_rat_complex] at h0; exact_mod_cast h0
    have hmem : x ∈ Rfin := Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hneR).mpr h0R)
    have hle : |x| ≤ Mmax := Finset.single_le_sum (fun _ _ => abs_nonneg _) hmem
    have h1 : Mmax < (Nat.ceil Mmax + 1 : ℕ) := by push_cast; linarith [Nat.le_ceil Mmax]
    linarith
  rcases hN₀ with ⟨N₀, hN₀⟩
  have hY_pos_lim : ∀ ν : ℕ,
      Tendsto (fun ε : ℝ => (ε : ℂ) * Y ((((ν : ℝ) + (θ₀ : ℝ) + (n : ℝ) / 2 : ℝ) : ℂ) + (ε : ℂ)))
        (nhdsWithin 0 {(0 : ℝ)}ᶜ)
        (nhds (((aggregatePoly Bset Θ P θ₀).map (algebraMap ℚ ℂ)).eval
          (((ν : ℝ) + (θ₀ : ℝ) + (n : ℝ) / 2 : ℝ) : ℂ))) := by
    intro ν
    have hF := (tendsto_residue_cauchyF Bset Θ P hΘ_rg hPdeg hdeg hθ₀ ν).1
    rcases Finset.mem_biUnion.mp hθ₀ with ⟨b₀, hb₀, hθ₀b₀⟩
    have hθ₀_pos : (0 : ℝ) < (θ₀ : ℝ) := by exact_mod_cast (hΘ_rg b₀ hb₀ θ₀ hθ₀b₀).1
    have hRpos : 0 < commonKernel n s ((ν : ℝ) + (θ₀ : ℝ)) :=
      (commonKernel_le_pow_inv n s (by positivity)).1
    have hRcont : ContinuousAt (fun ε : ℝ => centeredKernelC n s ((((ν : ℝ) + (θ₀ : ℝ) + (n : ℝ) / 2 : ℝ) : ℂ) + (ε : ℂ))) 0 := by
      unfold centeredKernelC commonKernelC risingFacC
      refine continuousAt_const.div (ContinuousAt.pow ?_ s) ?_
      · exact (continuous_finsetProd _ (fun r _ =>
          ((continuous_const.add Complex.continuous_ofReal).sub continuous_const).add continuous_const)).continuousAt
      · apply pow_ne_zero s
        rw [Finset.prod_ne_zero_iff]
        intro r _
        have hre : (((ν : ℝ) + (θ₀ : ℝ) + (n : ℝ) / 2 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) - (n : ℂ) / 2 + (r : ℂ) =
            (((ν : ℝ) + (θ₀ : ℝ) + (r : ℝ) : ℝ) : ℂ) := by push_cast; ring
        rw [hre, Complex.ofReal_ne_zero]
        positivity
    have hRval : centeredKernelC n s ((((ν : ℝ) + (θ₀ : ℝ) + (n : ℝ) / 2 : ℝ) : ℂ) + (0 : ℂ)) =
        (commonKernel n s ((ν : ℝ) + (θ₀ : ℝ)) : ℂ) := by
      rw [add_zero, centeredKernelC_ofReal]; unfold centeredKernel; congr 2; ring
    have hRlim : Tendsto (fun ε : ℝ => centeredKernelC n s ((((ν : ℝ) + (θ₀ : ℝ) + (n : ℝ) / 2 : ℝ) : ℂ) + (ε : ℂ)))
        (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (commonKernel n s ((ν : ℝ) + (θ₀ : ℝ)) : ℂ)) := by
      have ht := hRcont.tendsto.mono_left (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))
      rwa [show ((0 : ℝ) : ℂ) = 0 from rfl, hRval] at ht
    have hdiv := hF.div hRlim (Complex.ofReal_ne_zero.mpr hRpos.ne')
    have hval : ((commonKernel n s ((ν : ℝ) + (θ₀ : ℝ)) *
          ((aggregatePoly Bset Θ P θ₀).map (algebraMap ℚ ℝ)).eval ((ν : ℝ) + (θ₀ : ℝ) + (n : ℝ) / 2) : ℝ) : ℂ) /
          (commonKernel n s ((ν : ℝ) + (θ₀ : ℝ)) : ℂ) =
        ((aggregatePoly Bset Θ P θ₀).map (algebraMap ℚ ℂ)).eval (((ν : ℝ) + (θ₀ : ℝ) + (n : ℝ) / 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_mul, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hRpos.ne'), ← eval_map_rat_complex]
    rw [hval] at hdiv
    refine hdiv.congr' (Filter.Eventually.of_forall (fun ε => by dsimp [Y]; ring))
  have hY_neg_lim : ∀ ν : ℕ,
      Tendsto (fun ε : ℝ => (ε : ℂ) * Y ((-(((ν : ℝ) + (θ₁ : ℝ) + (n : ℝ) / 2 : ℝ) : ℂ)) + (ε : ℂ)))
        (nhdsWithin 0 {(0 : ℝ)}ᶜ)
        (nhds (-(((aggregatePoly Bset Θ P θ₀).map (algebraMap ℚ ℂ)).eval
          (-(((ν : ℝ) + (θ₁ : ℝ) + (n : ℝ) / 2 : ℝ) : ℂ))))) := by
    intro ν
    have hF := (tendsto_residue_cauchyF Bset Θ P hΘ_rg hPdeg hdeg hθ₁_mem ν).2
    rcases Finset.mem_biUnion.mp hθ₁_mem with ⟨b₁, hb₁, hθ₁b₁⟩
    have hθ₁_pos : (0 : ℝ) < (θ₁ : ℝ) := by exact_mod_cast (hΘ_rg b₁ hb₁ θ₁ hθ₁b₁).1
    have hRpos : 0 < commonKernel n s ((ν : ℝ) + (θ₁ : ℝ)) :=
      (commonKernel_le_pow_inv n s (by positivity)).1
    have hRval_real : centeredKernel n s (-((ν : ℝ) + (θ₁ : ℝ) + (n : ℝ) / 2)) =
        -commonKernel n s ((ν : ℝ) + (θ₁ : ℝ)) := by
      rw [centeredKernel_neg hn hs]; unfold centeredKernel; congr 2; ring
    have hRval : centeredKernelC n s ((-(((ν : ℝ) + (θ₁ : ℝ) + (n : ℝ) / 2 : ℝ) : ℂ)) + (0 : ℂ)) =
        -(commonKernel n s ((ν : ℝ) + (θ₁ : ℝ)) : ℂ) := by
      rw [add_zero, ← Complex.ofReal_neg, centeredKernelC_ofReal, hRval_real, Complex.ofReal_neg]
    have hRcont : ContinuousAt (fun ε : ℝ => centeredKernelC n s ((-(((ν : ℝ) + (θ₁ : ℝ) + (n : ℝ) / 2 : ℝ) : ℂ)) + (ε : ℂ))) 0 := by
      unfold centeredKernelC commonKernelC risingFacC
      refine continuousAt_const.div (ContinuousAt.pow ?_ s) ?_
      · exact (continuous_finsetProd _ (fun r _ =>
          ((continuous_const.add Complex.continuous_ofReal).sub continuous_const).add continuous_const)).continuousAt
      · apply pow_ne_zero s
        rw [Finset.prod_ne_zero_iff]
        intro r hr
        simp only [Finset.mem_range] at hr
        have hre : (-(((ν : ℝ) + (θ₁ : ℝ) + (n : ℝ) / 2 : ℝ) : ℂ)) + ((0 : ℝ) : ℂ) - (n : ℂ) / 2 + (r : ℂ) =
            -((((ν : ℝ) + (θ₁ : ℝ) + ((n - r : ℕ) : ℝ)) : ℝ) : ℂ) := by
          rw [Nat.cast_sub (by omega : r ≤ n)]; push_cast; ring
        rw [hre, neg_ne_zero, Complex.ofReal_ne_zero]
        have : 0 < (ν : ℝ) + (θ₁ : ℝ) + ((n - r : ℕ) : ℝ) := by positivity
        linarith
    have hRlim : Tendsto (fun ε : ℝ => centeredKernelC n s ((-(((ν : ℝ) + (θ₁ : ℝ) + (n : ℝ) / 2 : ℝ) : ℂ)) + (ε : ℂ)))
        (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (-(commonKernel n s ((ν : ℝ) + (θ₁ : ℝ)) : ℂ))) := by
      have ht := hRcont.tendsto.mono_left (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))
      rwa [show ((0 : ℝ) : ℂ) = 0 from rfl, hRval] at ht
    have hdiv := hF.div hRlim (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hRpos.ne'))
    have hval : ((commonKernel n s ((ν : ℝ) + (θ₁ : ℝ)) *
          ((aggregatePoly Bset Θ P θ₁).map (algebraMap ℚ ℝ)).eval ((ν : ℝ) + (θ₁ : ℝ) + (n : ℝ) / 2) : ℝ) : ℂ) /
          (-(commonKernel n s ((ν : ℝ) + (θ₁ : ℝ)) : ℂ)) =
        -(((aggregatePoly Bset Θ P θ₀).map (algebraMap ℚ ℂ)).eval (-(((ν : ℝ) + (θ₁ : ℝ) + (n : ℝ) / 2 : ℝ) : ℂ))) := by
      rw [hPsharp_sym]
      have hev := congr_arg (fun p : ℚ[X] => (p.map (algebraMap ℚ ℂ)).eval (((ν : ℝ) + (θ₁ : ℝ) + (n : ℝ) / 2 : ℝ) : ℂ))
        hPsharp_even
      simp only [Polynomial.map_comp, Polynomial.map_neg, Polynomial.map_X, Polynomial.eval_comp,
        Polynomial.eval_neg, Polynomial.eval_X] at hev
      rw [Complex.ofReal_mul, div_neg, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hRpos.ne'),
          ← eval_map_rat_complex, ← hev]
    rw [hval] at hdiv
    refine hdiv.congr' (Filter.Eventually.of_forall (fun ε => by dsimp [Y]; ring))
  set x_base : ℝ := (N₀ : ℝ) + (θ₀ : ℝ) + (n : ℝ) / 2
  have hMc_cont : ∀ (x : ℝ), Continuous (fun ε : ℝ => Mc ((x : ℂ) + (ε : ℂ))) := by
    intro x
    refine continuous_pi (fun j => continuous_pi (fun i => ?_))
    dsimp [Mc]
    exact ((S i).map (algebraMap ℚ ℂ)).continuous.comp
      ((continuous_const.add Complex.continuous_ofReal).add continuous_const)
  have hMc_inv_lim : ∀ (x : ℝ), (N₀ : ℝ) ≤ |x| →
      Tendsto (fun ε : ℝ => (Mc ((x : ℂ) + (ε : ℂ)))⁻¹) (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (Mc (x : ℂ))⁻¹) := by
    intro x hx
    have hdet : (Mc (x : ℂ)).det ≠ 0 := by rw [hdet_eq]; exact hN₀ x hx
    have hinv_eq : ∀ M : Matrix (Fin k) (Fin k) ℂ, M⁻¹ = (M.det)⁻¹ • M.adjugate := fun M => by
      rw [Matrix.inv_def, Ring.inverse_eq_inv']
    have hdet_cont : Continuous (fun M : Matrix (Fin k) (Fin k) ℂ => M.det) := by
      simp_rw [Matrix.det_apply]
      exact continuous_finsetSum _ (fun σ _ =>
        (continuous_finsetProd _ (fun i _ =>
          (continuous_apply i).comp (continuous_apply (σ i)))).const_smul _)
    have hadj_cont : Continuous (fun M : Matrix (Fin k) (Fin k) ℂ => M.adjugate) := by
      refine continuous_pi (fun i => continuous_pi (fun j => ?_))
      simp_rw [Matrix.adjugate_apply]
      refine hdet_cont.comp (continuous_pi (fun r => continuous_pi (fun c => ?_)))
      by_cases hr : r = j
      · subst hr; simp only [Matrix.updateRow_self]; exact continuous_const
      · simp only [Matrix.updateRow_ne hr]; exact (continuous_apply c).comp (continuous_apply r)
    have hcont : ContinuousAt (fun M : Matrix (Fin k) (Fin k) ℂ => M⁻¹) (Mc (x : ℂ)) := by
      simp_rw [hinv_eq]
      exact (hdet_cont.continuousAt.inv₀ hdet).smul hadj_cont.continuousAt
    have h0 : ContinuousAt (fun ε : ℝ => (Mc ((x : ℂ) + (ε : ℂ)))⁻¹) 0 := by
      have hcont' : ContinuousAt (fun M : Matrix (Fin k) (Fin k) ℂ => M⁻¹) (Mc ((x : ℂ) + ((0 : ℝ) : ℂ))) := by
        simpa using hcont
      exact ContinuousAt.comp (f := fun ε : ℝ => Mc ((x : ℂ) + (ε : ℂ)))
        (g := fun M : Matrix (Fin k) (Fin k) ℂ => M⁻¹) hcont' ((hMc_cont x).continuousAt (x := (0 : ℝ)))
    simpa using h0.tendsto.mono_left (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))
  have hvec_pos_lim : ∀ ν : ℕ, N₀ ≤ ν →
      Tendsto (fun ε : ℝ => (ε : ℂ) • hvec ((((ν : ℝ) + (θ₀ : ℝ) + (n : ℝ) / 2 : ℝ) : ℂ) + (ε : ℂ)))
        (nhdsWithin 0 {(0 : ℝ)}ᶜ)
        (nhds ((Mc (((ν : ℝ) + (θ₀ : ℝ) + (n : ℝ) / 2 : ℝ) : ℂ))⁻¹.mulVec
          (fun j : Fin k => ((aggregatePoly Bset Θ P θ₀).map (algebraMap ℚ ℂ)).eval
            ((((ν + j.1 : ℕ) : ℝ) + (θ₀ : ℝ) + (n : ℝ) / 2 : ℝ) : ℂ)))) := by
    intro ν hν
    rcases Finset.mem_biUnion.mp hθ₀ with ⟨b₀, hb₀, hθ₀b₀⟩
    have hθ₀_pos : (0 : ℝ) < (θ₀ : ℝ) := by exact_mod_cast (hΘ_rg b₀ hb₀ θ₀ hθ₀b₀).1
    have hx_ge : (N₀ : ℝ) ≤ |(ν : ℝ) + (θ₀ : ℝ) + (n : ℝ) / 2| := by
      rw [abs_of_pos (by positivity)]
      have : (N₀ : ℝ) ≤ (ν : ℝ) := by exact_mod_cast hν
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hinv := hMc_inv_lim ((ν : ℝ) + (θ₀ : ℝ) + (n : ℝ) / 2) hx_ge
    have hvec_y : Tendsto (fun ε : ℝ => fun j : Fin k =>
        (ε : ℂ) * Y ((((ν : ℝ) + (θ₀ : ℝ) + (n : ℝ) / 2 : ℝ) : ℂ) + (ε : ℂ) + (j.1 : ℂ)))
        (nhdsWithin 0 {(0 : ℝ)}ᶜ)
        (nhds (fun j : Fin k => ((aggregatePoly Bset Θ P θ₀).map (algebraMap ℚ ℂ)).eval
          ((((ν + j.1 : ℕ) : ℝ) + (θ₀ : ℝ) + (n : ℝ) / 2 : ℝ) : ℂ))) := by
      rw [tendsto_pi_nhds]
      intro j
      refine (hY_pos_lim (ν + j.1)).congr' (Filter.Eventually.of_forall (fun ε => ?_))
      congr 2; push_cast; ring
    have hmul_cont : Continuous (fun p : Matrix (Fin k) (Fin k) ℂ × (Fin k → ℂ) => p.1.mulVec p.2) := by
      refine continuous_pi (fun i => ?_)
      simp_rw [Matrix.mulVec, dotProduct]
      exact continuous_finsetSum _ (fun j _ =>
        ((continuous_apply j).comp ((continuous_apply i).comp continuous_fst)).mul
          ((continuous_apply j).comp continuous_snd))
    have hmul := (hmul_cont.tendsto _).comp (hinv.prodMk_nhds hvec_y)
    refine hmul.congr' (Filter.Eventually.of_forall (fun ε => ?_))
    ext i
    simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, hvec, Matrix.mulVec, dotProduct, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _; ring
  have hvec_neg_lim : ∀ ν : ℕ, N₀ + k ≤ ν →
      Tendsto (fun ε : ℝ => (ε : ℂ) • hvec ((-(((ν : ℝ) + (θ₁ : ℝ) + (n : ℝ) / 2 : ℝ) : ℂ)) + (ε : ℂ)))
        (nhdsWithin 0 {(0 : ℝ)}ᶜ)
        (nhds ((Mc (-(((ν : ℝ) + (θ₁ : ℝ) + (n : ℝ) / 2 : ℝ) : ℂ)))⁻¹.mulVec
          (fun j : Fin k => -(((aggregatePoly Bset Θ P θ₀).map (algebraMap ℚ ℂ)).eval
            (-((((ν - j.1 : ℕ) : ℝ) + (θ₁ : ℝ) + (n : ℝ) / 2 : ℝ) : ℂ)))))) := by
    intro ν hν
    rcases Finset.mem_biUnion.mp hθ₁_mem with ⟨b₁, hb₁, hθ₁b₁⟩
    have hθ₁_pos : (0 : ℝ) < (θ₁ : ℝ) := by exact_mod_cast (hΘ_rg b₁ hb₁ θ₁ hθ₁b₁).1
    have hx_ge : (N₀ : ℝ) ≤ |-((ν : ℝ) + (θ₁ : ℝ) + (n : ℝ) / 2)| := by
      rw [abs_neg, abs_of_pos (by positivity)]
      have : (N₀ : ℝ) ≤ (ν : ℝ) := by exact_mod_cast (show N₀ ≤ ν by omega)
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hinv := hMc_inv_lim (-((ν : ℝ) + (θ₁ : ℝ) + (n : ℝ) / 2)) hx_ge
    rw [Complex.ofReal_neg] at hinv
    have hvec_y : Tendsto (fun ε : ℝ => fun j : Fin k =>
        (ε : ℂ) * Y ((-(((ν : ℝ) + (θ₁ : ℝ) + (n : ℝ) / 2 : ℝ) : ℂ)) + (ε : ℂ) + (j.1 : ℂ)))
        (nhdsWithin 0 {(0 : ℝ)}ᶜ)
        (nhds (fun j : Fin k => -(((aggregatePoly Bset Θ P θ₀).map (algebraMap ℚ ℂ)).eval
          (-((((ν - j.1 : ℕ) : ℝ) + (θ₁ : ℝ) + (n : ℝ) / 2 : ℝ) : ℂ))))) := by
      rw [tendsto_pi_nhds]
      intro j
      refine (hY_neg_lim (ν - j.1)).congr' (Filter.Eventually.of_forall (fun ε => ?_))
      congr 2; rw [Nat.cast_sub (by omega : j.1 ≤ ν)]; push_cast; ring
    have hmul_cont : Continuous (fun p : Matrix (Fin k) (Fin k) ℂ × (Fin k → ℂ) => p.1.mulVec p.2) := by
      refine continuous_pi (fun i => ?_)
      simp_rw [Matrix.mulVec, dotProduct]
      exact continuous_finsetSum _ (fun j _ =>
        ((continuous_apply j).comp ((continuous_apply i).comp continuous_fst)).mul
          ((continuous_apply j).comp continuous_snd))
    have hmul := (hmul_cont.tendsto _).comp (hinv.prodMk_nhds hvec_y)
    refine hmul.congr' (Filter.Eventually.of_forall (fun ε => ?_))
    ext i
    simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, hvec, Matrix.mulVec, dotProduct, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _; ring
  let c : Fin k → ℂ := (Mc (x_base : ℂ))⁻¹.mulVec
    (fun j : Fin k => ((aggregatePoly Bset Θ P θ₀).map (algebraMap ℚ ℂ)).eval
      ((((N₀ + j.1 : ℕ) : ℝ) + (θ₀ : ℝ) + (n : ℝ) / 2 : ℝ) : ℂ))
  have hneBot : (nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, Metric.mem_closure_iff]
    intro r hr
    exact ⟨r / 2, by simp [hr.ne'], by rw [Real.dist_eq, zero_sub, abs_neg, abs_of_pos (by positivity)]; linarith⟩
  have hkpos : 0 < k := by
    by_contra hk0
    have hk0' : k = 0 := by omega
    subst hk0'
    apply hPsharp_ne
    unfold aggregatePoly
    apply Finset.sum_eq_zero
    intro b hb
    rcases hPspan b (Finset.mem_filter.mp hb).1 with ⟨cb, hPb⟩
    simpa using hPb
  have hpos_eq : ∀ ν : ℕ, N₀ ≤ ν →
      ((aggregatePoly Bset Θ P θ₀).map (algebraMap ℚ ℂ)).eval (((ν : ℝ) + (θ₀ : ℝ) + (n : ℝ) / 2 : ℝ) : ℂ) =
        (∑ i : Fin k, Polynomial.C (c i) * (S i).map (algebraMap ℚ ℂ)).eval
          (((ν : ℝ) + (θ₀ : ℝ) + (n : ℝ) / 2 : ℝ) : ℂ) := by
    intro ν hν
    have h1 := hvec_pos_lim N₀ le_rfl
    have h2 := hvec_pos_lim ν hν
    have hshift := hper_step x_base (ν - N₀)
    have h2' : Tendsto (fun ε : ℝ => (ε : ℂ) • hvec ((x_base : ℂ) + (ε : ℂ)))
        (nhdsWithin 0 {(0 : ℝ)}ᶜ)
        (nhds ((Mc (((ν : ℝ) + (θ₀ : ℝ) + (n : ℝ) / 2 : ℝ) : ℂ))⁻¹.mulVec
          (fun j : Fin k => ((aggregatePoly Bset Θ P θ₀).map (algebraMap ℚ ℂ)).eval
            ((((ν + j.1 : ℕ) : ℝ) + (θ₀ : ℝ) + (n : ℝ) / 2 : ℝ) : ℂ)))) := by
      refine h2.congr' ?_
      filter_upwards [hshift] with ε hε
      have harg : (((ν : ℝ) + (θ₀ : ℝ) + (n : ℝ) / 2 : ℝ) : ℂ) + (ε : ℂ) =
          (x_base : ℂ) + ((ν - N₀ : ℕ) : ℂ) + (ε : ℂ) := by
        dsimp [x_base]; rw [Nat.cast_sub hν]; push_cast; ring
      rw [harg, hε]
    have hc_eq : c = (Mc (((ν : ℝ) + (θ₀ : ℝ) + (n : ℝ) / 2 : ℝ) : ℂ))⁻¹.mulVec
        (fun j : Fin k => ((aggregatePoly Bset Θ P θ₀).map (algebraMap ℚ ℂ)).eval
          ((((ν + j.1 : ℕ) : ℝ) + (θ₀ : ℝ) + (n : ℝ) / 2 : ℝ) : ℂ)) :=
      tendsto_nhds_unique h1 h2'
    rcases Finset.mem_biUnion.mp hθ₀ with ⟨b₀, hb₀, hθ₀b₀⟩
    have hθ₀_pos : (0 : ℝ) < (θ₀ : ℝ) := by exact_mod_cast (hΘ_rg b₀ hb₀ θ₀ hθ₀b₀).1
    have hdet : (Mc (((ν : ℝ) + (θ₀ : ℝ) + (n : ℝ) / 2 : ℝ) : ℂ)).det ≠ 0 := by
      rw [hdet_eq]; apply hN₀
      rw [abs_of_pos (by positivity)]
      have : (N₀ : ℝ) ≤ (ν : ℝ) := by exact_mod_cast hν
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hmul : (Mc (((ν : ℝ) + (θ₀ : ℝ) + (n : ℝ) / 2 : ℝ) : ℂ)).mulVec c =
        fun j : Fin k => ((aggregatePoly Bset Θ P θ₀).map (algebraMap ℚ ℂ)).eval
          ((((ν + j.1 : ℕ) : ℝ) + (θ₀ : ℝ) + (n : ℝ) / 2 : ℝ) : ℂ) := by
      conv_lhs => rw [hc_eq]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mulVec]
    have h0 := congr_fun hmul ⟨0, hkpos⟩
    simp only [Mc, Matrix.mulVec, dotProduct, Matrix.of_apply, Nat.cast_zero, add_zero,
      Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C] at h0 ⊢
    rw [← h0]
    apply Finset.sum_congr rfl; intro i _; ring
  have hneg_eq : ∀ ν : ℕ, N₀ + k ≤ ν →
      -(((aggregatePoly Bset Θ P θ₀).map (algebraMap ℚ ℂ)).eval (-(((ν : ℝ) + (θ₁ : ℝ) + (n : ℝ) / 2 : ℝ) : ℂ))) =
        (∑ i : Fin k, Polynomial.C (c i) * (S i).map (algebraMap ℚ ℂ)).eval
          (-(((ν : ℝ) + (θ₁ : ℝ) + (n : ℝ) / 2 : ℝ) : ℂ)) := by
    intro ν hν
    rcases hn with ⟨m, rfl⟩
    have hθ_sum : ∃ δθ : ℕ, (θ₀ : ℝ) + (θ₁ : ℝ) = (δθ : ℝ) := by
      dsimp [θ₁]
      split_ifs with hlt
      · exact ⟨1, by push_cast; ring⟩
      · rcases Finset.mem_biUnion.mp hθ₀ with ⟨b₀, hb₀, hθ₀b₀⟩
        have heq1 : θ₀ = 1 := le_antisymm (hΘ_rg b₀ hb₀ θ₀ hθ₀b₀).2 (not_lt.mp hlt)
        exact ⟨2, by rw [heq1]; norm_num⟩
    rcases hθ_sum with ⟨δθ, hδθ⟩
    set M : ℕ := N₀ + ν + (m + m) + δθ
    have hdiff : -((ν : ℝ) + (θ₁ : ℝ) + ((m + m : ℕ) : ℝ) / 2) + (M : ℝ) = x_base := by
      dsimp [x_base, M]; push_cast; linarith
    have h1 := hvec_pos_lim N₀ le_rfl
    have h2 := hvec_neg_lim ν hν
    have hshift := hper_step (-((ν : ℝ) + (θ₁ : ℝ) + ((m + m : ℕ) : ℝ) / 2)) M
    have h1' : Tendsto (fun ε : ℝ => (ε : ℂ) • hvec ((-(((ν : ℝ) + (θ₁ : ℝ) + ((m + m : ℕ) : ℝ) / 2 : ℝ) : ℂ)) + (ε : ℂ)))
        (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds c) := by
      refine h1.congr' ?_
      filter_upwards [hshift] with ε hε
      have harg : (x_base : ℂ) + (ε : ℂ) =
          ((-((ν : ℝ) + (θ₁ : ℝ) + ((m + m : ℕ) : ℝ) / 2) : ℝ) : ℂ) + (M : ℂ) + (ε : ℂ) := by
        have hC := congr_arg (fun r : ℝ => (r : ℂ)) hdiff
        push_cast at hC ⊢
        linear_combination -hC
      rw [harg, hε, Complex.ofReal_neg]
    have hc_eq : c = (Mc (-(((ν : ℝ) + (θ₁ : ℝ) + ((m + m : ℕ) : ℝ) / 2 : ℝ) : ℂ)))⁻¹.mulVec
        (fun j : Fin k => -(((aggregatePoly Bset Θ P θ₀).map (algebraMap ℚ ℂ)).eval
          (-((((ν - j.1 : ℕ) : ℝ) + (θ₁ : ℝ) + ((m + m : ℕ) : ℝ) / 2 : ℝ) : ℂ)))) :=
      tendsto_nhds_unique h1' h2
    rcases Finset.mem_biUnion.mp hθ₁_mem with ⟨b₁, hb₁, hθ₁b₁⟩
    have hθ₁_pos : (0 : ℝ) < (θ₁ : ℝ) := by exact_mod_cast (hΘ_rg b₁ hb₁ θ₁ hθ₁b₁).1
    have hdet : (Mc (-(((ν : ℝ) + (θ₁ : ℝ) + ((m + m : ℕ) : ℝ) / 2 : ℝ) : ℂ))).det ≠ 0 := by
      rw [hdet_eq, ← Complex.ofReal_neg]
      apply hN₀
      rw [abs_neg, abs_of_pos (by positivity)]
      have : (N₀ : ℝ) ≤ (ν : ℝ) := by exact_mod_cast (show N₀ ≤ ν by omega)
      linarith [Nat.cast_nonneg (α := ℝ) (m + m)]
    have hmul : (Mc (-(((ν : ℝ) + (θ₁ : ℝ) + ((m + m : ℕ) : ℝ) / 2 : ℝ) : ℂ))).mulVec c =
        fun j : Fin k => -(((aggregatePoly Bset Θ P θ₀).map (algebraMap ℚ ℂ)).eval
          (-((((ν - j.1 : ℕ) : ℝ) + (θ₁ : ℝ) + ((m + m : ℕ) : ℝ) / 2 : ℝ) : ℂ))) := by
      conv_lhs => rw [hc_eq]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mulVec]
    have h0 := congr_fun hmul ⟨0, hkpos⟩
    simp only [Mc, Matrix.mulVec, dotProduct, Matrix.of_apply, Nat.cast_zero, add_zero,
      Nat.sub_zero, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C] at h0 ⊢
    rw [← h0]
    apply Finset.sum_congr rfl; intro i _; ring
  let Qcomb : ℂ[X] := ∑ i : Fin k, Polynomial.C (c i) * (S i).map (algebraMap ℚ ℂ)
  let PsharpC : ℂ[X] := (aggregatePoly Bset Θ P θ₀).map (algebraMap ℚ ℂ)
  have heq_pos : PsharpC = Qcomb := by
    by_contra hne
    have hsub : PsharpC - Qcomb ≠ 0 := sub_ne_zero.mpr hne
    set D0 := (PsharpC - Qcomb).natDegree + 1
    let pts : Finset ℂ := (Finset.range D0).image (fun r => ((((N₀ + r : ℕ) : ℝ) + (θ₀ : ℝ) + (n : ℝ) / 2 : ℝ) : ℂ))
    have hcard : pts.card = D0 := by
      rw [Finset.card_image_of_injective]
      · exact Finset.card_range D0
      · intro a b hab
        have hR : ((N₀ + a : ℕ) : ℝ) + (θ₀ : ℝ) + (n : ℝ) / 2 =
            ((N₀ + b : ℕ) : ℝ) + (θ₀ : ℝ) + (n : ℝ) / 2 := Complex.ofReal_injective hab
        have hN : (N₀ + a : ℕ) = (N₀ + b : ℕ) := by exact_mod_cast (by linarith : ((N₀ + a : ℕ) : ℝ) = ((N₀ + b : ℕ) : ℝ))
        omega
    have hsub_roots : pts.val ⊆ (PsharpC - Qcomb).roots := by
      intro z hz
      rw [Finset.mem_val, Finset.mem_image] at hz
      rcases hz with ⟨r, _, rfl⟩
      rw [Polynomial.mem_roots hsub, Polynomial.IsRoot, Polynomial.eval_sub]
      exact sub_eq_zero.mpr (hpos_eq (N₀ + r) (Nat.le_add_right N₀ r))
    have hcard_le : pts.card ≤ (PsharpC - Qcomb).natDegree :=
      (Multiset.card_le_card ((Multiset.le_iff_subset pts.nodup).mpr hsub_roots)).trans (Polynomial.card_roots' _)
    omega
  have heq_neg : -PsharpC = Qcomb := by
    by_contra hne
    have hsub : -PsharpC - Qcomb ≠ 0 := sub_ne_zero.mpr hne
    set D0 := (-PsharpC - Qcomb).natDegree + 1
    let pts : Finset ℂ := (Finset.range D0).image (fun r => -((((N₀ + k + r : ℕ) : ℝ) + (θ₁ : ℝ) + (n : ℝ) / 2 : ℝ) : ℂ))
    have hcard : pts.card = D0 := by
      rw [Finset.card_image_of_injective]
      · exact Finset.card_range D0
      · intro a b hab
        have hneg := neg_injective hab
        have hR : ((N₀ + k + a : ℕ) : ℝ) + (θ₁ : ℝ) + (n : ℝ) / 2 =
            ((N₀ + k + b : ℕ) : ℝ) + (θ₁ : ℝ) + (n : ℝ) / 2 := Complex.ofReal_injective hneg
        have hN : (N₀ + k + a : ℕ) = (N₀ + k + b : ℕ) := by
          exact_mod_cast (by linarith : ((N₀ + k + a : ℕ) : ℝ) = ((N₀ + k + b : ℕ) : ℝ))
        omega
    have hsub_roots : pts.val ⊆ (-PsharpC - Qcomb).roots := by
      intro z hz
      rw [Finset.mem_val, Finset.mem_image] at hz
      rcases hz with ⟨r, _, rfl⟩
      rw [Polynomial.mem_roots hsub, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_neg]
      exact sub_eq_zero.mpr (hneg_eq (N₀ + k + r) (Nat.le_add_right (N₀ + k) r))
    have hcard_le : pts.card ≤ (-PsharpC - Qcomb).natDegree :=
      (Multiset.card_le_card ((Multiset.le_iff_subset pts.nodup).mpr hsub_roots)).trans (Polynomial.card_roots' _)
    omega
  have hP0 : PsharpC = 0 := by
    have h2 : (2 : ℂ[X]) * PsharpC = 0 := by linear_combination heq_pos - heq_neg
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  exact Polynomial.map_ne_zero hPsharp_ne hP0

/-! ## Part 3: Moment decay on the imaginary axis and Lemma 2 (`nonvanishing_lemma`) -/

lemma natDegree_basisV {n : ℕ} (hn0 : 0 < n) (j : ℕ) :
    (basisV n j).natDegree = j := by
  unfold basisV
  simp only [hn0.ne', ↓reduceIte]
  have hcomp_deg : ∀ r : ℕ, ((choosePolyQ r).comp (Polynomial.X + Polynomial.C ((n : ℚ) / 2))).natDegree = r := by
    intro r
    rw [Polynomial.natDegree_comp, natDegree_choosePolyQ, Polynomial.natDegree_X_add_C, mul_one]
  have hcomp_ne : ∀ r : ℕ, (choosePolyQ r).comp (Polynomial.X + Polynomial.C ((n : ℚ) / 2)) ≠ 0 := by
    intro r h0
    have h1 := congr_arg (fun p : ℚ[X] => p.comp (Polynomial.X - Polynomial.C ((n : ℚ) / 2))) h0
    rw [Polynomial.comp_assoc, Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp,
        sub_add_cancel, Polynomial.comp_X, Polynomial.zero_comp] at h1
    unfold choosePolyQ at h1
    have hne : (1 / (Nat.factorial r : ℚ)) ≠ 0 := one_div_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r))
    have hm : fallingPolyQ r ≠ 0 := (monic_fallingPolyQ r).ne_zero
    exact mul_ne_zero (Polynomial.C_ne_zero.mpr hne) hm h1
  rw [Polynomial.natDegree_mul (pow_ne_zero _ (hcomp_ne n)) (hcomp_ne (j % n)),
      Polynomial.natDegree_pow, hcomp_deg n, hcomp_deg (j % n)]
  have := Nat.div_add_mod j n
  linarith

lemma mem_span_basisV_of_natDegree_lt {n : ℕ} (hn0 : 0 < n) :
    ∀ (d : ℕ) (Q : ℚ[X]), (Q = 0 ∨ Q.natDegree < d) →
      ∃ c : ℕ → ℚ, Q = ∑ j ∈ Finset.range d, Polynomial.C (c j) * basisV n j := by
  intro d
  induction d with
  | zero =>
    intro Q hQ
    rcases hQ with rfl | hlt
    · exact ⟨fun _ => 0, by simp⟩
    · exact (Nat.not_lt_zero _ hlt).elim
  | succ d ih =>
    intro Q hQ
    by_cases hQ0 : Q = 0
    · exact ⟨fun _ => 0, by simp [hQ0]⟩
    have hdeg_le : Q.natDegree ≤ d := by
      rcases hQ with h0 | hlt
      · exact (hQ0 h0).elim
      · omega
    set α : ℚ := Q.coeff d / (basisV n d).leadingCoeff
    have hVne : basisV n d ≠ 0 := by
      intro h0
      rcases d with _ | d'
      · unfold basisV at h0; simp [hn0.ne', choosePolyQ, fallingPolyQ] at h0
      · have := natDegree_basisV hn0 (d' + 1); rw [h0, Polynomial.natDegree_zero] at this; omega
    have hlc_ne : (basisV n d).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hVne
    set Q' : ℚ[X] := Q - Polynomial.C α * basisV n d
    have hQ'lt : Q' = 0 ∨ Q'.natDegree < d := by
      by_cases hQ'0 : Q' = 0
      · exact Or.inl hQ'0
      · right
        have hle' : Q'.natDegree ≤ d := by
          refine (Polynomial.natDegree_sub_le _ _).trans (max_le hdeg_le ?_)
          exact (Polynomial.natDegree_C_mul_le _ _).trans (by rw [natDegree_basisV hn0 d])
        have hcd : Q'.coeff d = 0 := by
          dsimp [Q', α]
          rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul]
          have hVd : (basisV n d).coeff d = (basisV n d).leadingCoeff := by
            rw [Polynomial.leadingCoeff, natDegree_basisV hn0 d]
          rw [hVd, div_mul_cancel₀ _ hlc_ne, sub_self]
        by_contra hge
        have heq_d : Q'.natDegree = d := le_antisymm hle' (not_lt.mp hge)
        have hlc0 : Q'.leadingCoeff = 0 := by rw [Polynomial.leadingCoeff, heq_d, hcd]
        exact hQ'0 (Polynomial.leadingCoeff_eq_zero.mp hlc0)
    rcases ih Q' hQ'lt with ⟨c', hc'⟩
    refine ⟨fun j => if j = d then α else c' j, ?_⟩
    rw [Finset.sum_range_succ]
    simp only [↓reduceIte]
    have hsum : ∑ j ∈ Finset.range d, Polynomial.C (if j = d then α else c' j) * basisV n j = Q' := by
      rw [hc']
      apply Finset.sum_congr rfl
      intro j hj
      simp only [Finset.mem_range] at hj
      simp [show j ≠ d by omega]
    rw [hsum]
    dsimp [Q']
    ring

lemma inv_sub_eq_sum_add_rem (z x : ℂ) (d : ℕ) (hz : z ≠ 0) (hzx : z - x ≠ 0) :
    1 / (z - x) = (∑ m ∈ Finset.range d, x ^ m / z ^ (m + 1)) + x ^ d / (z ^ d * (z - x)) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ, ih]
    have hzpow : z ^ d ≠ 0 := pow_ne_zero d hz
    field_simp
    ring

lemma cauchyF_imag_decay {n s D d : ℕ} (Bset : Finset ℕ) (Θ : ℕ → Finset ℚ) (P : ℕ → ℚ[X])
    (hΘ_rg : ∀ b ∈ Bset, ∀ θ ∈ Θ b, (0 : ℚ) < θ)
    (hPdeg : ∀ b ∈ Bset, (P b).natDegree ≤ D)
    (hdeg : D + d + 2 ≤ (n + 1) * s)
    (hmom0 : ∀ m < d, zetaLinearForm n s Bset Θ P (Polynomial.X ^ m) = 0) (j : ℕ) :
    ∃ M : ℝ, ∀ y : ℝ, 1 ≤ y →
      ‖cauchyF n s Bset Θ P (Complex.I * (y : ℂ) + (j : ℂ))‖ ≤ M / y ^ (d + 1) := by
  set M₀ : ℝ := ∑ b ∈ Bset, ∑ θ ∈ Θ b, ∑' ν : ℕ,
    2 * (commonKernel n s ((ν : ℝ) + (θ : ℝ)) *
      |((P b).map (algebraMap ℚ ℝ)).eval ((ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2)| *
      ((ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2) ^ d)
  refine ⟨M₀, fun y hy => ?_⟩
  set z : ℂ := Complex.I * (y : ℂ) + (j : ℂ)
  have hym : y ≤ ‖z‖ := by
    have him : z.im = y := by dsimp [z]; simp
    calc
      y = |z.im| := by rw [him, abs_of_pos (by linarith)]
      _ ≤ ‖z‖ := Complex.abs_im_le_norm z
  have hz_ne : z ≠ 0 := by intro h0; rw [h0, norm_zero] at hym; linarith
  have hzx_ge : ∀ x : ℝ, y ≤ ‖z - (x : ℂ)‖ := by
    intro x
    have him : (z - (x : ℂ)).im = y := by dsimp [z]; simp
    calc
      y = |(z - (x : ℂ)).im| := by rw [him, abs_of_pos (by linarith)]
      _ ≤ ‖z - (x : ℂ)‖ := Complex.abs_im_le_norm _
  have hzx_pos_ge : ∀ x : ℝ, y ≤ ‖z + (x : ℂ)‖ := by
    intro x
    simpa [sub_neg_eq_add] using hzx_ge (-x)
  have hF_eq : cauchyF n s Bset Θ P z =
      ∑ b ∈ Bset, ∑ θ ∈ Θ b, ∑' ν : ℕ,
        ((commonKernel n s ((ν : ℝ) + (θ : ℝ)) *
          ((P b).map (algebraMap ℚ ℝ)).eval ((ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2) : ℝ) : ℂ) *
        ((((ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2 : ℝ) : ℂ) ^ d / (z ^ d * (z - (((ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2 : ℝ) : ℂ))) +
         (-(((ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2 : ℝ) : ℂ)) ^ d / (z ^ d * (z + (((ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2 : ℝ) : ℂ)))) := by
    have hsumm_m : ∀ b ∈ Bset, ∀ θ ∈ Θ b, ∀ m < d,
        Summable (fun ν : ℕ =>
          ((commonKernel n s ((ν : ℝ) + (θ : ℝ)) *
            ((P b).map (algebraMap ℚ ℝ)).eval ((ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2) : ℝ) : ℂ) *
          (((((ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2 : ℝ) : ℂ) ^ m +
            (-(((ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2 : ℝ) : ℂ)) ^ m) / z ^ (m + 1))) := by
      intro b hb θ hθ m hm
      have hθR : (0 : ℝ) < (θ : ℝ) := by exact_mod_cast hΘ_rg b hb θ hθ
      have hbase := (summable_kernel_poly_pow (n := n) (s := s) (m := m) (hPdeg b hb) (by omega) hθR).mul_left (2 / ‖z ^ (m + 1)‖)
      rw [← summable_norm_iff]
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun ν => ?_) hbase
      set x := (ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2
      have hx0 : 0 < x := by positivity
      have hkt := (commonKernel_le_pow_inv n s (by positivity : 0 < (ν : ℝ) + (θ : ℝ))).1
      rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hkt]
      have hsum_le : ‖(x : ℂ) ^ m + (-(x : ℂ)) ^ m‖ ≤ 2 * x ^ m := by
        calc
          ‖(x : ℂ) ^ m + (-(x : ℂ)) ^ m‖ ≤ ‖(x : ℂ) ^ m‖ + ‖(-(x : ℂ)) ^ m‖ := norm_add_le _ _
          _ = x ^ m + x ^ m := by rw [norm_pow, norm_pow, norm_neg, Complex.norm_real, Real.norm_of_nonneg hx0.le]
          _ = 2 * x ^ m := by ring
      have h1 := div_le_div_of_nonneg_right hsum_le (norm_nonneg (z ^ (m + 1)))
      have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hkt.le (abs_nonneg (((P b).map (algebraMap ℚ ℝ)).eval x)))
      exact h2.trans (le_of_eq (by ring))
    have hsumm_rem : ∀ b ∈ Bset, ∀ θ ∈ Θ b,
        Summable (fun ν : ℕ =>
          ((commonKernel n s ((ν : ℝ) + (θ : ℝ)) *
            ((P b).map (algebraMap ℚ ℝ)).eval ((ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2) : ℝ) : ℂ) *
          ((((ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2 : ℝ) : ℂ) ^ d / (z ^ d * (z - (((ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2 : ℝ) : ℂ))) +
           (-(((ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2 : ℝ) : ℂ)) ^ d / (z ^ d * (z + (((ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2 : ℝ) : ℂ))))) := by
      intro b hb θ hθ
      have hθR : (0 : ℝ) < (θ : ℝ) := by exact_mod_cast hΘ_rg b hb θ hθ
      have hbase := (summable_kernel_poly_pow (m := d) (hPdeg b hb) hdeg hθR).mul_left (2 / y ^ (d + 1))
      rw [← summable_norm_iff]
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun ν => ?_) hbase
      set x := (ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2
      have hx0 : 0 < x := by positivity
      have hkt := (commonKernel_le_pow_inv n s (by positivity : 0 < (ν : ℝ) + (θ : ℝ))).1
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hkt]
      have hrem_le : ‖(x : ℂ) ^ d / (z ^ d * (z - (x : ℂ))) + (-(x : ℂ)) ^ d / (z ^ d * (z + (x : ℂ)))‖ ≤
          2 * x ^ d / y ^ (d + 1) := by
        have hden1 : y ^ (d + 1) ≤ ‖z ^ d * (z - (x : ℂ))‖ := by
          rw [norm_mul, norm_pow, pow_succ]
          exact mul_le_mul (pow_le_pow_left₀ (by linarith) hym d) (hzx_ge x) (by linarith) (by positivity)
        have hden2 : y ^ (d + 1) ≤ ‖z ^ d * (z + (x : ℂ))‖ := by
          rw [norm_mul, norm_pow, pow_succ]
          exact mul_le_mul (pow_le_pow_left₀ (by linarith) hym d) (hzx_pos_ge x) (by linarith) (by positivity)
        calc
          _ ≤ ‖(x : ℂ) ^ d / (z ^ d * (z - (x : ℂ)))‖ + ‖(-(x : ℂ)) ^ d / (z ^ d * (z + (x : ℂ)))‖ := norm_add_le _ _
          _ = x ^ d / ‖z ^ d * (z - (x : ℂ))‖ + x ^ d / ‖z ^ d * (z + (x : ℂ))‖ := by
              rw [norm_div, norm_div, norm_pow, norm_pow, norm_neg, Complex.norm_real, Real.norm_of_nonneg hx0.le]
          _ ≤ x ^ d / y ^ (d + 1) + x ^ d / y ^ (d + 1) :=
              add_le_add (div_le_div_of_nonneg_left (by positivity) (by positivity) hden1)
                (div_le_div_of_nonneg_left (by positivity) (by positivity) hden2)
          _ = 2 * x ^ d / y ^ (d + 1) := by ring
      have h2 := mul_le_mul_of_nonneg_left hrem_le (mul_nonneg hkt.le (abs_nonneg (((P b).map (algebraMap ℚ ℝ)).eval x)))
      exact h2.trans (le_of_eq (by ring))
    have hsplit : cauchyF n s Bset Θ P z =
        (∑ m ∈ Finset.range d, ((zetaLinearForm n s Bset Θ P (Polynomial.X ^ m) : ℝ) : ℂ) / z ^ (m + 1)) +
        ∑ b ∈ Bset, ∑ θ ∈ Θ b, ∑' ν : ℕ,
          ((commonKernel n s ((ν : ℝ) + (θ : ℝ)) *
            ((P b).map (algebraMap ℚ ℝ)).eval ((ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2) : ℝ) : ℂ) *
          ((((ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2 : ℝ) : ℂ) ^ d / (z ^ d * (z - (((ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2 : ℝ) : ℂ))) +
           (-(((ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2 : ℝ) : ℂ)) ^ d / (z ^ d * (z + (((ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2 : ℝ) : ℂ)))) := by
      have hmom_rew : ∑ m ∈ Finset.range d, ((zetaLinearForm n s Bset Θ P (Polynomial.X ^ m) : ℝ) : ℂ) / z ^ (m + 1) =
          ∑ b ∈ Bset, ∑ θ ∈ Θ b, ∑' ν : ℕ, ∑ m ∈ Finset.range d,
            ((commonKernel n s ((ν : ℝ) + (θ : ℝ)) *
              ((P b).map (algebraMap ℚ ℝ)).eval ((ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2) : ℝ) : ℂ) *
            (((((ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2 : ℝ) : ℂ) ^ m +
              (-(((ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2 : ℝ) : ℂ)) ^ m) / z ^ (m + 1)) := by
        unfold zetaLinearForm
        simp only [Polynomial.map_pow, Polynomial.map_X, Polynomial.eval_pow, Polynomial.eval_X,
          Complex.ofReal_sum, Complex.ofReal_tsum, Finset.sum_div]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro b hb
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro θ hθ
        rw [Summable.tsum_finsetSum (fun m hm => hsumm_m b hb θ hθ m (Finset.mem_range.mp hm))]
        apply Finset.sum_congr rfl; intro m _
        rw [← tsum_div_const]
        apply tsum_congr; intro ν
        push_cast; ring_nf
      rw [hmom_rew, ← Finset.sum_add_distrib]
      unfold cauchyF
      apply Finset.sum_congr rfl; intro b hb
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro θ hθ
      rw [← (summable_sum (fun m hm => hsumm_m b hb θ hθ m (Finset.mem_range.mp hm))).tsum_add (hsumm_rem b hb θ hθ)]
      apply tsum_congr; intro ν
      set x := (ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2
      have hne1 : z - (x : ℂ) ≠ 0 := fun h0 => by have := hzx_ge x; rw [h0, norm_zero] at this; linarith
      have hne2 : z - -(x : ℂ) ≠ 0 := fun h0 => by
        have := hzx_pos_ge x; rw [sub_neg_eq_add] at h0; rw [h0, norm_zero] at this; linarith
      have hex1 := inv_sub_eq_sum_add_rem z (x : ℂ) d hz_ne hne1
      have hex2 := inv_sub_eq_sum_add_rem z (-(x : ℂ)) d hz_ne hne2
      rw [sub_neg_eq_add] at hex2
      rw [hex1, hex2, ← Finset.mul_sum]
      have hsum_add : (∑ m ∈ Finset.range d, (x : ℂ) ^ m / z ^ (m + 1)) +
          (∑ m ∈ Finset.range d, (-(x : ℂ)) ^ m / z ^ (m + 1)) =
          ∑ m ∈ Finset.range d, ((x : ℂ) ^ m + (-(x : ℂ)) ^ m) / z ^ (m + 1) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro m _; ring
      linear_combination ((commonKernel n s ((ν : ℝ) + (θ : ℝ)) *
        ((P b).map (algebraMap ℚ ℝ)).eval x : ℝ) : ℂ) * hsum_add
    rw [hsplit]
    have hmom_sum0 : ∑ m ∈ Finset.range d, ((zetaLinearForm n s Bset Θ P (Polynomial.X ^ m) : ℝ) : ℂ) / z ^ (m + 1) = 0 :=
      Finset.sum_eq_zero (fun m hm => by rw [hmom0 m (Finset.mem_range.mp hm), Complex.ofReal_zero, zero_div])
    rw [hmom_sum0, zero_add]
  rw [hF_eq]
  dsimp [M₀]
  rw [Finset.sum_div]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun b hb => ?_))
  rw [Finset.sum_div]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun θ hθ => ?_))
  have hθR : (0 : ℝ) < (θ : ℝ) := by exact_mod_cast hΘ_rg b hb θ hθ
  have hbase := (summable_kernel_poly_pow (m := d) (hPdeg b hb) hdeg hθR).mul_left 2
  have hterm : ∀ ν : ℕ, ‖((commonKernel n s ((ν : ℝ) + (θ : ℝ)) *
        ((P b).map (algebraMap ℚ ℝ)).eval ((ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2) : ℝ) : ℂ) *
      ((((ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2 : ℝ) : ℂ) ^ d / (z ^ d * (z - (((ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2 : ℝ) : ℂ))) +
       (-(((ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2 : ℝ) : ℂ)) ^ d / (z ^ d * (z + (((ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2 : ℝ) : ℂ))))‖ ≤
      (2 * (commonKernel n s ((ν : ℝ) + (θ : ℝ)) *
        |((P b).map (algebraMap ℚ ℝ)).eval ((ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2)| *
        ((ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2) ^ d)) / y ^ (d + 1) := by
    intro ν
    set x := (ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2
    have hx0 : 0 < x := by positivity
    have hkt := (commonKernel_le_pow_inv n s (by positivity : 0 < (ν : ℝ) + (θ : ℝ))).1
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hkt]
    have hden1 : y ^ (d + 1) ≤ ‖z ^ d * (z - (x : ℂ))‖ := by
      rw [norm_mul, norm_pow, pow_succ]
      exact mul_le_mul (pow_le_pow_left₀ (by linarith) hym d) (hzx_ge x) (by linarith) (by positivity)
    have hden2 : y ^ (d + 1) ≤ ‖z ^ d * (z + (x : ℂ))‖ := by
      rw [norm_mul, norm_pow, pow_succ]
      exact mul_le_mul (pow_le_pow_left₀ (by linarith) hym d) (hzx_pos_ge x) (by linarith) (by positivity)
    have hrem_le : ‖(x : ℂ) ^ d / (z ^ d * (z - (x : ℂ))) + (-(x : ℂ)) ^ d / (z ^ d * (z + (x : ℂ)))‖ ≤
        2 * x ^ d / y ^ (d + 1) := by
      calc
        _ ≤ ‖(x : ℂ) ^ d / (z ^ d * (z - (x : ℂ)))‖ + ‖(-(x : ℂ)) ^ d / (z ^ d * (z + (x : ℂ)))‖ := norm_add_le _ _
        _ = x ^ d / ‖z ^ d * (z - (x : ℂ))‖ + x ^ d / ‖z ^ d * (z + (x : ℂ))‖ := by
            rw [norm_div, norm_div, norm_pow, norm_pow, norm_neg, Complex.norm_real, Real.norm_of_nonneg hx0.le]
        _ ≤ x ^ d / y ^ (d + 1) + x ^ d / y ^ (d + 1) :=
            add_le_add (div_le_div_of_nonneg_left (by positivity) (by positivity) hden1)
              (div_le_div_of_nonneg_left (by positivity) (by positivity) hden2)
        _ = 2 * x ^ d / y ^ (d + 1) := by ring
    have h2 := mul_le_mul_of_nonneg_left hrem_le (mul_nonneg hkt.le (abs_nonneg (((P b).map (algebraMap ℚ ℝ)).eval x)))
    exact h2.trans (le_of_eq (by ring))
  have hsumm_rhs := hbase.div_const (y ^ (d + 1))
  refine (norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hsumm_rhs)).trans ?_
  rw [← tsum_div_const]
  exact (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hsumm_rhs).tsum_le_tsum hterm hsumm_rhs

lemma norm_poly_imag_eventually_ge {C : ℂ[X]} (hC : C ≠ 0) :
    ∃ Y₀ : ℝ, 1 ≤ Y₀ ∧ ∀ y : ℝ, Y₀ ≤ y → ‖C.leadingCoeff‖ / 2 ≤ ‖C.eval (Complex.I * (y : ℂ))‖ := by
  set m := C.natDegree
  have hlc : 0 < ‖C.leadingCoeff‖ := norm_pos_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hC)
  set K : ℝ := ∑ r ∈ Finset.range m, ‖C.coeff r‖
  refine ⟨max 1 (2 * K / ‖C.leadingCoeff‖ + 1), le_max_left _ _, fun y hy => ?_⟩
  have hy1 : 1 ≤ y := le_trans (le_max_left _ _) hy
  have hyK : 2 * K / ‖C.leadingCoeff‖ + 1 ≤ y := le_trans (le_max_right _ _) hy
  set z : ℂ := Complex.I * (y : ℂ)
  have hznorm : ‖z‖ = y := by dsimp [z]; rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ]
  have htail : ‖∑ r ∈ Finset.range m, C.coeff r * z ^ r‖ ≤ K * y ^ (m - 1) := by
    refine (norm_sum_le _ _).trans ?_
    calc
      ∑ r ∈ Finset.range m, ‖C.coeff r * z ^ r‖
        = ∑ r ∈ Finset.range m, ‖C.coeff r‖ * y ^ r := by
            apply Finset.sum_congr rfl; intro r _; rw [norm_mul, norm_pow, hznorm]
      _ ≤ ∑ r ∈ Finset.range m, ‖C.coeff r‖ * y ^ (m - 1) := by
            apply Finset.sum_le_sum; intro r hr
            simp only [Finset.mem_range] at hr
            exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hy1 (by omega)) (norm_nonneg _)
      _ = K * y ^ (m - 1) := by rw [← Finset.sum_mul]
  have htop : ‖C.coeff m * z ^ m‖ = ‖C.leadingCoeff‖ * y ^ m := by
    rw [norm_mul, norm_pow, hznorm]; rfl
  rcases hm : m with _ | m'
  · have hdeg0 : C.natDegree = 0 := hm
    rw [hdeg0]
    simp only [Finset.range_zero, Finset.sum_empty, zero_add, pow_zero, mul_one]
    have hcoeff : C.coeff 0 = C.leadingCoeff := by rw [Polynomial.leadingCoeff, hdeg0]
    rw [hcoeff]
    linarith
  · have htri := norm_sub_norm_le (C.coeff m * z ^ m) (-(∑ r ∈ Finset.range m, C.coeff r * z ^ r))
    rw [sub_neg_eq_add, add_comm, norm_neg, htop] at htri
    have htail' : ‖∑ r ∈ Finset.range m, C.coeff r * z ^ r‖ ≤ K * y ^ m' := by
      simpa [hm] using htail
    have hK_le : K ≤ ‖C.leadingCoeff‖ * y / 2 := by
      have := (div_le_iff₀ hlc).mp (by linarith : 2 * K / ‖C.leadingCoeff‖ ≤ y)
      linarith
    have hpow_ge : (1 : ℝ) ≤ y ^ m' := one_le_pow₀ hy1
    have hdiff : ‖C.leadingCoeff‖ / 2 * y ^ m' ≤ ‖C.leadingCoeff‖ * y ^ m - K * y ^ m' := by
      have h1 : ‖C.leadingCoeff‖ / 2 ≤ ‖C.leadingCoeff‖ * y - K := by nlinarith
      rw [hm, pow_succ]
      have h2 := mul_le_mul_of_nonneg_right h1 (pow_nonneg (by linarith : 0 ≤ y) m')
      linarith
    have hge : ‖C.leadingCoeff‖ / 2 ≤ ‖C.leadingCoeff‖ / 2 * y ^ m' := by nlinarith
    linarith

/-- **Lemma 2 of `paper.tex` (Nonvanishing)**:
If `D + d + 2 ≤ (n + 1) * s` where `d = (k * D - R.card) + k * (2 * s + 2 * |U|) + 1`,
then `∃ j < d, zetaLinearForm n s Bset Θ P (basisV n j) ≠ 0`. -/
theorem nonvanishing_lemma {n s D k : ℕ} (hn : Even n) (hn0 : 0 < n) (hs : Odd s) (hs3 : 3 ≤ s)
    (Bset : Finset ℕ) (Θ : ℕ → Finset ℚ) (P : ℕ → ℚ[X])
    (hΘ_rg : ∀ b ∈ Bset, ∀ θ ∈ Θ b, (0 : ℚ) < θ ∧ θ ≤ 1)
    (hΘ_sym : ∀ b ∈ Bset, ∀ θ ∈ Θ b, θ < 1 → 1 - θ ∈ Θ b)
    (hPdeg : ∀ b ∈ Bset, (P b).natDegree ≤ D)
    (hPeven : ∀ b ∈ Bset, (P b).comp (-Polynomial.X) = P b)
    (S : Fin k → ℚ[X]) (hSli : LinearIndependent ℚ S) (hSdeg : ∀ i, (S i).natDegree ≤ D)
    (hPspan : ∀ b ∈ Bset, ∃ c : Fin k → ℚ, P b = ∑ i : Fin k, Polynomial.C (c i) * S i)
    (R : Finset ℚ)
    (hR : ∀ x ∈ R, ∃ c : Fin k → ℚ, c ≠ 0 ∧
      ∀ r : Fin (k + 1), (∑ i : Fin k, Polynomial.C (c i) * S i).eval (x + (r.1 : ℚ)) = 0)
    {θ₀ : ℚ} (hθ₀ : θ₀ ∈ Bset.biUnion Θ) (hPsharp_ne : aggregatePoly Bset Θ P θ₀ ≠ 0)
    (hDegCond : D + ((k * D - R.card) + k * (2 * s + 2 * (Bset.biUnion Θ).card) + 1) + 2 ≤ (n + 1) * s) :
    ∃ j < (k * D - R.card) + k * (2 * s + 2 * (Bset.biUnion Θ).card) + 1,
      zetaLinearForm n s Bset Θ P (basisV n j) ≠ 0 := by
  set U := Bset.biUnion Θ
  set d : ℕ := (k * D - R.card) + k * (2 * s + 2 * U.card) + 1
  by_contra hall0
  push Not at hall0
  have hmom0 : ∀ m < d, zetaLinearForm n s Bset Θ P (Polynomial.X ^ m) = 0 := by
    intro m hm
    rcases mem_span_basisV_of_natDegree_lt hn0 d (Polynomial.X ^ m)
        (Or.inr (by rw [Polynomial.natDegree_X_pow]; exact hm)) with ⟨c, hc⟩
    have hlin : zetaLinearForm n s Bset Θ P (∑ j ∈ Finset.range d, Polynomial.C (c j) * basisV n j) =
        ∑ j ∈ Finset.range d, (c j : ℝ) * zetaLinearForm n s Bset Θ P (basisV n j) := by
      unfold zetaLinearForm
      have hterm_summ : ∀ b ∈ Bset, ∀ θ ∈ Θ b, ∀ j ∈ Finset.range d,
          Summable (fun ν : ℕ =>
            (c j : ℝ) * (commonKernel n s ((ν : ℝ) + (θ : ℝ)) *
              ((P b).map (algebraMap ℚ ℝ)).eval ((ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2) *
              (((basisV n j).map (algebraMap ℚ ℝ)).eval ((ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2) +
               ((basisV n j).map (algebraMap ℚ ℝ)).eval (-((ν : ℝ) + (θ : ℝ)) - (n : ℝ) / 2)))) := by
        intro b hb θ hθ j hj
        have hθR : (0 : ℝ) < (θ : ℝ) := by exact_mod_cast (hΘ_rg b hb θ hθ).1
        have hNdeg : ((P b).comp (Polynomial.X + Polynomial.C ((n : ℚ) / 2)) *
            (basisE n j).comp (Polynomial.X + Polynomial.C ((n : ℚ) / 2))).natDegree + 2 ≤ (n + 1) * s := by
          have h1 : ((P b).comp (Polynomial.X + Polynomial.C ((n : ℚ) / 2))).natDegree ≤ D :=
            Polynomial.natDegree_comp_le.trans (by rw [Polynomial.natDegree_X_add_C, mul_one]; exact hPdeg b hb)
          have h2 : ((basisE n j).comp (Polynomial.X + Polynomial.C ((n : ℚ) / 2))).natDegree ≤ j := by
            refine Polynomial.natDegree_comp_le.trans ?_
            rw [Polynomial.natDegree_X_add_C, mul_one]
            unfold basisE
            refine (Polynomial.natDegree_add_le _ _).trans (max_le (by rw [natDegree_basisV hn0 j]) ?_)
            exact Polynomial.natDegree_comp_le.trans (by
              rw [Polynomial.natDegree_neg, Polynomial.natDegree_X, mul_one, natDegree_basisV hn0 j])
          have h3 := Polynomial.natDegree_mul_le (p := (P b).comp (Polynomial.X + Polynomial.C ((n : ℚ) / 2)))
            (q := (basisE n j).comp (Polynomial.X + Polynomial.C ((n : ℚ) / 2)))
          simp only [Finset.mem_range] at hj
          omega
        have hhs := (hasSum_orbit_partialFrac (by omega : 2 ≤ s) (Or.inr hNdeg) hθR).summable.mul_left (c j : ℝ)
        refine hhs.congr (fun ν => ?_)
        unfold basisE
        simp only [Polynomial.map_mul, Polynomial.map_comp, Polynomial.map_add, Polynomial.map_neg,
          Polynomial.map_X, Polynomial.map_C, eq_ratCast, Polynomial.eval_mul, Polynomial.eval_comp,
          Polynomial.eval_add, Polynomial.eval_neg, Polynomial.eval_X, Polynomial.eval_C]
        push_cast; ring_nf
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro b hb
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro θ hθ
      have htsum_eq : ∀ j ∈ Finset.range d,
          (c j : ℝ) * ∑' ν : ℕ, commonKernel n s ((ν : ℝ) + (θ : ℝ)) *
            ((P b).map (algebraMap ℚ ℝ)).eval ((ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2) *
            (((basisV n j).map (algebraMap ℚ ℝ)).eval ((ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2) +
             ((basisV n j).map (algebraMap ℚ ℝ)).eval (-((ν : ℝ) + (θ : ℝ)) - (n : ℝ) / 2)) =
          ∑' ν : ℕ, (c j : ℝ) * (commonKernel n s ((ν : ℝ) + (θ : ℝ)) *
            ((P b).map (algebraMap ℚ ℝ)).eval ((ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2) *
            (((basisV n j).map (algebraMap ℚ ℝ)).eval ((ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2) +
             ((basisV n j).map (algebraMap ℚ ℝ)).eval (-((ν : ℝ) + (θ : ℝ)) - (n : ℝ) / 2))) :=
        fun j _ => (tsum_mul_left).symm
      rw [Finset.sum_congr rfl htsum_eq, ← Summable.tsum_finsetSum (fun j hj => hterm_summ b hb θ hθ j hj)]
      apply tsum_congr; intro ν
      simp only [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, eq_ratCast,
        Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j _; ring
    rw [hc, hlin]
    exact Finset.sum_eq_zero (fun j hj => by rw [hall0 j (Finset.mem_range.mp hj), mul_zero])
  rcases exists_reduced_casoratian_cofactors S hSli hSdeg R hR with ⟨qTilde, hqlast, hqdeg, hqannih⟩
  have hPannih : ∀ b ∈ Bset, ∑ j : Fin (k + 1), qTilde j * (P b).comp (Polynomial.X + Polynomial.C (j.1 : ℚ)) = 0 := by
    intro b hb
    rcases hPspan b hb with ⟨cb, hPb⟩
    rw [hPb]
    have hre : ∑ j : Fin (k + 1), qTilde j * (∑ i : Fin k, Polynomial.C (cb i) * S i).comp (Polynomial.X + Polynomial.C (j.1 : ℚ)) =
        ∑ i : Fin k, Polynomial.C (cb i) * ∑ j : Fin (k + 1), qTilde j * (S i).comp (Polynomial.X + Polynomial.C (j.1 : ℚ)) := by
      simp_rw [Polynomial.sum_comp, Polynomial.mul_comp, Polynomial.C_comp, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _; ring
    rw [hre]
    exact Finset.sum_eq_zero (fun i _ => by rw [hqannih i, mul_zero])
  have hD2 : D + 2 ≤ (n + 1) * s := by omega
  rcases shift_elimination_eq_poly hn0 (by omega) Bset Θ P (fun b hb θ hθ => (hΘ_rg b hb θ hθ).1)
      hPdeg hPeven hD2 qTilde hPannih with ⟨C, hC⟩
  have hCne : C ≠ 0 := shift_poly_C_ne_zero hn hs Bset Θ P hΘ_rg hΘ_sym hPdeg hPeven
      hD2 S hSli hPspan qTilde hqlast hqannih hθ₀ hPsharp_ne hC
  rcases norm_poly_imag_eventually_ge hCne with ⟨Y₀, hY₀1, hCge⟩
  choose Mj hMj using fun j : Fin (k + 1) =>
    cauchyF_imag_decay Bset Θ P (fun b hb θ hθ => (hΘ_rg b hb θ hθ).1) hPdeg hDegCond hmom0 j.1
  have hcoeff_bound : ∀ j : Fin (k + 1), ∃ Kj : ℝ, 0 ≤ Kj ∧ ∀ y : ℝ, 1 ≤ y →
      ‖((qTilde j).map (algebraMap ℚ ℂ)).eval (Complex.I * (y : ℂ)) *
        ((shiftMultiplier n s k U j.1).map (algebraMap ℚ ℂ)).eval (Complex.I * (y : ℂ))‖ ≤
        Kj * y ^ (d - 1) := by
    intro j
    let Pj : ℚ[X] := qTilde j * shiftMultiplier n s k U j.1
    have hPj_deg : Pj.natDegree ≤ d - 1 := by
      have h1 := hqdeg j
      have h2 := natDegree_shiftMultiplier_le (n := n) (s := s) U (Nat.lt_succ_iff.mp j.2)
      have h3 : Pj.natDegree ≤ (qTilde j).natDegree + (shiftMultiplier n s k U j.1).natDegree :=
        Polynomial.natDegree_mul_le
      have hd1 : d - 1 = (k * D - R.card) + k * (2 * s + 2 * U.card) := by dsimp [d]
      omega
    set Kj : ℝ := ∑ r ∈ Finset.range d, ‖(Pj.coeff r : ℂ)‖
    refine ⟨Kj, Finset.sum_nonneg (fun _ _ => norm_nonneg _), fun y hy => ?_⟩
    have hmul_eval : ((qTilde j).map (algebraMap ℚ ℂ)).eval (Complex.I * (y : ℂ)) *
        ((shiftMultiplier n s k U j.1).map (algebraMap ℚ ℂ)).eval (Complex.I * (y : ℂ)) =
        (Pj.map (algebraMap ℚ ℂ)).eval (Complex.I * (y : ℂ)) := by
      dsimp [Pj]; rw [Polynomial.map_mul, Polynomial.eval_mul]
    rw [hmul_eval]
    have hdegC : (Pj.map (algebraMap ℚ ℂ)).natDegree < d := by
      have hmap : (Pj.map (algebraMap ℚ ℂ)).natDegree ≤ Pj.natDegree := Polynomial.natDegree_map_le
      have hd_pos : 0 < d := by dsimp [d]; omega
      omega
    rw [Polynomial.eval_eq_sum_range' hdegC]
    refine (norm_sum_le _ _).trans ?_
    have hznorm : ‖Complex.I * (y : ℂ)‖ = y := by
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    calc
      ∑ r ∈ Finset.range d, ‖(Pj.map (algebraMap ℚ ℂ)).coeff r * (Complex.I * (y : ℂ)) ^ r‖
        = ∑ r ∈ Finset.range d, ‖(Pj.coeff r : ℂ)‖ * y ^ r := by
            apply Finset.sum_congr rfl; intro r _; rw [Polynomial.coeff_map, eq_ratCast, norm_mul, norm_pow, hznorm]
      _ ≤ ∑ r ∈ Finset.range d, ‖(Pj.coeff r : ℂ)‖ * y ^ (d - 1) := by
            apply Finset.sum_le_sum; intro r hr
            simp only [Finset.mem_range] at hr
            exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hy (by omega)) (norm_nonneg _)
      _ = Kj * y ^ (d - 1) := by rw [← Finset.sum_mul]
  choose Kj hKj0 hKj using hcoeff_bound
  set Mtot : ℝ := ∑ j : Fin (k + 1), Kj j * max 0 (Mj j)
  have hlc : 0 < ‖C.leadingCoeff‖ := norm_pos_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hCne)
  set y : ℝ := max Y₀ (2 * Mtot / ‖C.leadingCoeff‖ + 1)
  have hyY₀ : Y₀ ≤ y := le_max_left _ _
  have hy1 : 1 ≤ y := le_trans hY₀1 hyY₀
  have hgrid : ∀ b ∈ Bset, ∀ θ ∈ Θ b, ∀ l ≤ k, ∀ ν : ℕ,
      (Complex.I * (y : ℂ)) + (l : ℂ) ≠ (((ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2 : ℝ) : ℂ) ∧
      (Complex.I * (y : ℂ)) + (l : ℂ) ≠ -(((ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2 : ℝ) : ℂ) := by
    intro b _ θ _ l _ ν
    constructor
    · intro h0; have him := congr_arg Complex.im h0; simp at him; linarith
    · intro h0; have him := congr_arg Complex.im h0; simp at him; linarith
  have hCeq := hC (Complex.I * (y : ℂ)) hgrid
  have hupper : ‖C.eval (Complex.I * (y : ℂ))‖ ≤ Mtot / y := by
    rw [← hCeq]
    refine (norm_sum_le _ _).trans ?_
    dsimp [Mtot]
    rw [Finset.sum_div]
    apply Finset.sum_le_sum
    intro j _
    rw [norm_mul]
    have h1 := hKj j y hy1
    have h2 : ‖cauchyF n s Bset Θ P (Complex.I * (y : ℂ) + (j.1 : ℂ))‖ ≤ max 0 (Mj j) / y ^ (d + 1) :=
      (hMj j y hy1).trans (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity))
    have hprod := mul_le_mul h1 h2 (norm_nonneg _) (mul_nonneg (hKj0 j) (by positivity))
    refine hprod.trans ?_
    have hpow : y ^ (d - 1) / y ^ (d + 1) ≤ 1 / y := by
      have hd1 : d + 1 = (d - 1) + 2 := by dsimp [d]
      rw [hd1, pow_add, pow_two]
      have hy0 : y ≠ 0 := by linarith
      have hpos : 0 < y ^ (d - 1) := by positivity
      have hrew : y ^ (d - 1) / (y ^ (d - 1) * (y * y)) = 1 / (y * y) := by field_simp
      rw [hrew]
      exact one_div_le_one_div_of_le (by linarith) (by nlinarith)
    calc
      Kj j * y ^ (d - 1) * (max 0 (Mj j) / y ^ (d + 1))
        = (Kj j * max 0 (Mj j)) * (y ^ (d - 1) / y ^ (d + 1)) := by ring
      _ ≤ (Kj j * max 0 (Mj j)) * (1 / y) := mul_le_mul_of_nonneg_left hpow
          (mul_nonneg (hKj0 j) (le_max_left _ _))
      _ = Kj j * max 0 (Mj j) / y := by ring
  have hlower := hCge y hyY₀
  have hMtot0 : 0 ≤ Mtot := Finset.sum_nonneg (fun j _ => mul_nonneg (hKj0 j) (le_max_left _ _))
  have hy_gt : 2 * Mtot / ‖C.leadingCoeff‖ < y := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hcontra : Mtot / y < ‖C.leadingCoeff‖ / 2 := by
    rw [div_lt_div_iff₀ (by linarith) two_pos]
    have := (div_lt_iff₀ hlc).mp hy_gt
    linarith
  linarith

end OddZetaCount
