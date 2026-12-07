import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-!
# Closed Double Integral `F(1) = π² / 8` (`advances/paper.tex` Section 3.2)

Proves the exact closed-form evaluation of the limiting fixed-span analytic budget:
1. `symmetrized_algebraic_identity`:
   `(1 - u^2)/(u(u + v)) + (1 - v^2)/(v(u + v)) = 1/(u*v) - 1`.
2. `integral_log_semicircleU_lt_one`:
   `∫ y in (0 : ℝ)..r, Real.log (√(1 - y²)) = ((1+r)log(1+r) + (1-r)log(1-r) - 2r) / 2`.
3. `fixedSpanK_eq`: for `0 ≤ r < 1`,
   `K(r) = ∫ x in 0..r, ∫ y in 0..r, log(√(1-x²) + √(1-y²))`
   equals `r * ∫ y in 0..r, log(√(1-r²) + √(1-y²)) + ((arcsin r)² - r²) / 2`.
4. `fixedSpanF_tendsto_pi_sq_div_eight`:
   `Tendsto fixedSpanF (nhdsWithin 1 (Set.Iio 1)) (nhds (Real.pi ^ 2 / 8))`.
5. `exists_fixedSpan_ratio_lt`: every strict `β³ < 3π² / (16 V)` is achieved at finite `r ∈ (0, 1)`.
-/

noncomputable section
set_option autoImplicit false

namespace OddZetaCount

open Real Filter MeasureTheory intervalIntegral

/-- Quarter-circle profile `u(x) = √(1 - x²)`. -/
def semicircleU (x : ℝ) : ℝ :=
  Real.sqrt (1 - x ^ 2)

/-- Double integral `K(r) = ∫_0^r ∫_0^r log(u(x) + u(y)) dy dx`. -/
def fixedSpanK (r : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..r, ∫ y in (0 : ℝ)..r, Real.log (semicircleU x + semicircleU y)

/-- Limiting analytic budget function `F(r) = r² (3/2 - log(2r)) + K(r)`. -/
def fixedSpanF (r : ℝ) : ℝ :=
  r ^ 2 * (3 / 2 - Real.log (2 * r)) + fixedSpanK r

lemma continuous_semicircleU : Continuous semicircleU := by
  unfold semicircleU
  fun_prop

lemma semicircleU_pos_of_mem_Icc {r x : ℝ} (hr1 : r < 1) (hx : x ∈ Set.Icc (0 : ℝ) r) :
    0 < semicircleU x :=
  Real.sqrt_pos.mpr (by nlinarith [hx.1, hx.2])

/-- Fubini swap on `[0, r] × [0, r]` for a continuous integrand. -/
private lemma intervalIntegral_swap_of_continuousOn {r : ℝ} (hr0 : 0 ≤ r)
    {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) (Set.Icc (0 : ℝ) r ×ˢ Set.Icc (0 : ℝ) r)) :
    (∫ x in (0 : ℝ)..r, ∫ y in (0 : ℝ)..r, f x y) =
      ∫ y in (0 : ℝ)..r, ∫ x in (0 : ℝ)..r, f x y := by
  simp_rw [intervalIntegral.integral_of_le hr0]
  have hint : Integrable (fun p : ℝ × ℝ => f p.1 p.2)
      ((volume.restrict (Set.Ioc (0 : ℝ) r)).prod (volume.restrict (Set.Ioc (0 : ℝ) r))) := by
    rw [Measure.prod_restrict]
    exact (hf.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  exact MeasureTheory.integral_integral_swap hint

/-- Exact algebraic symmetrization identity in `advances/paper.tex` Section 3.2. -/
lemma symmetrized_algebraic_identity {u v : ℝ} (hu : u ≠ 0) (hv : v ≠ 0) (huv : u + v ≠ 0) :
    (1 - u ^ 2) / (u * (u + v)) + (1 - v ^ 2) / (v * (u + v)) = 1 / (u * v) - 1 := by
  field_simp
  ring

/-- `∫_0^r 1 / √(1 - x²) dx = arcsin r` for `0 ≤ r < 1`. -/
lemma integral_inv_semicircleU {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∫ x in (0 : ℝ)..r, 1 / semicircleU x = Real.arcsin r := by
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) r,
      HasDerivAt Real.arcsin (1 / semicircleU x) x := by
    intro x hx
    rw [Set.uIcc_of_le hr0] at hx
    simpa [semicircleU, one_div] using Real.hasDerivAt_arcsin (by linarith [hx.1]) (by linarith [hx.2])
  have hcont : ContinuousOn (fun x => 1 / semicircleU x) (Set.uIcc (0 : ℝ) r) := by
    intro x hx
    rw [Set.uIcc_of_le hr0] at hx
    have hpos : 0 < semicircleU x := semicircleU_pos_of_mem_Icc hr1 hx
    exact (continuousAt_const.div continuous_semicircleU.continuousAt hpos.ne').continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable,
      Real.arcsin_zero, sub_zero]

/-- Integration by parts in `x` for fixed `v > 0` and `0 ≤ r < 1`:
`∫_0^r log(u(x) + v) dx = r * log(u(r) + v) + ∫_0^r (1 - u(x)²) / (u(x) * (u(x) + v)) dx`. -/
lemma integral_log_semicircleU_add {r v : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hv : 0 < v) :
    ∫ x in (0 : ℝ)..r, Real.log (semicircleU x + v) =
      r * Real.log (semicircleU r + v) +
        ∫ x in (0 : ℝ)..r, (1 - (semicircleU x) ^ 2) / (semicircleU x * (semicircleU x + v)) := by
  have hu_pos : ∀ x ∈ Set.uIcc (0 : ℝ) r, 0 < semicircleU x := by
    intro x hx
    rw [Set.uIcc_of_le hr0] at hx
    exact semicircleU_pos_of_mem_Icc hr1 hx
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) r,
      HasDerivAt (fun t => t * Real.log (semicircleU t + v))
        (Real.log (semicircleU x + v) -
          (1 - (semicircleU x) ^ 2) / (semicircleU x * (semicircleU x + v))) x := by
    intro x hx
    have hxIcc : x ∈ Set.Icc (0 : ℝ) r := by rwa [Set.uIcc_of_le hr0] at hx
    have h1x : 0 < 1 - x ^ 2 := by nlinarith [hxIcc.1, hxIcc.2]
    have hux : 0 < semicircleU x := hu_pos x hx
    have hdu : HasDerivAt semicircleU (-x / semicircleU x) x := by
      unfold semicircleU
      have hinner : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (0 - 2 * x) x := by
        have h1 := (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_pow 2 x)
        exact h1.congr_deriv (by ring)
      have hsq := hinner.sqrt h1x.ne'
      exact hsq.congr_deriv (by
        have hne : Real.sqrt (1 - x ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1x).ne'
        field_simp
        ring)
    have hdlog : HasDerivAt (fun t => Real.log (semicircleU t + v))
        ((-x / semicircleU x) / (semicircleU x + v)) x := by
      exact (hdu.add_const v).log (by linarith)
    have hmul := (hasDerivAt_id x).fun_mul hdlog
    exact hmul.congr_deriv (by
      have hsq : (semicircleU x) ^ 2 = 1 - x ^ 2 := Real.sq_sqrt h1x.le
      rw [hsq]
      simp only [id_eq]
      have hne1 : semicircleU x ≠ 0 := hux.ne'
      have hne2 : semicircleU x + v ≠ 0 := by linarith
      field_simp
      ring)
  have hcont1 : ContinuousOn (fun x => Real.log (semicircleU x + v)) (Set.uIcc (0 : ℝ) r) := by
    intro x hx
    have hux := hu_pos x hx
    have hc : ContinuousAt (fun t => semicircleU t + v) x :=
      continuous_semicircleU.continuousAt.add continuousAt_const
    exact (hc.log (by linarith)).continuousWithinAt
  have hcont2 : ContinuousOn
      (fun x => (1 - (semicircleU x) ^ 2) / (semicircleU x * (semicircleU x + v)))
      (Set.uIcc (0 : ℝ) r) := by
    intro x hx
    have hux := hu_pos x hx
    have hc1 : ContinuousAt (fun t => 1 - (semicircleU t) ^ 2) x :=
      continuousAt_const.sub (continuous_semicircleU.continuousAt.pow 2)
    have hc2 : ContinuousAt (fun t => semicircleU t * (semicircleU t + v)) x :=
      continuous_semicircleU.continuousAt.mul
        (continuous_semicircleU.continuousAt.add continuousAt_const)
    exact (hc1.div hc2 (by change semicircleU x * (semicircleU x + v) ≠ 0; positivity)).continuousWithinAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hcont1.intervalIntegrable.sub hcont2.intervalIntegrable)
  rw [intervalIntegral.integral_sub hcont1.intervalIntegrable hcont2.intervalIntegrable] at hftc
  simp only [zero_mul, sub_zero] at hftc
  linarith

/-- Closed formula for `K(r)` on `0 ≤ r < 1`:
`K(r) = r * ∫_0^r log(u(r) + u(y)) dy + ((arcsin r)² - r²) / 2`. -/
theorem fixedSpanK_eq {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    fixedSpanK r =
      r * (∫ y in (0 : ℝ)..r, Real.log (semicircleU r + semicircleU y)) +
        ((Real.arcsin r) ^ 2 - r ^ 2) / 2 := by
  have hu_pos : ∀ y ∈ Set.Icc (0 : ℝ) r, 0 < semicircleU y :=
    fun y hy => semicircleU_pos_of_mem_Icc hr1 hy
  have hu_pos_uIcc : ∀ y ∈ Set.uIcc (0 : ℝ) r, 0 < semicircleU y := by
    intro y hy; rw [Set.uIcc_of_le hr0] at hy; exact hu_pos y hy
  -- Continuity of `(x, y) ↦ log(u(x) + u(y))` on `[0, r]²` allows Fubini.
  have hK_sym : fixedSpanK r =
      ∫ y in (0 : ℝ)..r, ∫ x in (0 : ℝ)..r, Real.log (semicircleU x + semicircleU y) := by
    unfold fixedSpanK
    apply intervalIntegral_swap_of_continuousOn hr0
    intro p hp
    have h1 := hu_pos p.1 hp.1
    have h2 := hu_pos p.2 hp.2
    have hsum : ContinuousAt (fun q : ℝ × ℝ => semicircleU q.1 + semicircleU q.2) p :=
      (continuous_semicircleU.comp continuous_fst).continuousAt.add
        (continuous_semicircleU.comp continuous_snd).continuousAt
    exact (hsum.log (by linarith)).continuousWithinAt
  -- Continuity of the rational integrand `(y, x) ↦ (1 - u(x)²) / (u(x)(u(x) + u(y)))` on `[0, r]²`.
  have hcontJ : ContinuousOn
      (fun p : ℝ × ℝ => (1 - (semicircleU p.2) ^ 2) /
        (semicircleU p.2 * (semicircleU p.2 + semicircleU p.1)))
      (Set.Icc (0 : ℝ) r ×ˢ Set.Icc (0 : ℝ) r) := by
    intro p hp
    have h1 := hu_pos p.1 hp.1
    have h2 := hu_pos p.2 hp.2
    have hc1 : ContinuousAt (fun q : ℝ × ℝ => 1 - (semicircleU q.2) ^ 2) p :=
      continuousAt_const.sub ((continuous_semicircleU.comp continuous_snd).continuousAt.pow 2)
    have hc2 : ContinuousAt (fun q : ℝ × ℝ =>
        semicircleU q.2 * (semicircleU q.2 + semicircleU q.1)) p :=
      (continuous_semicircleU.comp continuous_snd).continuousAt.mul
        ((continuous_semicircleU.comp continuous_snd).continuousAt.add
          (continuous_semicircleU.comp continuous_fst).continuousAt)
    exact (hc1.div hc2 (by
      change semicircleU p.2 * (semicircleU p.2 + semicircleU p.1) ≠ 0; positivity)).continuousWithinAt
  have hintProdJ : Integrable
      (fun p : ℝ × ℝ => (1 - (semicircleU p.2) ^ 2) /
        (semicircleU p.2 * (semicircleU p.2 + semicircleU p.1)))
      ((volume.restrict (Set.Ioc (0 : ℝ) r)).prod (volume.restrict (Set.Ioc (0 : ℝ) r))) := by
    rw [Measure.prod_restrict]
    exact (hcontJ.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  have hintB : IntervalIntegrable
      (fun y => ∫ x in (0 : ℝ)..r,
        (1 - (semicircleU x) ^ 2) / (semicircleU x * (semicircleU x + semicircleU y)))
      volume 0 r := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hr0]
    have hleft := hintProdJ.integral_prod_left
    exact hleft.congr (Filter.Eventually.of_forall (fun y => by
      simp_rw [intervalIntegral.integral_of_le hr0]))
  -- Apply IBP in the inner integral `x` for each `y ∈ [0, r]`.
  have hIBP : ∫ y in (0 : ℝ)..r, ∫ x in (0 : ℝ)..r, Real.log (semicircleU x + semicircleU y) =
      r * (∫ y in (0 : ℝ)..r, Real.log (semicircleU r + semicircleU y)) +
      ∫ y in (0 : ℝ)..r, ∫ x in (0 : ℝ)..r,
        (1 - (semicircleU x) ^ 2) / (semicircleU x * (semicircleU x + semicircleU y)) := by
    have hcongr : ∀ y ∈ Set.uIcc (0 : ℝ) r,
        ∫ x in (0 : ℝ)..r, Real.log (semicircleU x + semicircleU y) =
        r * Real.log (semicircleU r + semicircleU y) +
        ∫ x in (0 : ℝ)..r,
          (1 - (semicircleU x) ^ 2) / (semicircleU x * (semicircleU x + semicircleU y)) :=
      fun y hy => integral_log_semicircleU_add hr0 hr1 (hu_pos_uIcc y hy)
    rw [intervalIntegral.integral_congr hcongr]
    have hcontA : ContinuousOn (fun y => r * Real.log (semicircleU r + semicircleU y))
        (Set.uIcc (0 : ℝ) r) := by
      intro y hy
      have hur : 0 < semicircleU r := hu_pos r ⟨hr0, le_rfl⟩
      have huy : 0 < semicircleU y := hu_pos_uIcc y hy
      have hsum : ContinuousAt (fun t => semicircleU r + semicircleU t) y :=
        continuousAt_const.add continuous_semicircleU.continuousAt
      exact (continuousAt_const.mul (hsum.log (by linarith))).continuousWithinAt
    rw [intervalIntegral.integral_add hcontA.intervalIntegrable hintB,
        intervalIntegral.integral_const_mul]
  -- Symmetrize `J = ∫ y, ∫ x, (1 - u(x)²) / (u(x)(u(x) + u(y)))`.
  set J := ∫ y in (0 : ℝ)..r, ∫ x in (0 : ℝ)..r,
    (1 - (semicircleU x) ^ 2) / (semicircleU x * (semicircleU x + semicircleU y))
  have hJ_swap : J = ∫ y in (0 : ℝ)..r, ∫ x in (0 : ℝ)..r,
      (1 - (semicircleU y) ^ 2) / (semicircleU y * (semicircleU y + semicircleU x)) :=
    intervalIntegral_swap_of_continuousOn hr0 hcontJ
  have hcontJ' : ContinuousOn
      (fun p : ℝ × ℝ => (1 - (semicircleU p.1) ^ 2) /
        (semicircleU p.1 * (semicircleU p.1 + semicircleU p.2)))
      (Set.Icc (0 : ℝ) r ×ˢ Set.Icc (0 : ℝ) r) := by
    intro p hp
    have h1 := hu_pos p.1 hp.1
    have h2 := hu_pos p.2 hp.2
    have hc1 : ContinuousAt (fun q : ℝ × ℝ => 1 - (semicircleU q.1) ^ 2) p :=
      continuousAt_const.sub ((continuous_semicircleU.comp continuous_fst).continuousAt.pow 2)
    have hc2 : ContinuousAt (fun q : ℝ × ℝ =>
        semicircleU q.1 * (semicircleU q.1 + semicircleU q.2)) p :=
      (continuous_semicircleU.comp continuous_fst).continuousAt.mul
        ((continuous_semicircleU.comp continuous_fst).continuousAt.add
          (continuous_semicircleU.comp continuous_snd).continuousAt)
    exact (hc1.div hc2 (by
      change semicircleU p.1 * (semicircleU p.1 + semicircleU p.2) ≠ 0; positivity)).continuousWithinAt
  have hintB' : IntervalIntegrable
      (fun y => ∫ x in (0 : ℝ)..r,
        (1 - (semicircleU y) ^ 2) / (semicircleU y * (semicircleU y + semicircleU x)))
      volume 0 r := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hr0]
    have hintProd : Integrable
        (fun p : ℝ × ℝ => (1 - (semicircleU p.1) ^ 2) /
          (semicircleU p.1 * (semicircleU p.1 + semicircleU p.2)))
        ((volume.restrict (Set.Ioc (0 : ℝ) r)).prod (volume.restrict (Set.Ioc (0 : ℝ) r))) := by
      rw [Measure.prod_restrict]
      exact (hcontJ'.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
    exact hintProd.integral_prod_left.congr (Filter.Eventually.of_forall (fun y => by
      simp_rw [intervalIntegral.integral_of_le hr0]))
  have h2J : 2 * J = (Real.arcsin r) ^ 2 - r ^ 2 := by
    have hadd : J + J = ∫ y in (0 : ℝ)..r, ∫ x in (0 : ℝ)..r,
        (1 / (semicircleU x * semicircleU y) - 1) := by
      conv_lhs => rhs; rw [hJ_swap]
      rw [← intervalIntegral.integral_add hintB hintB']
      apply intervalIntegral.integral_congr
      intro y hy
      dsimp only
      have huy := hu_pos_uIcc y hy
      have hcA : ContinuousOn
          (fun x => (1 - (semicircleU x) ^ 2) / (semicircleU x * (semicircleU x + semicircleU y)))
          (Set.uIcc (0 : ℝ) r) := by
        intro x hx
        have hux := hu_pos_uIcc x hx
        have hc1 : ContinuousAt (fun t => 1 - (semicircleU t) ^ 2) x :=
          continuousAt_const.sub (continuous_semicircleU.continuousAt.pow 2)
        have hc2 : ContinuousAt (fun t => semicircleU t * (semicircleU t + semicircleU y)) x :=
          continuous_semicircleU.continuousAt.mul
            (continuous_semicircleU.continuousAt.add continuousAt_const)
        exact (hc1.div hc2 (by
          change semicircleU x * (semicircleU x + semicircleU y) ≠ 0; positivity)).continuousWithinAt
      have hcB : ContinuousOn
          (fun x => (1 - (semicircleU y) ^ 2) / (semicircleU y * (semicircleU y + semicircleU x)))
          (Set.uIcc (0 : ℝ) r) := by
        intro x hx
        have hux := hu_pos_uIcc x hx
        have hc2 : ContinuousAt (fun t => semicircleU y * (semicircleU y + semicircleU t)) x :=
          continuousAt_const.mul (continuousAt_const.add continuous_semicircleU.continuousAt)
        exact (continuousAt_const.div hc2 (by
          change semicircleU y * (semicircleU y + semicircleU x) ≠ 0; positivity)).continuousWithinAt
      rw [← intervalIntegral.integral_add hcA.intervalIntegrable hcB.intervalIntegrable]
      apply intervalIntegral.integral_congr
      intro x hx
      have hux := hu_pos_uIcc x hx
      have hid := symmetrized_algebraic_identity hux.ne' huy.ne' (by linarith)
      simpa [add_comm (semicircleU y) (semicircleU x)] using hid
    have heval : ∫ y in (0 : ℝ)..r, ∫ x in (0 : ℝ)..r,
        (1 / (semicircleU x * semicircleU y) - 1) = (Real.arcsin r) ^ 2 - r ^ 2 := by
      have hinner : ∀ y ∈ Set.uIcc (0 : ℝ) r,
          ∫ x in (0 : ℝ)..r, (1 / (semicircleU x * semicircleU y) - 1) =
          (1 / semicircleU y) * Real.arcsin r - r := by
        intro y hy
        have huy := hu_pos_uIcc y hy
        have hre : ∀ x, 1 / (semicircleU x * semicircleU y) - 1 =
            (1 / semicircleU y) * (1 / semicircleU x) - 1 := fun x => by ring
        simp_rw [hre]
        have hc1 : ContinuousOn (fun x => (1 / semicircleU y) * (1 / semicircleU x))
            (Set.uIcc (0 : ℝ) r) := by
          intro x hx
          have hux := hu_pos_uIcc x hx
          exact (continuousAt_const.mul
            (continuousAt_const.div continuous_semicircleU.continuousAt hux.ne')).continuousWithinAt
        rw [intervalIntegral.integral_sub hc1.intervalIntegrable intervalIntegrable_const,
            intervalIntegral.integral_const_mul, integral_inv_semicircleU hr0 hr1,
            intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one]
      rw [intervalIntegral.integral_congr hinner]
      have hc2 : ContinuousOn (fun y => (1 / semicircleU y) * Real.arcsin r) (Set.uIcc (0 : ℝ) r) := by
        intro y hy
        have huy := hu_pos_uIcc y hy
        exact ((continuousAt_const.div continuous_semicircleU.continuousAt huy.ne').mul
          continuousAt_const).continuousWithinAt
      rw [intervalIntegral.integral_sub hc2.intervalIntegrable intervalIntegrable_const,
          intervalIntegral.integral_mul_const, integral_inv_semicircleU hr0 hr1,
          intervalIntegral.integral_const, smul_eq_mul, sub_zero]
      ring
    linarith
  rw [hK_sym, hIBP]
  linarith

/-- Elementary evaluation: `∫_0^r log(√(1 - y²)) dy = (1/2) * ((1+r)log(1+r) - (1-r)log(1-r) - 2r)`
for `0 ≤ r < 1`, whose limit as `r → 1⁻` is `log 2 - 1`. -/
lemma integral_log_semicircleU_lt_one {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∫ y in (0 : ℝ)..r, Real.log (semicircleU y) =
      ((1 + r) * Real.log (1 + r) - (1 - r) * Real.log (1 - r) - 2 * r) / 2 := by
  have hderiv : ∀ y ∈ Set.uIcc (0 : ℝ) r,
      HasDerivAt (fun t => ((1 + t) * Real.log (1 + t) - (1 - t) * Real.log (1 - t) - 2 * t) / 2)
        (Real.log (semicircleU y)) y := by
    intro y hy
    rw [Set.uIcc_of_le hr0] at hy
    have hp1 : 0 < 1 + y := by linarith [hy.1]
    have hp2 : 0 < 1 - y := by linarith [hy.2]
    have h1 : HasDerivAt (fun t : ℝ => 1 + t) 1 y := by
      simpa using (hasDerivAt_const y (1 : ℝ)).fun_add (hasDerivAt_id y)
    have h2 : HasDerivAt (fun t : ℝ => 1 - t) (-1) y := by
      simpa using (hasDerivAt_const y (1 : ℝ)).fun_sub (hasDerivAt_id y)
    have hd1 := h1.fun_mul (h1.log hp1.ne')
    have hd2 := h2.fun_mul (h2.log hp2.ne')
    have hd3 := ((hd1.fun_sub hd2).fun_sub ((hasDerivAt_id y).const_mul 2)).div_const 2
    exact hd3.congr_deriv (by
      have hsq : semicircleU y = Real.sqrt ((1 + y) * (1 - y)) := by
        unfold semicircleU; congr 1; ring
      rw [hsq, Real.log_sqrt (mul_nonneg hp1.le hp2.le), Real.log_mul hp1.ne' hp2.ne']
      have hne1 : 1 + y ≠ 0 := hp1.ne'
      have hne2 : 1 - y ≠ 0 := hp2.ne'
      field_simp
      ring)
  have hcont : ContinuousOn (fun y => Real.log (semicircleU y)) (Set.uIcc (0 : ℝ) r) := by
    intro y hy
    rw [Set.uIcc_of_le hr0] at hy
    have huy := semicircleU_pos_of_mem_Icc hr1 hy
    exact (continuous_semicircleU.continuousAt.log huy.ne').continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  simp

/-- Limit of the analytic budget `F(r)` as `r → 1⁻` equals `π² / 8` (`advances/paper.tex` §3.2). -/
theorem fixedSpanF_tendsto_pi_sq_div_eight :
    Tendsto fixedSpanF (nhdsWithin 1 (Set.Iio 1)) (nhds (Real.pi ^ 2 / 8)) := by
  have hmid : Tendsto (fun r : ℝ => ∫ y in (0 : ℝ)..r, Real.log (semicircleU r + semicircleU y))
      (nhdsWithin 1 (Set.Iio 1)) (nhds (Real.log 2 - 1)) := by
    have hlo_lim : Tendsto (fun r : ℝ =>
        ((1 + r) * Real.log (1 + r) - (1 - r) * Real.log (1 - r) - 2 * r) / 2)
        (nhdsWithin 1 (Set.Iio 1)) (nhds (Real.log 2 - 1)) := by
      have h1 : Tendsto (fun r : ℝ => (1 + r) * Real.log (1 + r))
          (nhdsWithin 1 (Set.Iio 1)) (nhds (2 * Real.log 2)) := by
        have hc : ContinuousAt (fun r : ℝ => (1 + r) * Real.log (1 + r)) 1 :=
          (continuousAt_const.add continuousAt_id).mul
            ((continuousAt_const.add continuousAt_id).log (by norm_num))
        have ht := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio (1 : ℝ)))
        simpa [show (1 : ℝ) + 1 = 2 by norm_num] using ht
      have h2 : Tendsto (fun r : ℝ => (1 - r) * Real.log (1 - r))
          (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
        have hsub : Tendsto (fun r : ℝ => 1 - r) (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
          have hc : ContinuousAt (fun r : ℝ => 1 - r) 1 := continuousAt_const.sub continuousAt_id
          simpa using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio (1 : ℝ)))
        have hml : Tendsto (fun t : ℝ => t * Real.log t) (nhds 0) (nhds 0) := by
          simpa using Real.continuous_mul_log.tendsto (0 : ℝ)
        exact hml.comp hsub
      have h3 : Tendsto (fun r : ℝ => 2 * r) (nhdsWithin 1 (Set.Iio 1)) (nhds 2) := by
        have hc : ContinuousAt (fun r : ℝ => 2 * r) 1 := continuousAt_const.mul continuousAt_id
        simpa using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio (1 : ℝ)))
      have hall := ((h1.sub h2).sub h3).div_const 2
      have hval : (2 * Real.log 2 - 0 - 2) / 2 = Real.log 2 - 1 := by ring
      rwa [hval] at hall
    have hhi_lim : Tendsto (fun r : ℝ =>
        ((1 + r) * Real.log (1 + r) - (1 - r) * Real.log (1 - r) - 2 * r) / 2 +
          semicircleU r * Real.arcsin r)
        (nhdsWithin 1 (Set.Iio 1)) (nhds (Real.log 2 - 1)) := by
      have hu0 : Tendsto semicircleU (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
        have hc : ContinuousAt semicircleU 1 := continuous_semicircleU.continuousAt
        simpa [semicircleU] using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio (1 : ℝ)))
      have ha : Tendsto Real.arcsin (nhdsWithin 1 (Set.Iio 1)) (nhds (Real.pi / 2)) := by
        simpa [Real.arcsin_one] using
          (Real.continuous_arcsin.tendsto (1 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Set.Iio (1 : ℝ)))
      simpa using hlo_lim.add (hu0.mul ha)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hhi_lim ?_ ?_
    · filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with r hr1 hr0
      simp only [Set.mem_Iio] at hr1
      simp only [Set.mem_Ioi] at hr0
      rw [← integral_log_semicircleU_lt_one hr0.le hr1]
      apply intervalIntegral.integral_mono_on hr0.le
      · apply ContinuousOn.intervalIntegrable
        intro y hy; rw [Set.uIcc_of_le hr0.le] at hy
        exact (continuous_semicircleU.continuousAt.log
          (semicircleU_pos_of_mem_Icc hr1 hy).ne').continuousWithinAt
      · apply ContinuousOn.intervalIntegrable
        intro y hy; rw [Set.uIcc_of_le hr0.le] at hy
        have hpos : 0 < semicircleU r + semicircleU y :=
          add_pos (semicircleU_pos_of_mem_Icc hr1 ⟨hr0.le, le_rfl⟩) (semicircleU_pos_of_mem_Icc hr1 hy)
        have hsum : ContinuousAt (fun t => semicircleU r + semicircleU t) y :=
          continuousAt_const.add continuous_semicircleU.continuousAt
        exact (hsum.log (by linarith)).continuousWithinAt
      · intro y hy
        have huy : 0 < semicircleU y := semicircleU_pos_of_mem_Icc hr1 hy
        have hur : 0 ≤ semicircleU r := Real.sqrt_nonneg _
        exact Real.log_le_log huy (by linarith)
    · filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with r hr1 hr0
      simp only [Set.mem_Iio] at hr1
      simp only [Set.mem_Ioi] at hr0
      rw [← integral_log_semicircleU_lt_one hr0.le hr1, ← integral_inv_semicircleU hr0.le hr1,
          ← intervalIntegral.integral_const_mul]
      have hint1 : IntervalIntegrable (fun y => Real.log (semicircleU y)) volume 0 r := by
        apply ContinuousOn.intervalIntegrable
        intro y hy; rw [Set.uIcc_of_le hr0.le] at hy
        exact (continuous_semicircleU.continuousAt.log
          (semicircleU_pos_of_mem_Icc hr1 hy).ne').continuousWithinAt
      have hint2 : IntervalIntegrable (fun y => semicircleU r * (1 / semicircleU y)) volume 0 r := by
        apply ContinuousOn.intervalIntegrable
        intro y hy; rw [Set.uIcc_of_le hr0.le] at hy
        have huy := semicircleU_pos_of_mem_Icc hr1 hy
        exact (continuousAt_const.mul
          (continuousAt_const.div continuous_semicircleU.continuousAt huy.ne')).continuousWithinAt
      rw [← intervalIntegral.integral_add hint1 hint2]
      apply intervalIntegral.integral_mono_on hr0.le
      · apply ContinuousOn.intervalIntegrable
        intro y hy; rw [Set.uIcc_of_le hr0.le] at hy
        have hpos : 0 < semicircleU r + semicircleU y :=
          add_pos (semicircleU_pos_of_mem_Icc hr1 ⟨hr0.le, le_rfl⟩) (semicircleU_pos_of_mem_Icc hr1 hy)
        have hsum : ContinuousAt (fun t => semicircleU r + semicircleU t) y :=
          continuousAt_const.add continuous_semicircleU.continuousAt
        exact (hsum.log (by linarith)).continuousWithinAt
      · exact hint1.add hint2
      · intro y hy
        have huy : 0 < semicircleU y := semicircleU_pos_of_mem_Icc hr1 hy
        have hur : 0 ≤ semicircleU r := Real.sqrt_nonneg _
        have hratio : semicircleU r + semicircleU y = semicircleU y * (1 + semicircleU r / semicircleU y) := by
          field_simp; ring
        rw [hratio, Real.log_mul huy.ne' (by positivity)]
        have hle := Real.log_le_sub_one_of_pos (show 0 < 1 + semicircleU r / semicircleU y by positivity)
        have hmul : semicircleU r * (1 / semicircleU y) = semicircleU r / semicircleU y := by ring
        linarith
  have hF_lim : Tendsto (fun r : ℝ =>
      r ^ 2 * (3 / 2 - Real.log (2 * r)) +
        (r * (∫ y in (0 : ℝ)..r, Real.log (semicircleU r + semicircleU y)) +
          ((Real.arcsin r) ^ 2 - r ^ 2) / 2))
      (nhdsWithin 1 (Set.Iio 1)) (nhds (Real.pi ^ 2 / 8)) := by
    have h1 : Tendsto (fun r : ℝ => r ^ 2 * (3 / 2 - Real.log (2 * r)))
        (nhdsWithin 1 (Set.Iio 1)) (nhds (3 / 2 - Real.log 2)) := by
      have hc : ContinuousAt (fun r : ℝ => r ^ 2 * (3 / 2 - Real.log (2 * r))) 1 :=
        (continuousAt_id.pow 2).mul (continuousAt_const.sub
          ((continuousAt_const.mul continuousAt_id).log (by norm_num)))
      have ht : Tendsto (fun r : ℝ => r ^ 2 * (3 / 2 - Real.log (2 * r)))
          (nhdsWithin 1 (Set.Iio 1)) (nhds ((1 : ℝ) ^ 2 * (3 / 2 - Real.log (2 * 1)))) :=
        hc.continuousWithinAt
      simpa using ht
    have h2 : Tendsto (fun r : ℝ => r * ∫ y in (0 : ℝ)..r, Real.log (semicircleU r + semicircleU y))
        (nhdsWithin 1 (Set.Iio 1)) (nhds (Real.log 2 - 1)) := by
      have hid : Tendsto (fun r : ℝ => r) (nhdsWithin 1 (Set.Iio 1)) (nhds 1) :=
        continuousAt_id.continuousWithinAt
      simpa using hid.mul hmid
    have h3 : Tendsto (fun r : ℝ => ((Real.arcsin r) ^ 2 - r ^ 2) / 2)
        (nhdsWithin 1 (Set.Iio 1)) (nhds (((Real.pi / 2) ^ 2 - 1) / 2)) := by
      have hc : ContinuousAt (fun r : ℝ => ((Real.arcsin r) ^ 2 - r ^ 2) / 2) 1 :=
        ((Real.continuous_arcsin.continuousAt.pow 2).sub (continuousAt_id.pow 2)).div_const 2
      have ht : Tendsto (fun r : ℝ => ((Real.arcsin r) ^ 2 - r ^ 2) / 2)
          (nhdsWithin 1 (Set.Iio 1)) (nhds (((Real.arcsin 1) ^ 2 - (1 : ℝ) ^ 2) / 2)) :=
        hc.continuousWithinAt
      simpa [Real.arcsin_one] using ht
    have hall := h1.add (h2.add h3)
    have hval : (3 / 2 - Real.log 2) + ((Real.log 2 - 1) + ((Real.pi / 2) ^ 2 - 1) / 2) =
        Real.pi ^ 2 / 8 := by ring
    rwa [hval] at hall
  refine hF_lim.congr' ?_
  filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with r hr1 hr0
  simp only [Set.mem_Iio] at hr1
  simp only [Set.mem_Ioi] at hr0
  unfold fixedSpanF
  rw [fixedSpanK_eq hr0.le hr1]

/-- For every strict `β³ < 3π² / (16 V)` (with `V > 0`), there exists a finite window ratio `r ∈ (0, 1)`
such that `(2 V / 3) * β³ < F(r)`. -/
theorem exists_fixedSpan_ratio_lt {V β : ℝ} (hV : 0 < V)
    (hβ : β ^ 3 < 3 * Real.pi ^ 2 / (16 * V)) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ (2 * V / 3) * β ^ 3 < fixedSpanF r := by
  have hlt : (2 * V / 3) * β ^ 3 < Real.pi ^ 2 / 8 := by
    have h1 := mul_lt_mul_of_pos_left hβ (show 0 < 2 * V / 3 by positivity)
    have h2 : (2 * V / 3) * (3 * Real.pi ^ 2 / (16 * V)) = Real.pi ^ 2 / 8 := by
      field_simp; ring
    linarith
  have hev : ∀ᶠ r in nhdsWithin 1 (Set.Iio 1), (2 * V / 3) * β ^ 3 < fixedSpanF r :=
    fixedSpanF_tendsto_pi_sq_div_eight.eventually (Ioi_mem_nhds hlt)
  have hev_all : ∀ᶠ r in nhdsWithin 1 (Set.Iio 1),
      0 < r ∧ r < 1 ∧ (2 * V / 3) * β ^ 3 < fixedSpanF r := by
    filter_upwards [hev, self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with r h1 h2 h3
    exact ⟨h3, h2, h1⟩
  have hne : (nhdsWithin (1 : ℝ) (Set.Iio 1)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Iio]; exact Set.mem_Iic.mpr le_rfl)
  exact hev_all.exists

end OddZetaCount
