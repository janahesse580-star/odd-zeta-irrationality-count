import OddZetaCount.GridProbe

/-!
# Removing the finite initial segment

The equations are imposed at every integer translate of a reduced
phase in the band. This permits the estimator to start at t ≥ L.
The identity below is exact after grouping by phase.
-/

noncomputable section
set_option autoImplicit false
namespace OddZetaCount.FixedSpan
open Polynomial

variable {n s H j a L : ℕ}

def realWindowTerm (n s j a : ℕ) (p : ℚ[X]) (θ : ℚ) (ν : ℕ) : ℝ :=
  let t := (ν : ℝ) + θ
  (p.map (algebraMap ℚ ℝ)).eval (gridPoint n θ ν) *
    (slidingWindowKernel n s (j+1) (a+1) t -
      slidingWindowKernel n s (j+1) (a+1) (-t-n))

def realWindowTail (B : Finset ℕ) (P : ℕ → ℚ[X]) (n s j a L : ℕ) : ℝ :=
  ∑ b ∈ B, ∑ θ ∈ fullOrbit b, ∑' ν : ℕ, realWindowTerm n s j a (P b) θ (ν+L)

lemma ProbeNumerators.factorialTerm_real (w : ProbeNumerators n s H)
    (j a b : ℕ) (θ : ℚ) (ν : ℕ) :
    w.factorialTerm j a b θ ν = (realWindowTerm n s j a (w.P b) θ ν : ℂ) := by
  simp only [factorialTerm, realWindowTerm, Complex.ofReal_mul, Complex.ofReal_sub]

lemma ProbeNumerators.summable_realWindowTerm (w : ProbeNumerators n s H) (hn : Even n)
    (hs : Odd s) (j : ℕ) (ha : a < s) {b : ℕ} (hb : b ∈ w.B)
    {θ : ℚ} (hθ : θ ∈ w.Θ b) :
    Summable (realWindowTerm n s j a (w.P b) θ) := by
  have h := w.summable_factorialTerm hn hs j a ha hb hθ
  have he : w.factorialTerm j a b θ =
      fun ν => (realWindowTerm n s j a (w.P b) θ ν : ℂ) :=
    funext (w.factorialTerm_real j a b θ)
  rw [he] at h
  exact Complex.summable_ofReal.mp h

private lemma realWindow_boundary (w : ProbeNumerators n s H)
    (hB : ∀ b ∈ w.B, 2 ≤ b) (hn : Even n) (hr : halfRoots w.B w.P n L)
    (j a : ℕ) :
    ∑ b ∈ w.B, ∑ θ ∈ fullOrbit b, ∑ ν ∈ Finset.range L,
      realWindowTerm n s j a (w.P b) θ ν = 0 := by
  rw [sum_by_orbit]
  refine Finset.sum_eq_zero fun θ hθ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun ν hν => ?_
  unfold realWindowTerm
  rw [← Finset.sum_mul]
  have hν' := Finset.mem_range.mp hν
  have hz := hr.band hB hn w.evenP θ hθ ν (by omega) (by omega)
  rw [aggregatePoly, eval_finsetSum] at hz
  have hz' := congrArg (fun q : ℚ => (q : ℝ)) hz
  rw [Rat.cast_sum, Rat.cast_zero] at hz'
  have hv (p : ℚ[X]) : (p.map (algebraMap ℚ ℝ)).eval (gridPoint n θ ν) =
      ((p.eval (((ν : ℤ) : ℚ)+θ+(n : ℚ)/2) : ℚ) : ℝ) := by
    have h := Polynomial.eval_map_apply (p := p) (algebraMap ℚ ℝ)
      (((ν : ℤ) : ℚ)+θ+(n : ℚ)/2)
    simp only [eq_ratCast] at h
    unfold gridPoint
    push_cast at h ⊢
    exact h
  simp_rw [hv]
  rw [hz', zero_mul]

theorem ProbeNumerators.rowValue_tail (w : ProbeNumerators n s H)
    (hgrid : w.Θ = fullOrbit) (hB : ∀ b ∈ w.B, 2 ≤ b)
    (hn : Even n) (hs : Odd s) (hr : halfRoots w.B w.P n L) (j : ℕ) (ha : a < s) :
    w.rowValue j a = (realWindowTail w.B w.P n s j a L : ℂ) := by
  have hhead := realWindow_boundary w hB hn hr j a
  unfold rowValue realWindowTail
  rw [hgrid]
  conv_rhs => rw [← zero_add (∑ b ∈ w.B, _), ← hhead]
  simp only [← Finset.sum_add_distrib, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun b hb => Finset.sum_congr rfl fun θ ht => ?_
  have hsum := w.summable_realWindowTerm hn hs j ha hb (θ := θ) (by rwa [hgrid])
  rw [hsum.sum_add_tsum_nat_add L, Complex.ofReal_tsum]
  exact tsum_congr (w.factorialTerm_real _ _ _ _)

end OddZetaCount.FixedSpan

#print axioms OddZetaCount.FixedSpan.ProbeNumerators.rowValue_tail
