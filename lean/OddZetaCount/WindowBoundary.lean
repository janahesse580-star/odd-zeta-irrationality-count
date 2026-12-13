import OddZetaCount.WindowNumerator
import OddZetaCount.OddSpanClear
import OddZetaCount.SlidingSummable

/-!
# Return the two factorial windows to one common orbit

The front translation omits j initial terms. The reflected translation
contributes j+1 extra terms. Their aggregate at each phase vanishes by
the finite root equations. No limit is used to discard these terms.
-/

noncomputable section
set_option autoImplicit false
namespace OddZetaCount.FixedSpan
open Polynomial

variable {n s H j a : ℕ}

lemma commonKernel_neg_oddSpan {m : ℕ} (hm : Odd m) (s : ℕ) (x : ℝ) :
    commonKernel m s (-(m : ℝ) - x) = commonKernel m s x := by
  unfold commonKernel risingFac
  rw [← Finset.prod_range_reflect]
  have hterm : ∀ k ∈ Finset.range (m+1),
      (-(m : ℝ) - x + ((m+1-1-k : ℕ) : ℝ)) = -(x + k) := by
    intro k hk
    rw [Nat.add_sub_cancel, Nat.cast_sub (Nat.le_of_lt_succ (Finset.mem_range.mp hk))]
    ring
  have he : Even (m+1) := by
    obtain ⟨l, rfl⟩ := hm
    exact ⟨l+1, by omega⟩
  rw [Finset.prod_congr rfl hterm, Finset.prod_neg, Finset.card_range, he.neg_one_pow, one_mul]

lemma frontNum_kernel (n s j a : ℕ) (p : ℚ[X]) (t : ℝ) :
    orbitTerm (n+1) s (frontNum n s j a p) (t+j) =
    (p.map (algebraMap ℚ ℝ)).eval (t + n/2) * slidingWindowKernel n s (j+1) (a+1) t := by
  unfold orbitTerm frontNum slidingWindowKernel
  simp only [LinearMap.coe_mk, AddHom.coe_mk, Polynomial.map_mul, Polynomial.map_comp,
    Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, eq_ratCast,
    eval_comp, eval_mul, eval_pow, eval_add, eval_X, eval_C, Nat.add_sub_cancel]
  push_cast
  ring_nf

lemma backNum_kernel (hn : Even n) (s j a : ℕ) {p : ℚ[X]} (hp : p.comp (-X) = p)
    (t : ℝ) :
    orbitTerm (n+1) s (backNum n s j a p) (t-(↑(j+1) : ℝ)) =
    (p.map (algebraMap ℚ ℝ)).eval (t + n/2) *
      slidingWindowKernel n s (j+1) (a+1) (-t-n) := by
  have ho : Odd (n+1) := by
    obtain ⟨l, rfl⟩ := hn
    exact ⟨l, by omega⟩
  have he (x : ℝ) :
      orbitTerm (n+1) s (backNum n s j a p) x =
      orbitTerm (n+1) s (frontNum n s j a p) (-((n+1 : ℕ) : ℝ)-x) := by
    unfold orbitTerm
    rw [commonKernel_neg_oddSpan ho, backNum_eq, Polynomial.map_comp, eval_comp,
      Polynomial.map_sub, Polynomial.map_C, Polynomial.map_X, eval_sub, eval_C, eval_X,
      eq_ratCast, Rat.cast_neg, Rat.cast_natCast]
  have hsym : (p.map (algebraMap ℚ ℝ)).comp (-X) = p.map (algebraMap ℚ ℝ) := by
    simpa only [Polynomial.map_comp, Polynomial.map_neg, Polynomial.map_X] using
      congrArg (Polynomial.map (algebraMap ℚ ℝ)) hp
  rw [he, show -((n+1 : ℕ) : ℝ)-(t-(↑(j+1) : ℝ)) = -t-n+j by push_cast; ring,
    frontNum_kernel, show -t-n+(n : ℝ)/2 = -(t+n/2) by ring]
  have hv : (p.map (algebraMap ℚ ℝ)).eval (-(t+n/2)) =
      (p.map (algebraMap ℚ ℝ)).eval (t+n/2) := by
    simpa using congrArg (eval (t+n/2)) hsym
  rw [hv]

def ProbeNumerators.bandRoots (w : ProbeNumerators n s H) : Prop :=
  ∀ θ ∈ w.B.biUnion w.Θ, ∀ z : ℤ, -(n : ℤ)-H ≤ z → z < H →
    (aggregatePoly w.B w.Θ w.P θ).eval ((z : ℚ) + θ + (n : ℚ)/2) = 0

lemma ProbeNumerators.aggregate_even (w : ProbeNumerators n s H) (θ : ℚ) :
    (aggregatePoly w.B w.Θ w.P θ).comp (-X) = aggregatePoly w.B w.Θ w.P θ := by
  unfold aggregatePoly
  rw [Polynomial.sum_comp]
  exact Finset.sum_congr rfl fun b hb => w.evenP b (Finset.mem_filter.mp hb).1

lemma ProbeNumerators.signedNum_roots (w : ProbeNumerators n s H) (hr : w.bandRoots)
    (hj : j < H) (a : ℕ) (θ : ℚ) (hθ : θ ∈ w.B.biUnion w.Θ)
    (k : ℕ) (hk : k ∈ Finset.Icc 1 (n+1)) :
    (aggregatePoly w.B w.Θ (fun b => signedNum n s j a (w.P b)) θ).eval (-(k : ℚ)+θ) = 0 := by
  have he : aggregatePoly w.B w.Θ (fun b => signedNum n s j a (w.P b)) θ =
      signedNum n s j a (aggregatePoly w.B w.Θ w.P θ) := by
    rw [aggregatePoly, aggregatePoly, map_sum]
  have hk' := Finset.mem_Icc.mp hk
  rw [he, signedNum_eq, eval_sub, frontNum_eval, backNum_eval _ _ _ _ (w.aggregate_even θ)]
  rw [show -(k : ℚ)+θ+(n/2-(j : ℚ)) =
      (((-(k : ℤ)-j : ℤ) : ℚ) + θ + (n : ℚ)/2) by push_cast; ring,
    show -(k : ℚ)+θ+(n/2+(j : ℚ)+1) =
      ((((j : ℤ)+1-k : ℤ) : ℚ) + θ + (n : ℚ)/2) by push_cast; ring,
    hr θ hθ (-(k : ℤ)-j) (by omega) (by omega),
    hr θ hθ ((j : ℤ)+1-k) (by omega) (by omega)]
  ring

/-- The sum of one finite boundary segment vanishes, even when an orbit
belongs to more than one grid. -/
private lemma boundary_zero (w : ProbeNumerators n s H) (M : ℚ[X] →ₗ[ℚ] ℚ[X])
    (u : ℕ) (x : ℚ → ℕ → ℚ)
    (hx : ∀ θ ∈ w.B.biUnion w.Θ, ∀ ν ∈ Finset.range u,
      (M (aggregatePoly w.B w.Θ w.P θ)).eval (x θ ν) = 0) :
    ∑ b ∈ w.B, ∑ θ ∈ w.Θ b, ∑ ν ∈ Finset.range u,
      orbitTerm (n+1) s (M (w.P b)) (x θ ν : ℝ) = 0 := by
  rw [sum_by_orbit]
  refine Finset.sum_eq_zero fun θ hθ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun ν hν => ?_
  unfold orbitTerm
  rw [← Finset.mul_sum]
  have he := hx θ hθ ν hν
  rw [aggregatePoly, map_sum, Polynomial.eval_finsetSum] at he
  have he' := congrArg (fun q : ℚ => (q : ℝ)) he
  rw [Rat.cast_sum, Rat.cast_zero] at he'
  have hv (p : ℚ[X]) (z : ℚ) :
      (p.map (algebraMap ℚ ℝ)).eval (z : ℝ) = ((p.eval z : ℚ) : ℝ) := by
    simpa only [eq_ratCast] using (Polynomial.eval_map_apply (p := p) (algebraMap ℚ ℝ) z)
  simp_rw [hv]
  rw [he', mul_zero]

lemma ProbeNumerators.front_boundary (w : ProbeNumerators n s H) (hr : w.bandRoots)
    (hj : j < H) (a : ℕ) :
    ∑ b ∈ w.B, ∑ θ ∈ w.Θ b, ∑ ν ∈ Finset.range j,
      orbitTerm (n+1) s (frontNum n s j a (w.P b)) ((ν : ℝ) + θ) = 0 := by
  have hb := boundary_zero w (frontNum n s j a) j (fun θ ν => (ν : ℚ) + θ)
  simp only [Rat.cast_add, Rat.cast_natCast] at hb
  refine hb (fun θ hθ ν hν => ?_)
  have hν' := Finset.mem_range.mp hν
  rw [frontNum_eval, show (ν : ℚ) + θ + ((n : ℚ)/2 - j) =
      (((ν : ℤ)-j : ℤ) : ℚ) + θ + (n : ℚ)/2 by push_cast; ring,
    hr θ hθ ((ν : ℤ)-j) (by omega) (by omega), zero_mul, zero_mul]

lemma ProbeNumerators.back_boundary (w : ProbeNumerators n s H) (hr : w.bandRoots)
    (hj : j < H) (a : ℕ) :
    ∑ b ∈ w.B, ∑ θ ∈ w.Θ b, ∑ ν ∈ Finset.range (j+1),
      orbitTerm (n+1) s (backNum n s j a (w.P b)) ((ν : ℝ) + θ - (↑(j+1) : ℝ)) = 0 := by
  have hb := boundary_zero w (backNum n s j a) (j+1)
    (fun θ ν => (ν : ℚ) + θ - (↑(j+1) : ℚ))
  simp only [Rat.cast_add, Rat.cast_sub, Rat.cast_natCast] at hb
  refine hb (fun θ hθ ν hν => ?_)
  have hν' := Finset.mem_range.mp hν
  rw [backNum_eval _ _ _ _ (w.aggregate_even θ),
    show (ν : ℚ) + θ - (↑(j+1) : ℚ) + ((n : ℚ)/2 + j + 1) =
      ((ν : ℤ) : ℚ) + θ + (n : ℚ)/2 by push_cast; ring,
    hr θ hθ ν (by omega) (by omega), zero_mul, zero_mul]

end OddZetaCount.FixedSpan

#print axioms OddZetaCount.FixedSpan.ProbeNumerators.signedNum_roots
#print axioms OddZetaCount.FixedSpan.ProbeNumerators.back_boundary
#print axioms OddZetaCount.FixedSpan.ProbeNumerators.front_boundary
