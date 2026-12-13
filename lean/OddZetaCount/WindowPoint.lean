import OddZetaCount.WindowChange
import OddZetaCount.GridTail

/-!
# Pointwise bounds on the actual paired sliding probes

The numerator polynomials and the common kernel are not incorporated
in the change of basis. They supply a common multiplier at each point.
-/
noncomputable section
set_option autoImplicit false
namespace OddZetaCount.FixedSpan
open Finset Polynomial

lemma slidingTest_normalized {n : ℕ} (hn : 0 < n) (s i : ℕ) (x : ℝ) :
    slidingTest n s i (((n:ℝ)*x : ℝ) : ℂ) = ((realWindow n s i x / n : ℝ) : ℂ) := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hconst (k : ℕ) : (n:ℂ)^k = ∏ _l ∈ range k, (n:ℂ) := by rw [prod_const, card_range]
  have hnum : (nodeProduct (slidingNode n s) i).eval ((n:ℂ)*(x:ℂ)) =
      (n:ℂ)^i * ((∏ l ∈ range i, (x - prefixNode n s l) : ℝ) : ℂ) := by
    unfold nodeProduct
    change evalRingHom ((n:ℂ)*(x:ℂ)) _ = _
    rw [map_prod, Complex.ofReal_prod, hconst i, ← prod_mul_distrib]
    refine prod_congr rfl fun l _ => ?_
    change (X - C (slidingNode n s l)).eval ((n:ℂ)*(x:ℂ)) = _
    simp only [eval_sub, eval_X, eval_C, slidingNode, prefixNode]
    push_cast
    field_simp
  have hden : (nodeProduct (slidingPole n s) (i+1)).eval ((n:ℂ)*(x:ℂ)) =
      (n:ℂ)^(i+1) * (plainDen n s (i+1) x : ℂ) := by
    unfold nodeProduct plainDen
    change evalRingHom ((n:ℂ)*(x:ℂ)) _ = _
    rw [map_prod, Complex.ofReal_prod, hconst (i+1), ← prod_mul_distrib]
    refine prod_congr rfl fun l _ => ?_
    change (X - C (slidingPole n s l)).eval ((n:ℂ)*(x:ℂ)) = _
    simp only [eval_sub, eval_X, eval_C, slidingPole, positivePole]
    push_cast
    field_simp
    ring
  unfold slidingTest windowFraction realWindow
  rw [Complex.ofReal_mul, Complex.ofReal_natCast, hnum, hden, pow_succ,
    mul_assoc, mul_div_mul_left _ _ (pow_ne_zero _ hn')]
  push_cast
  rw [div_div, mul_comm (n:ℂ)]

theorem windowChange_sliding {n : ℕ} (hn : 0 < n) (s p : ℕ) {τ C X : ℝ}
    (hτ : 0 < τ+1/2) (hC : 0 < C) (hp : ∀ i < p, positivePole n s i < τ+1/2)
    (hX : τ+1/2 ≤ X/n) (i : Fin p) :
    ‖∑ j : Fin p, (windowChange n s p τ C i j : ℂ) *
      ((C:ℂ) * (slidingTest n s j (X:ℂ) + slidingTest n s j (-(X:ℂ))))‖ ≤
      2 * windowD n s τ C i / chebDiag (windowA n s τ) i := by
  have he : (∑ j : Fin p, (windowChange n s p τ C i j : ℂ) *
      ((C:ℂ) * (slidingTest n s j (X:ℂ) + slidingTest n s j (-(X:ℂ))))) =
      ((∑ j : Fin p, windowChange n s p τ C i j *
        (C / n * (realWindow n s j (X/n) + realWindow n s j (-(X/n)))) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine sum_congr rfl fun j _ => ?_
    have hplus := slidingTest_normalized hn s j (X/n)
    have hminus := slidingTest_normalized hn s j (-(X/n))
    have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    rw [mul_div_cancel₀ _ hn'] at hplus
    rw [mul_neg, mul_div_cancel₀ _ hn', Complex.ofReal_neg] at hminus
    rw [hplus, hminus]
    push_cast
    ring
  rw [he, Complex.norm_real, Real.norm_eq_abs]
  exact windowChange_row hn s p hτ hC hp hX i


lemma positivePole_band {n s H : ℕ} {τ : ℝ} (hn : 0 < n) (hs : 0 < s)
    (hH : (H:ℝ) < τ*n) : ∀ l < H*s, positivePole n s l < τ+1/2 := by
  intro l hl
  have h : ((l/s : ℕ) : ℝ) + 1 ≤ H := by
    exact_mod_cast ((Nat.div_lt_iff_lt_mul hs).mpr hl : l/s + 1 ≤ H)
  have h' := (div_lt_iff₀ (by positivity : 0 < (n:ℝ))).mpr (h.trans_lt hH)
  unfold positivePole
  linarith

lemma gridPoint_band {n L : ℕ} {τ : ℝ} (hn : 0 < n) (hL : τ*n ≤ (L:ℝ))
    {θ : ℚ} (hθ : 0 < θ) (ν : ℕ) : τ+1/2 ≤ gridPoint n θ (ν+L)/n := by
  rw [le_div_iff₀ (by positivity : 0 < (n:ℝ))]
  unfold gridPoint
  push_cast
  have ht : 0 < (θ:ℝ) := by exact_mod_cast hθ
  linarith [Nat.cast_nonneg (α := ℝ) ν]

lemma window_chebDiag_pos {n s p : ℕ} {τ : ℝ}
    (hp : ∀ i < p, positivePole n s i < τ+1/2) (i : Fin p) :
    0 < chebDiag (windowA n s τ) i :=
  chebDiag_pos _ _ (fun l hl => (windowA_lt_one n s (hp l (hl.trans_lt i.isLt))).2)

private lemma realWindowTerm_sliding {n s : ℕ} (hn : Even n) (hs : Odd s)
    (i : ℕ) (P : ℚ[X]) (θ : ℚ) (hθ : 0 < θ ∧ θ < 1) (ν : ℕ) :
    (realWindowTerm n s (i/s) (i%s) P θ ν : ℂ) =
      ((n : ℂ)+1)^s * gridWeight n s P θ ν *
        (slidingTest n s i (gridPoint n θ ν) + slidingTest n s i (-(gridPoint n θ ν : ℂ))) := by
  let t := (ν : ℝ) + θ
  have ht : 0 < (θ : ℝ) := by exact_mod_cast hθ.1
  have ht' : (θ : ℝ) < 1 := by exact_mod_cast hθ.2
  have hpos (l : ℕ) : t + l ≠ 0 := by unfold t; positivity
  have hneg (l : ℕ) : -t - n + l ≠ 0 := by
    unfold t
    by_cases h : l ≤ ν+n
    · have hl : (l : ℝ) ≤ (ν : ℝ)+n := by exact_mod_cast h
      linarith
    · have hl : (ν : ℝ)+n+1 ≤ l := by exact_mod_cast (show ν+n+1 ≤ l by omega)
      linarith
  have hk : commonKernel n s (-t-n) = -commonKernel n s t := by
    have h := centeredKernel_neg hn hs (t + n/2)
    unfold centeredKernel at h
    rwa [show -(t + n/2) - n/2 = -t-n by ring, add_sub_cancel_right] at h
  have hs' : 0 < s := by obtain ⟨m,hm⟩ := hs; omega
  have ha : i%s < s := Nat.mod_lt i hs'
  have hp := slidingTest_kernel n s (i/s) (i%s) ha t hpos
  have hm := slidingTest_kernel n s (i/s) (i%s) ha (-t-n) hneg
  rw [hk, Complex.ofReal_neg, Complex.ofReal_sub, Complex.ofReal_neg, Complex.ofReal_natCast,
    show -(t : ℂ) - n + (n : ℂ)/2 = -(t + (n : ℂ)/2) by ring] at hm
  have hx : (gridPoint n θ ν : ℂ) = (t : ℂ) + (n : ℂ)/2 := by
    unfold gridPoint t
    push_cast
    rfl
  have hi : i/s*s + i%s = i := by rw [Nat.mul_comm, Nat.div_add_mod]
  rw [hi] at hp hm
  unfold realWindowTerm gridWeight
  simp only [Complex.ofReal_mul, Complex.ofReal_sub]
  rw [hx, ← hp, ← hm]
  unfold t
  ring

theorem windowChange_realWindowTerm {n s : ℕ} (hn : Even n) (hn' : 0 < n) (hs : Odd s)
    (p : ℕ) {τ A : ℝ} (hτ : 0 < τ+1/2) (hA : 0 < A)
    (hp : ∀ i < p, positivePole n s i < τ+1/2) (i : Fin p)
    (P : ℚ[X]) (θ : ℚ) (hθ : 0 < θ ∧ θ < 1) (ν : ℕ)
    (hx : τ+1/2 ≤ gridPoint n θ ν / n) :
    |∑ j : Fin p, windowChange n s p τ (A * ((n:ℝ)+1)^s) i j *
      (A * realWindowTerm n s (j.val/s) (j.val%s) P θ ν)| ≤
    |(P.map (algebraMap ℚ ℝ)).eval (gridPoint n θ ν) * commonKernel n s ((ν:ℝ) + θ)| *
      (2 * windowD n s τ (A * ((n:ℝ)+1)^s) i / chebDiag (windowA n s τ) i) := by
  have hg : |(P.map (algebraMap ℚ ℝ)).eval (gridPoint n θ ν) * commonKernel n s ((ν:ℝ) + θ)| =
      ‖gridWeight n s P θ ν‖ := by
    rw [gridWeight, Complex.norm_real, Real.norm_eq_abs, mul_comm]
  rw [hg, ← Real.norm_eq_abs, ← Complex.norm_real]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (windowChange_sliding hn' s p hτ (by positivity) hp hx i) (norm_nonneg _))
  rw [← norm_mul, mul_sum, Complex.ofReal_sum]
  refine le_of_eq (congrArg norm (sum_congr rfl fun j _ => ?_))
  rw [Complex.ofReal_mul, Complex.ofReal_mul, realWindowTerm_sliding hn hs _ P θ hθ ν]
  push_cast
  ring

end OddZetaCount.FixedSpan
