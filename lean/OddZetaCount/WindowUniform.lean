import OddZetaCount.WindowPoint

/-!
# Uniform costs for the full unitriangular change of basis

A single positive floor on the semicircle parameters controls both
the change of rows and the negative cut-off on the row exponents.
-/

noncomputable section
set_option autoImplicit false
namespace OddZetaCount.FixedSpan
open Finset Matrix Real

private lemma chebChange_above (a D : ℕ → ℝ) {p : ℕ} {i k : Fin p} (h : i < k) :
    chebChange a D p i k = 0 := chebChange_lower _ _ _ h

private lemma pairChange_above (n s : ℕ) {p : ℕ} {i k : Fin p} (h : i < k) :
    pairChange n s p i k = 0 := pairChange_lower _ _ _ h

theorem windowChange_lower (n s p : ℕ) (τ C : ℝ) :
    (windowChange n s p τ C).IsLowerTriangular := by
  intro i j h
  change i < j at h
  unfold windowChange
  rw [Matrix.mul_apply]
  refine sum_eq_zero fun k _ => ?_
  rcases lt_or_ge i k with h' | h'
  · rw [chebChange_above _ _ h', zero_mul]
  · rw [pairChange_above _ _ (h'.trans_lt h), mul_zero]

theorem windowChange_diag {n : ℕ} (hn : 0 < n) (s p : ℕ) {τ C : ℝ}
    (hτ : 0 < τ+1/2) (hC : 0 < C) (hp : ∀ l < p, positivePole n s l < τ+1/2)
    (i : Fin p) : windowChange n s p τ C i i = 1 := by
  unfold windowChange
  rw [Matrix.mul_apply, sum_eq_single_of_mem i (mem_univ _)]
  · rw [pairChange_diag, mul_one]
    exact chebChange_diag _ _ i (fun l hl => (windowA_lt_one _ _ (hp l (hl.trans_lt i.isLt))).2)
      (windowD_pos hn s hτ hC i).ne'
  · intro k _ hk
    rcases lt_or_gt_of_ne hk with h | h
    · rw [pairChange_above _ _ h, mul_zero]
    · rw [chebChange_above _ _ h, zero_mul]

def windowGrowth (τ v : ℝ) : ℝ :=
  Real.log (128 * (2*(τ+1/2))^2 / v^2)

lemma positivePole_of_floor {n s p : ℕ} {τ v : ℝ}
    (hτ : 1 ≤ τ) (hv : 0 < v) (hu : ∀ j < p, v ≤ poleU (windowA n s τ j))
    (i : ℕ) (hi : i < p) : positivePole n s i < τ+1/2 := by
  have hT : 0 < τ+1/2 := by linarith
  have ha : 0 < 1 - (positivePole n s i / (τ+1/2))^2 :=
    Real.sqrt_pos.mp (hv.trans_le (hu i hi))
  apply (div_lt_one hT).mp
  nlinarith [sq_nonneg (positivePole n s i / (τ+1/2) - 1)]

private lemma growth_base {τ v : ℝ} (hv : 0 < v) (hv' : v ≤ 1) :
    4 * (τ+1/2)^2 ≤ 128 * (2*(τ+1/2))^2 / v^2 := by
  have h1 : v^2 ≤ 1 := pow_le_one₀ hv.le hv'
  rw [le_div_iff₀ (pow_pos hv 2)]
  refine le_trans (mul_le_of_le_one_right (by positivity) h1) ?_
  nlinarith [sq_nonneg (τ+1/2)]

lemma windowGrowth_nonneg {τ v : ℝ} (hτ : 1 ≤ τ) (hv : 0 < v) (hv' : v ≤ 1) :
    0 ≤ windowGrowth τ v := by
  refine Real.log_nonneg (le_trans ?_ (growth_base hv hv'))
  have h : 1 ≤ (τ+1/2)^2 := one_le_pow₀ (by linarith)
  linarith

theorem windowChange_uniform {n s p : ℕ} {τ v C : ℝ}
    (hn : 0 < n) (hτ : 1 ≤ τ) (hC : 0 < C) (hv : 0 < v) (hv' : v ≤ 1)
    (hu : ∀ j < p, v ≤ poleU (windowA n s τ j)) (i j : Fin p) :
    |windowChange n s p τ C i j| ≤ exp ((p:ℝ) * windowGrowth τ v) :=
  windowChange_bound hn s p (by linarith) hC (positivePole_of_floor hτ hv hu) hv hv' hu i j

lemma pairScale_one_le (n s i : ℕ) : 1 ≤ pairScale n s i := by
  unfold pairScale
  exact one_le_mul_of_one_le_of_one_le
    (one_le_prod₀ fun l hl => positivePole_sep n s (mem_range.mp hl).le)
    (one_le_prod₀ fun l _ => positivePole_add n s i l)

lemma chebDiag_upper {n s p : ℕ} {τ : ℝ}
    (hp : ∀ l < p, positivePole n s l < τ+1/2) (i : Fin p) :
    chebDiag (windowA n s τ) i ≤ 4^p := by
  have hu (l : ℕ) (hl : l < p) : 0 < poleU (windowA n s τ l) ∧ poleU (windowA n s τ l) < 1 :=
    let h := windowA_lt_one n s (hp l hl)
    ⟨poleU_pos h.2, poleU_lt_one h.1⟩
  unfold chebDiag
  refine (div_le_self (prod_nonneg fun _ _ => sq_nonneg _) (by norm_num)).trans ?_
  calc
    _ ≤ ∏ _l ∈ range (i.val+1), (4:ℝ) := by
      refine prod_le_prod₀ (fun _ _ => sq_nonneg _) fun l hl => ?_
      obtain ⟨hi,hi'⟩ := hu i i.isLt
      obtain ⟨hj,hj'⟩ := hu l (lt_of_lt_of_le (mem_range.mp hl) i.isLt)
      rw [show (4:ℝ) = 2^2 by norm_num]
      exact pow_le_pow_left₀ (add_pos hi hj).le (by linarith) _
    _ ≤ _ := by
      rw [prod_const, card_range]
      exact pow_le_pow_right₀ (by norm_num) i.isLt

/-- The bound is stated for arbitrary positive C and K. The extra
logarithmic terms cancel automatically when C ≥ n and K ≥ 1. -/
theorem windowChange_log_lower {n s p : ℕ} {τ v C K : ℝ}
    (hn : 0 < n) (hτ : 1 ≤ τ) (hC : 0 < C) (hK : 1 ≤ K)
    (hv : 0 < v) (hv' : v ≤ 1) (hu : ∀ j < p, v ≤ poleU (windowA n s τ j))
    (i : Fin p) :
    -((p:ℝ) * windowGrowth τ v) + log (C/n) ≤
      log K + log (windowD n s τ C i) - log (chebDiag (windowA n s τ) i) := by
  have hT : 1 ≤ τ+1/2 := by linarith
  have hT' := zero_lt_one.trans_le hT
  have hbase : 0 < 128 * (2*(τ+1/2))^2 / v^2 := by positivity
  have hp := positivePole_of_floor hτ hv hu
  have hp' := pairScale_one_le n s i
  have ht : (τ+1/2)^(2*(i.val+1)) ≤ ((τ+1/2)^2)^p := by
    rw [pow_mul]
    exact pow_le_pow_right₀ (one_le_pow₀ hT) i.isLt
  have hm : chebDiag (windowA n s τ) i * (τ+1/2)^(2*(i.val+1)) ≤
      (128 * (2*(τ+1/2))^2 / v^2)^p := by
    refine (mul_le_mul (chebDiag_upper hp i) ht (by positivity) (by positivity)).trans ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (growth_base hv hv') p
  have hd := window_chebDiag_pos hp i
  have hs := pairScale_pos n s i
  have hg := log_le_log (by positivity) hm
  rw [Real.log_mul hd.ne' (by positivity), Real.log_pow _ p] at hg
  rw [windowD_pairScale, Real.log_div (show C/n * pairScale n s i ≠ 0 by positivity) (by positivity),
    Real.log_mul (by positivity) hs.ne']
  unfold windowGrowth
  linarith only [hg, Real.log_nonneg hK, Real.log_nonneg hp']

theorem windowChange_budget {n s p : ℕ} {τ v C K : ℝ}
    (hn : 0 < n) (hτ : 1 ≤ τ) (hC : (n:ℝ) ≤ C) (hK : 1 ≤ K)
    (hv : 0 < v) (hv' : v ≤ 1) (hu : ∀ j < p, v ≤ poleU (windowA n s τ j)) :
    |(windowChange n s p τ C).det| = 1 ∧
    (∀ i j, |windowChange n s p τ C i j| ≤ exp ((p:ℝ) * windowGrowth τ v)) ∧
    (∀ i : Fin p, -((p:ℝ) * windowGrowth τ v) ≤
      log K + log (windowD n s τ C i) - log (chebDiag (windowA n s τ) i)) := by
  have hn' : 0 < (n:ℝ) := by positivity
  have hc := hn'.trans_le hC
  refine ⟨?_, windowChange_uniform hn hτ hc hv hv' hu, fun i => ?_⟩
  · rw [windowChange_det hn _ _ (by linarith) hc (positivePole_of_floor hτ hv hu), abs_one]
  · exact (le_add_of_nonneg_right (Real.log_nonneg ((one_le_div hn').mpr hC))).trans
      (windowChange_log_lower hn hτ hc hK hv hv' hu i)

end OddZetaCount.FixedSpan

#print axioms OddZetaCount.FixedSpan.windowChange_realWindowTerm
#print axioms OddZetaCount.FixedSpan.windowChange_budget
