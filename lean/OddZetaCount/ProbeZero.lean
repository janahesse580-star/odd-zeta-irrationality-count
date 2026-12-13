import OddZetaCount.Nonvanishing
import Mathlib.Tactic

/-!
# Finite-order zero forcing for a nonzero polynomial combination of shifts

At s-fold probe zeros, take limits along the imaginary direction. This
avoids evaluating a Cauchy series at a pole. The resulting linear factors
divide the *same* nonzero polynomial, so comparison on the imaginary
axis counts all zeros with multiplicity.
-/

noncomputable section
set_option autoImplicit false
namespace OddZetaCount.FixedSpan
open Polynomial Filter Topology

/-- Vanishing of the first s Taylor coefficients, tested by vertical limits. -/
def verticalZero (F : ℂ → ℂ) (a : ℝ) (s : ℕ) : Prop :=
  ∀ d < s, Tendsto (fun y : ℝ => F (a + Complex.I * y) / (Complex.I * y) ^ d)
    (𝓝[>] 0) (𝓝 0)

lemma verticalZero_dvd {P : ℂ[X]} {a : ℝ} {s : ℕ}
    (h : verticalZero (fun z => P.eval z) a s) :
    (X - C (a : ℂ)) ^ s ∣ P := by
  induction s generalizing P with
  | zero => simp
  | succ s ih =>
    have h0 : P.eval (a : ℂ) = 0 := by
      have ht : Tendsto (fun y : ℝ => P.eval (a + Complex.I * y)) (𝓝[>] 0) (𝓝 0) := by
        simpa using h 0 (Nat.zero_lt_succ _)
      have hc : Continuous (fun y : ℝ => P.eval (a + Complex.I * y)) :=
        P.continuous.comp (continuous_const.add (continuous_const.mul Complex.continuous_ofReal))
      have ht' : Tendsto (fun y : ℝ => P.eval (a + Complex.I * y))
          (𝓝[>] 0) (𝓝 (P.eval (a : ℂ))) := by
        simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      exact tendsto_nhds_unique ht' ht
    obtain ⟨Q, he⟩ := (Polynomial.dvd_iff_isRoot.mpr h0 : X - C (a : ℂ) ∣ P)
    rw [he, pow_succ']
    refine mul_dvd_mul_left _ (ih ?_)
    intro d hd
    refine (h (d+1) (Nat.succ_lt_succ hd)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hy' : (0 : ℝ) < y := hy
    have hiy : Complex.I * (y : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (by exact_mod_cast hy'.ne')
    rw [he, eval_mul, eval_sub, eval_X, eval_C, add_sub_cancel_left, pow_succ']
    exact mul_div_mul_left _ _ hiy

lemma verticalZero_shift {k s : ℕ} {F : ℂ → ℂ} {P : ℂ[X]} {a : ℝ}
    (M : Fin (k+1) → ℂ[X])
    (he : ∀ z : ℂ, z.im ≠ 0 →
      (∑ j : Fin (k+1), (M j).eval z * F (z + j.val)) = P.eval z)
    (hv : ∀ j : Fin (k+1), verticalZero F (a + j.val) s) :
    verticalZero (fun z => P.eval z) a s := by
  intro d hd
  have ht (j : Fin (k+1)) : Tendsto (fun y : ℝ =>
      ((M j).eval (a + Complex.I * y) * F ((a + Complex.I * y) + j.val)) /
        (Complex.I * y) ^ d) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun y : ℝ => (M j).eval (a + Complex.I * y)) :=
      (M j).continuous.comp (continuous_const.add (continuous_const.mul Complex.continuous_ofReal))
    have hm := ((hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))).mul (hv j d hd)
    rw [mul_zero] at hm
    refine hm.congr (fun y => ?_)
    push_cast
    rw [add_right_comm (a : ℂ) (j.val : ℂ), mul_div_assoc]
  have hsum := tendsto_finsetSum Finset.univ (fun j _ => ht j)
  rw [Finset.sum_const_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hy' : (0 : ℝ) < y := hy
  have him : ((a : ℂ) + Complex.I * y).im ≠ 0 := by simpa using hy'.ne'
  rw [← he _ him, Finset.sum_div]

lemma verticalZero_product_dvd {P : ℂ[X]} (A : Finset ℝ) (s : ℕ)
    (hv : ∀ a ∈ A, verticalZero (fun z => P.eval z) a s) :
    (∏ a ∈ A, (X - C (a : ℂ)) ^ s) ∣ P := by
  classical
  apply Finset.prod_dvd_of_coprime
  · intro x _ y _ hxy
    have hne : (y : ℂ) - x ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast Ne.symm hxy)
    have hc : IsCoprime (X - C (x : ℂ)) (X - C (y : ℂ)) := by
      refine ⟨C (1 / ((y : ℂ) - x)), -C (1 / ((y : ℂ) - x)), ?_⟩
      rw [neg_mul, ← sub_eq_add_neg, ← mul_sub, sub_sub_sub_cancel_left,
        ← C_sub, ← C_mul, one_div_mul_cancel hne, map_one]
    exact hc.pow
  · exact fun a ha => verticalZero_dvd (hv a ha)

private lemma poly_growth {d : ℕ} (M : ℂ[X]) (hM : M.natDegree ≤ d)
    {y : ℝ} (hy : 1 ≤ y) :
    ‖M.eval (Complex.I * (y : ℂ))‖ ≤
      (∑ i ∈ Finset.range (d+1), ‖M.coeff i‖) * y ^ d := by
  have hz : ‖Complex.I * (y : ℂ)‖ = y := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hM), Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [norm_mul, norm_pow, hz]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hy
    (Nat.le_of_lt_succ (Finset.mem_range.mp hi))) (norm_nonneg _)

private lemma vertical_product_growth (A : Finset ℝ) (s : ℕ) {y : ℝ} (hy : 1 ≤ y) :
    y ^ (s * A.card) ≤
      ‖(∏ a ∈ A, (X - C (a : ℂ)) ^ s : ℂ[X]).eval (Complex.I * (y : ℂ))‖ := by
  have h1 (a : ℝ) : y ≤ ‖Complex.I * (y : ℂ) - a‖ := by
    have h := Complex.abs_im_le_norm (Complex.I * (y : ℂ) - a)
    simp only [Complex.sub_im, Complex.I_mul_im, Complex.ofReal_re, Complex.ofReal_im,
      sub_zero] at h
    exact (le_abs_self _).trans h
  let z := Complex.I * (y : ℂ)
  have hp : (∏ a ∈ A, (X - C (a : ℂ)) ^ s : ℂ[X]).eval z =
      ∏ a ∈ A, ((X - C (a : ℂ)) ^ s : ℂ[X]).eval z :=
    map_prod (Polynomial.evalRingHom z) (fun a : ℝ => (X - C (a : ℂ)) ^ s) A
  rw [pow_mul, ← Finset.prod_const, hp, norm_prod]
  refine Finset.prod_le_prod₀ (fun a _ => by positivity) ?_
  intro a _
  rw [eval_pow, eval_sub, eval_X, eval_C, norm_pow]
  exact pow_le_pow_left₀ (by linarith) (h1 a) _

/-- A nonzero polynomial combination of k+1 shifts rules out too many
simultaneous s-fold zeros. The proof needs the identity only off the real
axis, and only O(1/y) decay of the original function. -/
theorem shift_zero_forcing {k s d : ℕ} {F : ℂ → ℂ} {P : ℂ[X]}
    (M : Fin (k+1) → ℂ[X]) (hM : ∀ j, (M j).natDegree ≤ d)
    (hP : P ≠ 0)
    (he : ∀ z : ℂ, z.im ≠ 0 →
      (∑ j : Fin (k+1), (M j).eval z * F (z + j.val)) = P.eval z)
    (hdec : ∀ j : Fin (k+1), ∃ K : ℝ, ∀ y : ℝ, 1 ≤ y →
      ‖F (Complex.I * y + j.val)‖ ≤ K / y)
    (A : Finset ℝ) (hcard : d ≤ s * A.card) :
    ∃ a ∈ A, ∃ j : Fin (k+1), ¬ verticalZero F (a + j.val) s := by
  by_contra! hzero
  have hdvd := verticalZero_product_dvd A s (P := P)
    (fun a ha => verticalZero_shift M he (hzero a ha))
  obtain ⟨Q, hQ⟩ := hdvd
  have hne : Q ≠ 0 := by intro h; exact hP (by rw [hQ, h, mul_zero])
  obtain ⟨Y, hY, hlow⟩ := norm_poly_imag_eventually_ge hne
  have hlc : 0 < ‖Q.leadingCoeff‖ := norm_pos_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hne)
  choose K hK using hdec
  let c (j : Fin (k+1)) := ∑ i ∈ Finset.range (d+1), ‖(M j).coeff i‖
  let T := ∑ j, c j * K j
  let y := max Y (2 * T / ‖Q.leadingCoeff‖ + 1)
  have hYY : Y ≤ y := le_max_left _ _
  have hy : 1 ≤ y := hY.trans hYY
  have hy0 : 0 < y := by linarith
  have hupper : ‖P.eval (Complex.I * y)‖ ≤ y ^ d * (T / y) := by
    rw [← he _ (by simpa using hy0.ne')]
    unfold T
    rw [Finset.sum_div, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_mul]
    have h0 : 0 ≤ c j := Finset.sum_nonneg fun _ _ => norm_nonneg _
    refine (mul_le_mul (poly_growth (M j) (hM j) hy) (hK j y hy)
      (norm_nonneg _) (mul_nonneg h0 (pow_nonneg hy0.le d))).trans ?_
    unfold c
    exact le_of_eq (by ring)
  have hlower : y ^ d * (‖Q.leadingCoeff‖ / 2) ≤ ‖P.eval (Complex.I * y)‖ := by
    rw [hQ, eval_mul, norm_mul]
    exact mul_le_mul ((pow_le_pow_right₀ hy hcard).trans (vertical_product_growth A s hy))
      (hlow y hYY) (by positivity) (norm_nonneg _)
  have ht : T / y < ‖Q.leadingCoeff‖ / 2 := by
    rw [div_lt_div_iff₀ hy0 two_pos]
    have h : 2 * T / ‖Q.leadingCoeff‖ < y :=
      lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
    linarith only [(div_lt_iff₀ hlc).mp h]
  exact (not_lt.mpr (hlower.trans hupper)) (mul_lt_mul_of_pos_left ht (by positivity))

/-- Positive and reflected probe centers. The negative half is offset by
k so that the entire block of forward shifts stays in the window. -/
lemma shift_window {k n H s d : ℕ} {F : ℂ → ℂ} {P : ℂ[X]}
    (M : Fin (k+1) → ℂ[X]) (hM : ∀ j, (M j).natDegree ≤ d)
    (hP : P ≠ 0)
    (he : ∀ z : ℂ, z.im ≠ 0 →
      (∑ j : Fin (k+1), (M j).eval z * F (z + j.val)) = P.eval z)
    (hdec : ∀ j : Fin (k+1), ∃ K : ℝ, ∀ y : ℝ, 1 ≤ y →
      ‖F (Complex.I * y + j.val)‖ ≤ K / y)
    (hcard : d ≤ 2 * s * (H-k)) :
    ∃ i ∈ Finset.Icc 1 H,
      ¬(verticalZero F ((n : ℝ) / 2 + i) s ∧ verticalZero F (-((n : ℝ) / 2 + i)) s) := by
  classical
  let R := Finset.Icc 1 (H-k)
  let pos (i : ℕ) := (n : ℝ) / 2 + i
  let neg (i : ℕ) := -((n : ℝ) / 2 + i + k)
  have hpos : Function.Injective pos := by
    intro i j h
    exact Nat.cast_injective (add_left_cancel (show (n : ℝ)/2 + i = (n : ℝ)/2 + j from h))
  have hneg : Function.Injective neg := by
    intro i j h
    unfold neg at h
    exact Nat.cast_injective (add_left_cancel (add_right_cancel (neg_injective h)))
  have hdis : Disjoint (R.image pos) (R.image neg) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨l, _, hl⟩ := Finset.mem_image.mp hy
    have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast (Finset.mem_Icc.mp hi).1
    unfold pos neg at hl
    linarith [Nat.cast_nonneg (α := ℝ) l, Nat.cast_nonneg (α := ℝ) n,
      Nat.cast_nonneg (α := ℝ) k]
  let A := (R.image pos) ∪ (R.image neg)
  have hA : d ≤ s * A.card := by
    unfold A
    rw [Finset.card_union_of_disjoint hdis, Finset.card_image_of_injective _ hpos,
      Finset.card_image_of_injective _ hneg]
    have hR : R.card = H-k := by simp [R, Nat.card_Icc]
    rw [hR, ← two_mul, ← mul_assoc, mul_comm s 2]
    exact hcard
  obtain ⟨a, ha, j, hj⟩ := shift_zero_forcing M hM hP he hdec A hA
  have hjk : j.val ≤ k := Nat.le_of_lt_succ j.isLt
  rcases Finset.mem_union.mp ha with ha | ha
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨hi1, hi2⟩ := Finset.mem_Icc.mp hi
    refine ⟨i + j.val, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, fun h => hj ?_⟩
    unfold pos
    rw [add_assoc, ← Nat.cast_add]
    exact h.1
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨hi1, hi2⟩ := Finset.mem_Icc.mp hi
    refine ⟨i + k - j.val, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, fun h => hj ?_⟩
    have hx : neg i + j.val = -((n : ℝ) / 2 + ((i + k - j.val : ℕ) : ℝ)) := by
      unfold neg
      rw [Nat.cast_sub (by omega : j.val ≤ i+k), Nat.cast_add]
      ring
    rw [hx]
    exact h.2

/-- The fixed-span Cauchy transform has a nonzero jet in the window.
The common-root strip R supplies the Casoratian degree saving. Only the
basic summability bound D+2 is required here, even when s*H is large. -/
theorem cauchy_window_nonzero {n s D k H : ℕ}
    (hn : Even n) (hn0 : 0 < n) (hs : Odd s) (hs2 : 2 ≤ s)
    (Bset : Finset ℕ) (Θ : ℕ → Finset ℚ) (P : ℕ → ℚ[X])
    (hΘ_rg : ∀ b ∈ Bset, ∀ θ ∈ Θ b, (0 : ℚ) < θ ∧ θ ≤ 1)
    (hΘ_sym : ∀ b ∈ Bset, ∀ θ ∈ Θ b, θ < 1 → 1 - θ ∈ Θ b)
    (hPdeg : ∀ b ∈ Bset, (P b).natDegree ≤ D)
    (hPeven : ∀ b ∈ Bset, (P b).comp (-X) = P b)
    (S : Fin k → ℚ[X]) (hSli : LinearIndependent ℚ S) (hSdeg : ∀ i, (S i).natDegree ≤ D)
    (hPspan : ∀ b ∈ Bset, ∃ c : Fin k → ℚ, P b = ∑ i : Fin k, C (c i) * S i)
    (R : Finset ℚ)
    (hR : ∀ x ∈ R, ∃ c : Fin k → ℚ, c ≠ 0 ∧
      ∀ r : Fin (k+1), (∑ i : Fin k, C (c i) * S i).eval (x + (r.val : ℚ)) = 0)
    {θ₀ : ℚ} (hθ₀ : θ₀ ∈ Bset.biUnion Θ) (hsharp : aggregatePoly Bset Θ P θ₀ ≠ 0)
    (hdeg : D + 2 ≤ (n+1) * s)
    (hwindow : k * D - R.card + k * (2*s + 2 * (Bset.biUnion Θ).card) ≤ 2*s*(H-k)) :
    ∃ i ∈ Finset.Icc 1 H,
      ¬(verticalZero (cauchyF n s Bset Θ P) ((n : ℝ)/2 + i) s ∧
        verticalZero (cauchyF n s Bset Θ P) (-((n : ℝ)/2 + i)) s) := by
  obtain ⟨q, hlast, hqdeg, hann⟩ := exists_reduced_casoratian_cofactors S hSli hSdeg R hR
  have hpann (b : ℕ) (hb : b ∈ Bset) :
      ∑ j : Fin (k+1), q j * (P b).comp (X + C (j.val : ℚ)) = 0 := by
    obtain ⟨c, hc⟩ := hPspan b hb
    rw [hc]
    simp_rw [Polynomial.sum_comp, Polynomial.mul_comp, Polynomial.C_comp, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ => ?_
    simp_rw [mul_left_comm (q _) (C (c i))]
    rw [← Finset.mul_sum, hann i, mul_zero]
  have hr := fun b hb θ hθ => (hΘ_rg b hb θ hθ).1
  obtain ⟨G, hG⟩ := shift_elimination_eq_poly hn0 hs2 Bset Θ P hr hPdeg hPeven hdeg q hpann
  have hne := shift_poly_C_ne_zero hn hs Bset Θ P hΘ_rg hΘ_sym hPdeg hPeven hdeg S hSli
    hPspan q hlast hann hθ₀ hsharp hG
  let M (j : Fin (k+1)) :=
    (q j * shiftMultiplier n s k (Bset.biUnion Θ) j.val).map (algebraMap ℚ ℂ)
  refine shift_window M ?_ hne ?_ ?_ hwindow
  · intro j
    exact Polynomial.natDegree_map_le.trans
      (Polynomial.natDegree_mul_le.trans (Nat.add_le_add (hqdeg j)
        (natDegree_shiftMultiplier_le _ (Nat.le_of_lt_succ j.isLt))))
  · intro z hz
    have hgrid : ∀ b ∈ Bset, ∀ θ ∈ Θ b, ∀ l ≤ k, ∀ ν : ℕ,
        z + (l : ℂ) ≠ (((ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2 : ℝ) : ℂ) ∧
        z + (l : ℂ) ≠ -(((ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2 : ℝ) : ℂ) := by
      intro b _ θ _ l _ ν
      constructor <;> intro he <;> exact hz (by simpa using congrArg Complex.im he)
    simpa only [M, Polynomial.map_mul, Polynomial.eval_mul] using hG z hgrid
  · intro j
    simpa using cauchyF_imag_decay (n := n) (s := s) (d := 0) Bset Θ P hr hPdeg
      (by simpa using hdeg) (fun _ h => (Nat.not_lt_zero _ h).elim) j.val

end OddZetaCount.FixedSpan

#print axioms OddZetaCount.FixedSpan.shift_zero_forcing
#print axioms OddZetaCount.FixedSpan.shift_window
#print axioms OddZetaCount.FixedSpan.cauchy_window_nonzero
