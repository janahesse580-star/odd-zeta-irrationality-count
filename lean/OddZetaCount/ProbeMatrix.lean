import OddZetaCount.ProbeJets

/-!
# From paired fractional probes to the integer injection

The row expansion is triangular in pole index and pole order. This
hypothesis concerns the row formulas, without any rank assumption.
-/

noncomputable section
set_option autoImplicit false
namespace OddZetaCount.FixedSpan

variable {n s H : ℕ}

/-- Identify the discrete coefficients with the paired principal parts
used after the sliding-window basis change. -/
lemma pairedTerm_principal_part (w : ℂ) (a x : ℝ) (d : ℕ) :
    pairedTerm w a x d 0 =
      w * ((-1 : ℂ)^d *
        (1 / ((a : ℂ) - x)^(d+1) + 1 / ((a : ℂ) + x)^(d+1))) := by
  have hp (t : ℝ) : poleTerm a t d 0 =
      (-1 : ℂ)^d * (1 / ((a : ℂ)-t)^(d+1)) := by
    unfold poleTerm
    rw [Complex.ofReal_zero, mul_zero, add_zero,
      show (t : ℂ) - a = -1 * ((a : ℂ) - t) by ring,
      mul_pow, mul_assoc, ← pow_succ, one_div, mul_inv, ← inv_pow, inv_neg, inv_one, one_div]
  unfold pairedTerm
  rw [hp, hp, Complex.ofReal_neg, sub_neg_eq_add, mul_add ((-1 : ℂ)^d)]

/-- A matrix detecting the jets in lexicographic order is injective on
integer coefficient vectors. The diagonal multipliers, row numbering,
and lower coefficients can vary with the chosen vector. -/
theorem triangular_probe_injective {m p : ℕ} (T : Matrix (Fin p) (Fin m) ℤ)
    (hn : Even n) (hn0 : 0 < n) (hs : Odd s) (hs2 : 2 ≤ s)
    (hrows : ∀ v : Fin m → ℤ, v ≠ 0 → ∃ w : ProbeNumerators n s H,
      ∀ i ∈ Finset.Icc 1 H, ∀ d < s,
        ∃ (r : Fin p) (u : ℂ) (c : ℕ → ℕ → ℂ), u ≠ 0 ∧
          ((T.mulVec v r : ℤ) : ℂ) = u * w.jet i d +
            (∑ j ∈ Finset.Ico 1 i, ∑ e ∈ Finset.range s, c j e * w.jet j e) +
            ∑ e ∈ Finset.range d, c i e * w.jet i e) :
    Function.Injective T.mulVec := by
  have hker : ∀ v : Fin m → ℤ, T.mulVec v = 0 → v = 0 := by
    intro v hv
    by_contra hne
    obtain ⟨w, hw⟩ := hrows v hne
    have hall : ∀ i ∈ Finset.Icc 1 H, ∀ d < s, w.jet i d = 0 := by
      intro i
      induction i using Nat.strong_induction_on with
      | h i ih =>
        intro hi d
        induction d using Nat.strong_induction_on with
        | h d dh =>
          intro hd
          obtain ⟨r, u, c, hu, h⟩ := hw i hi d hd
          have he : (∑ j ∈ Finset.Ico 1 i, ∑ e ∈ Finset.range s, c j e * w.jet j e) = 0 := by
            refine Finset.sum_eq_zero fun j hj => Finset.sum_eq_zero fun e he => ?_
            obtain ⟨hj1, hj2⟩ := Finset.mem_Ico.mp hj
            rw [ih j hj2 (Finset.mem_Icc.mpr ⟨hj1, hj2.le.trans (Finset.mem_Icc.mp hi).2⟩)
              e (Finset.mem_range.mp he), mul_zero]
          have hf : (∑ e ∈ Finset.range d, c i e * w.jet i e) = 0 := by
            refine Finset.sum_eq_zero fun e he => ?_
            have he' := Finset.mem_range.mp he
            rw [dh e he' (he'.trans hd), mul_zero]
          rw [he, hf, add_zero, add_zero, hv, Pi.zero_apply, Int.cast_zero] at h
          exact (mul_eq_zero.mp h.symm).resolve_left hu
    obtain ⟨i, hi, d, hd, h⟩ := w.exists_nonzero_jet hn hn0 hs hs2
    exact h (hall i hi d hd)
  intro v w hvw
  exact sub_eq_zero.mp (hker (v - w) (by rw [Matrix.mulVec_sub, hvw, sub_self]))


end OddZetaCount.FixedSpan

#print axioms OddZetaCount.FixedSpan.pairedTerm_principal_part
#print axioms OddZetaCount.FixedSpan.triangular_probe_injective
