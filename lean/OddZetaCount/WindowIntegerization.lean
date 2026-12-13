import OddZetaCount.WindowOrbit

/-!
# Integerization of every concrete fixed-span probe row

There is one positive scalar A, depending only on s and the set I.
The remaining factor d_(n+1)^s is independent of the orbit, the
coefficients, the number of translations and the row.
-/

noncomputable section
set_option autoImplicit false
namespace OddZetaCount.FixedSpan
open Polynomial

theorem factorial_row_integerization (s : ℕ) (hs : Odd s) (hs3 : 3 ≤ s)
    (I : Finset ℕ)
    (hI : ∀ i ∈ oddIndicesUpTo s, Irrational (riemannZeta (i : ℂ)).re → i ∈ I) :
    ∃ A : ℕ, 0 < A ∧ ∀ {n H : ℕ}, Even n → 0 < n →
      ∀ (w : ProbeNumerators n s H) (J : ℕ → ℕ → ℤ),
      (∀ b ∈ w.B, ∀ i ∈ Finset.Icc 2 s,
        ∑ θ ∈ w.Θ b, hurwitzZetaNat i (θ : ℝ) = (J i b : ℝ) * zetaNat i) →
      (∀ b ∈ w.B, ∃ (d : ℕ) (c : ℕ → ℤ),
        w.P b = ∑ h ∈ Finset.range d, C (c h : ℚ) * basisE n (2*h)) →
      (∀ i ∈ I, ∑ b ∈ w.B, C (J i b : ℚ) * w.P b = 0) →
      w.bandRoots → ∀ j < H, ∀ a < s, ∃ z : ℤ,
        (A : ℂ) * (lcmUpTo (n+1) : ℂ)^s * w.rowValue j a = (z : ℂ) := by
  have hicov : ∀ i ∈ oddIndicesUpTo s, Irrational (zetaNat i) → i ∈ I := by
    intro i hi
    have h3 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1).1
    rw [zetaNat_eq_re_riemannZeta (by omega : 2 ≤ i)]
    exact hI i hi
  obtain ⟨A, hA, hclear⟩ := integerization_oddSpan s hs hs3 I hicov
  refine ⟨A, hA, ?_⟩
  intro n H hn hn0 w J hJ hP he hr j hj a ha
  have ho : Odd (n+1) := by
    obtain ⟨l, rfl⟩ := hn
    exact ⟨l, by omega⟩
  have hint b (hb : b ∈ w.B) k (_ : k ≤ n+1) :
      IsDnIntegral (n+1) ((signedNum n s j a (w.P b)).comp (X - C (k : ℚ))) := by
    obtain ⟨d, c, hc⟩ := hP b hb
    exact signedNum_taylor (taylorIntegral_basis hn hn0 c hc) s j a k
  have helim i (hi : i ∈ I) :
      ∑ b ∈ w.B, C (J i b : ℚ) * signedNum n s j a (w.P b) = 0 := by
    have h := congrArg (signedNum n s j a) (he i hi)
    simp only [← Polynomial.smul_eq_C_mul, map_sum, map_smul, map_zero] at h ⊢
    exact h
  obtain ⟨z, hz⟩ := hclear (n+1) ho w.B w.Θ J (fun b => signedNum n s j a (w.P b))
    (fun b hb θ hθ => ⟨(w.range b hb θ hθ).1, (w.range b hb θ hθ).2.le⟩)
    hJ (fun b hb => Or.inr (signedNum_degree (w.degree b hb) ha w.summable j))
    (fun b _ => signedNum_antisymmetric _ _ _ _ _) hint helim
    (fun θ hθ _ => w.signedNum_roots hr hj a θ hθ)
  refine ⟨z, ?_⟩
  rw [w.rowValue_eq_orbit hn (by omega) hr hj ha]
  exact_mod_cast hz

/-- Full rational grid of the divisor-closed construction. -/
def fullOrbit (b : ℕ) : Finset ℚ :=
  (Finset.Ico 1 b).image fun i : ℕ => (i : ℚ) / b

def fullMultiplier (i b : ℕ) : ℤ := (b : ℤ)^i - 1

lemma fullOrbit_hurwitz {b i : ℕ} (hb : 0 < b) (hi : 2 ≤ i) :
    ∑ θ ∈ fullOrbit b, hurwitzZetaNat i (θ : ℝ) = (fullMultiplier i b : ℝ) * zetaNat i := by
  unfold fullOrbit fullMultiplier
  rw [Finset.sum_image]
  · push_cast
    exact hurwitz_mul_full hi hb
  · intro x _ y _ he
    have hb' : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
    exact Nat.cast_injective (R := ℚ) ((div_left_inj' hb').mp he)

theorem fullGrid_row_integerization (s : ℕ) (hs : Odd s) (hs3 : 3 ≤ s)
    (I : Finset ℕ)
    (hI : ∀ i ∈ oddIndicesUpTo s, Irrational (riemannZeta (i : ℂ)).re → i ∈ I) :
    ∃ A : ℕ, 0 < A ∧ ∀ {n H : ℕ}, Even n → 0 < n →
      ∀ w : ProbeNumerators n s H,
      (∀ b ∈ w.B, 0 < b) → (∀ b ∈ w.B, w.Θ b = fullOrbit b) →
      (∀ b ∈ w.B, ∃ (d : ℕ) (c : ℕ → ℤ),
        w.P b = ∑ h ∈ Finset.range d, C (c h : ℚ) * basisE n (2*h)) →
      (∀ i ∈ I, ∑ b ∈ w.B, C (fullMultiplier i b : ℚ) * w.P b = 0) →
      w.bandRoots → ∀ j < H, ∀ a < s, ∃ z : ℤ,
        (A : ℂ) * (lcmUpTo (n+1) : ℂ)^s * w.rowValue j a = (z : ℂ) := by
  obtain ⟨A, hA, hclear⟩ := factorial_row_integerization s hs hs3 I hI
  refine ⟨A, hA, ?_⟩
  intro n H hn hn0 w hB hgrid
  apply hclear hn hn0 w fullMultiplier
  intro b hb i hi
  rw [hgrid b hb]
  exact fullOrbit_hurwitz (hB b hb) (Finset.mem_Icc.mp hi).1

end OddZetaCount.FixedSpan

#print axioms OddZetaCount.FixedSpan.factorial_row_integerization
#print axioms OddZetaCount.FixedSpan.fullGrid_row_integerization
