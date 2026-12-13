import OddZetaCount.WindowIntegerization

/-!
# Integer matrix of the fixed-span probe

The columns are a basis of numerator vectors, all on the same family
of grids. Absolute convergence permits summation of the columns against
any integer vector. A nonzero combination has a nonzero factorial row.
-/

noncomputable section
set_option autoImplicit false
namespace OddZetaCount.FixedSpan
open Polynomial

variable {n s H m j a : ℕ}

theorem ProbeNumerators.rowValue_linear (w : ProbeNumerators n s H)
    (u : Fin m → ProbeNumerators n s H) (v : Fin m → ℤ)
    (hn : Even n) (hs : Odd s) (j : ℕ) (ha : a < s)
    (hB : ∀ i, (u i).B = w.B) (hΘ : ∀ i, (u i).Θ = w.Θ)
    (hp : ∀ b ∈ w.B, w.P b = ∑ i, C (v i : ℚ) * (u i).P b) :
    w.rowValue j a = ∑ i, (v i : ℂ) * (u i).rowValue j a := by
  have hterm (b : ℕ) (hb : b ∈ w.B) (θ : ℚ) (ν : ℕ) :
      w.factorialTerm j a b θ ν = ∑ i, (v i : ℂ) * (u i).factorialTerm j a b θ ν := by
    unfold factorialTerm
    rw [hp b hb, Polynomial.map_sum, eval_finsetSum]
    simp only [Polynomial.map_mul, Polynomial.map_C, eq_ratCast, eval_mul, eval_C, Rat.cast_intCast,
      Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_intCast, Finset.sum_mul, mul_assoc]
  have hsingle (b : ℕ) (hb : b ∈ w.B) (θ : ℚ) (hθ : θ ∈ w.Θ b) :
      (∑' ν, w.factorialTerm j a b θ ν) =
        ∑ i, (v i : ℂ) * ∑' ν, (u i).factorialTerm j a b θ ν := by
    simp_rw [hterm b hb θ, ← tsum_mul_left]
    refine Summable.tsum_finsetSum (fun i _ => ?_)
    exact ((u i).summable_factorialTerm hn hs j a ha (b := b) (by rwa [hB])
      (θ := θ) (by rwa [hΘ])).mul_left _
  calc
    w.rowValue j a = ∑ b ∈ w.B, ∑ θ ∈ w.Θ b,
        ∑ i, (v i : ℂ) * ∑' ν, (u i).factorialTerm j a b θ ν :=
      Finset.sum_congr rfl fun b hb => Finset.sum_congr rfl fun θ hθ => hsingle b hb θ hθ
    _ = ∑ b ∈ w.B, ∑ i, ∑ θ ∈ w.Θ b, (v i : ℂ) * ∑' ν, (u i).factorialTerm j a b θ ν :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold rowValue
      rw [hB, hΘ]
      simp only [Finset.mul_sum]

def windowRow (j : Fin H) (a : Fin s) : Fin (H*s) := finProdFinEquiv (j,a)

/-- This statement requires no matrix, integrality, summability or
nonvanishing hypotheses. The last condition concerns the finite
polynomial data of a nonzero combination of columns. -/
theorem fullGrid_integer_matrix (s : ℕ) (hs : Odd s) (hs3 : 3 ≤ s)
    (I : Finset ℕ)
    (hI : ∀ i ∈ oddIndicesUpTo s, Irrational (riemannZeta (i : ℂ)).re → i ∈ I) :
    ∃ A : ℕ, 0 < A ∧ ∀ {n H m : ℕ}, Even n → 0 < n →
      ∀ u : Fin m → ProbeNumerators n s H,
      (∀ i, ∀ b ∈ (u i).B, 0 < b) →
      (∀ i, ∀ b ∈ (u i).B, (u i).Θ b = fullOrbit b) →
      (∀ i, ∀ b ∈ (u i).B, ∃ (d : ℕ) (c : ℕ → ℤ),
        (u i).P b = ∑ h ∈ Finset.range d, C (c h : ℚ) * basisE n (2*h)) →
      (∀ i, ∀ k ∈ I, ∑ b ∈ (u i).B, C (fullMultiplier k b : ℚ) * (u i).P b = 0) →
      (∀ i, (u i).bandRoots) →
      (∀ v : Fin m → ℤ, v ≠ 0 → ∃ w : ProbeNumerators n s H,
        (∀ i, (u i).B = w.B) ∧ (∀ i, (u i).Θ = w.Θ) ∧
        ∀ b ∈ w.B, w.P b = ∑ i, C (v i : ℚ) * (u i).P b) →
      ∃ T : Matrix (Fin (H*s)) (Fin m) ℤ, Function.Injective T.mulVec ∧
        ∀ (j : Fin H) (a : Fin s) (i : Fin m),
          (T (windowRow j a) i : ℂ) =
            (A : ℂ) * (lcmUpTo (n+1) : ℂ)^s * (u i).rowValue j a := by
  obtain ⟨A, hA, hclear⟩ := fullGrid_row_integerization s hs hs3 I hI
  refine ⟨A, hA, ?_⟩
  intro n H m hn hn0 u hB hΘ hP he hr hcomb
  let d := (A : ℂ) * (lcmUpTo (n+1) : ℂ)^s
  have hd : d ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr hA.ne')
    (pow_ne_zero _ (Nat.cast_ne_zero.mpr (lcmUpTo_pos _).ne'))
  have hh (j : Fin H) (a : Fin s) (i : Fin m) :
      ∃ z : ℤ, d * (u i).rowValue j a = (z : ℂ) :=
    hclear hn hn0 (u i) (hB i) (hΘ i) (hP i) (he i) (hr i) _ j.isLt _ a.isLt
  choose z hz using hh
  let T : Matrix (Fin (H*s)) (Fin m) ℤ :=
    fun r i => z (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm r).2 i
  have hT (j : Fin H) (a : Fin s) (i : Fin m) :
      (T (windowRow j a) i : ℂ) = d * (u i).rowValue j a := by
    simp only [T, windowRow, Equiv.symm_apply_apply]
    exact (hz j a i).symm
  refine ⟨T, ?_, hT⟩
  refine factorial_row_injective (H := H) T hn hn0 hs (by omega) ?_
  intro v hv
  obtain ⟨w, hu, hw, hc⟩ := hcomb v hv
  refine ⟨w, ?_⟩
  intro j hj a ha
  refine ⟨windowRow ⟨j,hj⟩ ⟨a,ha⟩, d, hd, ?_⟩
  rw [w.rowValue_linear u v hn hs j ha hu hw hc, Finset.mul_sum]
  simp only [Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hT]
  ring

end OddZetaCount.FixedSpan

#print axioms OddZetaCount.FixedSpan.fullGrid_integer_matrix
