import OddZetaCount.KernelHeight
import OddZetaCount.RootContent

/-!
# The two prime contributions to the determinant height

Denominator content and auxiliary content are coprime. Their logarithms
enter with a minus sign, with no loss from integer rounding.
-/

noncomputable section
set_option autoImplicit false
namespace OddZetaCount.FixedSpan
open Matrix Finset Real

variable {I M B n u D : ℕ}

def heightPrimes (B n : ℕ) : Finset ℕ := (Nat.primesLE (B*n)).filter (fun p => n < p)

def auxiliaryContent (I u B n : ℕ) : ℕ :=
  ∏ p ∈ heightPrimes B n, p ^ auxiliaryOrder I u p

def denDeduction (S : Finset ℕ) (d : Fin I → ℕ) : ℝ :=
  ∑ b ∈ S, ((rootCount d b:ℝ)^2 - rootCount d b) * log b

def primeDeduction (I u B n : ℕ) : ℝ :=
  (I:ℝ)^2 / u * (∑ p ∈ heightPrimes B n, log p / ((p:ℝ)+1)) -
    (I:ℝ)/2 * ∑ p ∈ heightPrimes B n, log p

lemma heightPrimes_prime {p : ℕ} (hp : p ∈ heightPrimes B n) : p.Prime :=
  (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2

lemma auxiliaryContent_pos (I u B n : ℕ) : 0 < auxiliaryContent I u B n :=
  prod_pos fun _ hp => Nat.pow_pos (heightPrimes_prime hp).pos

lemma denominator_aux_coprime {S : Finset ℕ} (d : Fin I → ℕ)
    (hS : ∀ b ∈ S, 0 < b ∧ b ≤ n) : Nat.Coprime (denominatorContent S d)
      (auxiliaryContent I u B n) := by
  unfold denominatorContent auxiliaryContent
  apply Nat.Coprime.symm
  apply Nat.coprime_prod_left_iff.mpr
  intro p hp
  apply Nat.Coprime.pow_left
  apply Nat.coprime_prod_right_iff.mpr
  intro b hb
  apply Nat.Coprime.pow_right
  exact (heightPrimes_prime hp).coprime_iff_not_dvd.mpr
    (fun h => (not_le.mpr (mem_filter.mp hp).2) ((Nat.le_of_dvd (hS b hb).1 h).trans (hS b hb).2))

lemma denDeduction_eq {S : Finset ℕ} (d : Fin I → ℕ) (hS : ∀ b ∈ S, 0 < b) :
    log (denominatorContent S d : ℝ) = denDeduction S d := by
  unfold denominatorContent denDeduction
  rw [Nat.cast_prod, Real.log_prod (fun b hb => by
    exact_mod_cast (pow_ne_zero _ (hS b hb).ne'))]
  refine sum_congr rfl fun b _ => ?_
  rw [Nat.cast_pow,Real.log_pow,Nat.mul_sub_left_distrib,mul_one]
  have hsq (k : ℕ) : k ≤ k*k := by nlinarith
  rw [Nat.cast_sub (hsq _),Nat.cast_mul,sq]

lemma primeDeduction_le (I u B n : ℕ) :
    primeDeduction I u B n ≤ log (auxiliaryContent I u B n : ℝ) := by
  unfold primeDeduction auxiliaryContent
  rw [Nat.cast_prod, Real.log_prod (fun p hp => by
    exact_mod_cast (pow_ne_zero _ (heightPrimes_prime hp).ne_zero)),
    mul_sum,mul_sum,← sum_sub_distrib]
  refine sum_le_sum fun p hp => ?_
  rw [Nat.cast_pow, Real.log_pow]
  have hl : 0 ≤ log (p:ℝ) := Real.log_nonneg (by exact_mod_cast (heightPrimes_prime hp).one_le)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.le_ceil ((I:ℝ)^2 / ((u:ℝ)*(p+1)) - I/2)) hl)
  rw [sub_mul]
  apply le_of_eq
  simp only [div_eq_mul_inv,_root_.mul_inv_rev]
  ring

/-- Finite covolume bound for a full-row-rank subsystem. No losses are
charged for the rows discarded in passing to that subsystem. -/
theorem exists_kernelRows_log {S : Finset ℕ} (d : Fin I → ℕ)
    (hS : ∀ b ∈ S, 0 < b ∧ b ≤ n) (hd : ∀ i, d i ∈ S)
    (hIM : I < M) (hu : 0 < u) (A : Matrix (Fin I) (Fin M) ℤ)
    (hrank : ∃ c : Fin I → Fin M, (Matrix.of fun i j => A i (c j)).det ≠ 0)
    (hden : ∀ p, p.Prime → DenominatorExpansion A d p D)
    (haux : ∀ p ∈ heightPrimes B n, AuxiliaryExpansion A u p D)
    (L : ℝ) (hrow : ∀ i, √(∑ j, (A i j:ℝ)^2) ≤ exp L) :
    ∃ k : KernelRows A, k.volume ≤ exp (I*L - denDeduction S d - primeDeduction I u B n) := by
  have hdpos := denominatorContent_pos d (fun b hb => (hS b hb).1)
  have hapos := auxiliaryContent_pos I u B n
  have hg := Nat.mul_pos hdpos hapos
  have hdvd (c : Fin I → Fin M) :
      ((denominatorContent S d * auxiliaryContent I u B n : ℕ) : ℤ) ∣
        (Matrix.of fun i j => A i (c j)).det := by
    rw [Nat.cast_mul]
    refine (Nat.isCoprime_iff_coprime.mpr (denominator_aux_coprime d hS)).mul_dvd
      (denominatorContent_dvd d (fun b hb => (hS b hb).1) hd A hden c) ?_
    exact coprime_primePow_prod_dvd (heightPrimes B n) id (auxiliaryOrder I u) _
      (fun _ hp => heightPrimes_prime hp) (Set.injOn_id _)
      (fun p hp => auxiliaryOrder_dvd (heightPrimes_prime hp) hu A (haux p hp) c)
  obtain ⟨k,hk⟩ := exists_kernelRows_height hIM hg A hrank hdvd
  refine ⟨k, ?_⟩
  have he : (∏ i, √(∑ j, (A i j:ℝ)^2)) ≤ exp (I*L) := by
    have h := Finset.prod_le_prod₀ (s := univ) (fun i _ => Real.sqrt_nonneg _)
      (fun i _ => hrow i)
    simpa [← Real.exp_nat_mul] using h
  have hgd : 0 < (denominatorContent S d:ℝ) := by exact_mod_cast hdpos
  have hga : 0 < (auxiliaryContent I u B n:ℝ) := by exact_mod_cast hapos
  have hrest := primeDeduction_le I u B n
  refine le_trans ?_ (Real.exp_le_exp.mpr (sub_le_sub_left hrest _))
  rw [← denDeduction_eq d (fun b hb => (hS b hb).1), Real.exp_sub, Real.exp_sub,
    Real.exp_log hgd, Real.exp_log hga, le_div_iff₀ hga, le_div_iff₀ hgd]
  rw [Nat.cast_mul, mul_comm (denominatorContent S d:ℝ), ← mul_assoc] at hk
  exact hk.trans he

end OddZetaCount.FixedSpan
