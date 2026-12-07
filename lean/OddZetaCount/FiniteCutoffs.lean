import OddZetaCount.SiegelBounds
import OddZetaCount.RationalBounds
import OddZetaCount.CertData.FiniteCutoffsData
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-!
# Finite Cutoff Criterion and Certified Unconditional Bounds (`paper.tex` Section 9)

Proves the effective finite-cutoff criterion (`paper.tex` eq. (13)) and derives the five
unconditional lower bounds for `oddZetaIrrationalCount s`:
- `oddZetaIrrationalCount_1001_ge_4`: `N_{1001} ≥ 4` (`p_* = 7`)
- `oddZetaIrrationalCount_10001_ge_12`: `N_{10001} ≥ 12` (`p_* = 47`)
- `oddZetaIrrationalCount_100001_ge_43`: `N_{100001} ≥ 43` (`p_* = 271`)
- `oddZetaIrrationalCount_1000001_ge_166`: `N_{1000001} ≥ 166` (`p_* = 1381`)
- `oddZetaIrrationalCount_10000001_ge_654`: `N_{10000001} ≥ 654` (`p_* = 6719`)

Zero `sorry`, zero `native_decide`, zero custom axioms.
-/

noncomputable section
set_option autoImplicit false

namespace OddZetaCount

open Finset BigOperators Polynomial Filter Real Matrix

/-! ## Part 1: Kernel-verified prime list certification (`p < 6889`) -/

def smallPrimes83 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79]

def isPrimeUpTo6889 (p : ℕ) : Bool :=
  if p < 2 then false
  else if p ≤ 79 then p ∈ smallPrimes83
  else p < 6889 && smallPrimes83.all (fun q => p % q != 0)

private lemma smallPrimes83_all_prime : ∀ p ∈ smallPrimes83, p.Prime := by
  decide

private lemma prime_lt_83_mem_smallPrimes83 : ∀ m < 83, m.Prime → m ∈ smallPrimes83 := by
  decide

lemma prime_of_isPrimeUpTo6889 {p : ℕ} (h : isPrimeUpTo6889 p = true) : p.Prime := by
  unfold isPrimeUpTo6889 at h
  by_cases h1 : p < 2
  · simp [h1] at h
  · by_cases h2 : p ≤ 79
    · simp only [h1, h2, ↓reduceIte, decide_eq_true_eq] at h
      exact smallPrimes83_all_prime p h
    · simp only [h1, h2, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
        bne_iff_ne, ne_eq] at h
      have hp1 : p ≠ 1 := by omega
      by_contra hnp
      have hm_prime : p.minFac.Prime := Nat.minFac_prime hp1
      have hm_sq : p.minFac ^ 2 ≤ p := Nat.minFac_sq_le_self (by omega) hnp
      have hm_lt : p.minFac < 83 := by nlinarith
      have hm_mem : p.minFac ∈ smallPrimes83 := prime_lt_83_mem_smallPrimes83 p.minFac hm_lt hm_prime
      have hndvd : p % p.minFac ≠ 0 := h.2 p.minFac hm_mem
      exact hndvd (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd p))

def isStrictInc : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a < b) && isStrictInc (b :: rest)

lemma pairwise_lt_of_isStrictInc : ∀ L : List ℕ, isStrictInc L = true → L.Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.Pairwise.cons (fun _ h => absurd h (List.not_mem_nil)) List.Pairwise.nil
  | a :: b :: rest, h => by
    simp only [isStrictInc, Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := pairwise_lt_of_isStrictInc (b :: rest) h.2
    refine List.Pairwise.cons (fun x hx => ?_) ih
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact h.1
    · exact lt_trans h.1 (List.rel_of_pairwise_cons ih hx')

def checkPrimeList (pMax K Z : ℕ) (L : List ℕ) : Bool :=
  isStrictInc L &&
    L.all (fun p => decide (p ≤ pMax) && isPrimeUpTo6889 p) &&
    (L.length == K) &&
    ((L.map (fun p => p - 1)).sum == Z)

lemma finset_of_checkPrimeList {pMax K Z : ℕ} {L : List ℕ}
    (h : checkPrimeList pMax K Z L = true) :
    (∀ p ∈ L.toFinset, p.Prime ∧ p ≤ pMax) ∧
      L.toFinset.card = K ∧
      (∑ p ∈ L.toFinset, (p - 1)) = Z := by
  unfold checkPrimeList at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨hinc, hall⟩, hlen⟩, hsum⟩
  have hnodup : L.Nodup := (pairwise_lt_of_isStrictInc L hinc).imp (fun hlt => ne_of_lt hlt)
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    have hmem := List.mem_toFinset.mp hp
    have hp' := hall p hmem
    exact ⟨prime_of_isPrimeUpTo6889 hp'.2, hp'.1⟩
  · rw [List.toFinset_card_of_nodup hnodup, hlen]
  · rw [List.sum_toFinset _ hnodup, hsum]

/-! ## Part 2: Monotonicity of `x * log x / (x - 1)` and linear algebra helpers -/

lemma mul_log_div_sub_one_le {x y : ℝ} (hx : 1 < x) (hxy : x ≤ y) :
    x * Real.log x / (x - 1) ≤ y * Real.log y / (y - 1) := by
  let f : ℝ → ℝ := fun t => t * Real.log t / (t - 1)
  have hderiv : ∀ t ∈ Set.Ioi (1 : ℝ),
      HasDerivAt f ((t - 1 - Real.log t) / (t - 1) ^ 2) t := by
    intro t ht
    have ht1 : t - 1 ≠ 0 := sub_ne_zero.mpr ht.ne'
    have ht0 : t ≠ 0 := by linarith [Set.mem_Ioi.mp ht]
    have hnum : HasDerivAt (fun u => u * Real.log u) (1 * Real.log t + t * t⁻¹) t :=
      (hasDerivAt_id t).mul (Real.hasDerivAt_log ht0)
    have hden : HasDerivAt (fun u => u - 1) 1 t := (hasDerivAt_id t).sub_const 1
    have hq := hnum.div hden ht1
    refine hq.congr_deriv ?_
    field_simp
    ring
  have hmono : MonotoneOn f (Set.Ioi (1 : ℝ)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioi 1)
    · intro t ht; exact (hderiv t ht).continuousAt.continuousWithinAt
    · intro t ht; rw [interior_Ioi] at ht; exact (hderiv t ht).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ioi] at ht
      rw [(hderiv t ht).deriv]
      have htpos : 0 < t := by linarith [Set.mem_Ioi.mp ht]
      have hlog : Real.log t ≤ t - 1 := Real.log_le_sub_one_of_pos htpos
      exact div_nonneg (by linarith) (sq_nonneg _)
  exact hmono hx (lt_of_lt_of_le hx hxy) hxy

/-- Extract a `ℚ`-linearly independent spanning subset `S : Fin k → ℚ[X]` from any `T : Finset ℚ[X]`. -/
lemma extract_linearIndependent_basis (T : Finset ℚ[X]) :
    ∃ (k : ℕ) (S : Fin k → ℚ[X]),
      k ≤ T.card ∧ LinearIndependent ℚ S ∧ (∀ i, S i ∈ T) ∧
      (∀ f ∈ T, ∃ c : Fin k → ℚ, f = ∑ i : Fin k, Polynomial.C (c i) * S i) := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    exact ⟨0, Fin.elim0, le_rfl, linearIndependent_empty_type, fun i => Fin.elim0 i, fun _ h => absurd h (Finset.notMem_empty _)⟩
  | @insert x s hx ih =>
    rcases ih with ⟨k, S, hk, hli, hmem, hspan⟩
    by_cases hxin : ∃ c : Fin k → ℚ, x = ∑ i : Fin k, Polynomial.C (c i) * S i
    · refine ⟨k, S, hk.trans (by rw [Finset.card_insert_of_notMem hx]; omega), hli,
        fun i => Finset.mem_insert_of_mem (hmem i), fun f hf => ?_⟩
      rcases Finset.mem_insert.mp hf with rfl | hfs
      · exact hxin
      · exact hspan f hfs
    · let S' : Fin (k + 1) → ℚ[X] := Fin.snoc S x
      have hli' : LinearIndependent ℚ S' := by
        rw [Fintype.linearIndependent_iff]
        intro g hg
        rw [Fin.sum_univ_castSucc] at hg
        simp only [S', Fin.snoc_castSucc, Fin.snoc_last, Polynomial.smul_eq_C_mul] at hg
        have hlast0 : g (Fin.last k) = 0 := by
          by_contra hne
          apply hxin
          refine ⟨fun i => -(g i.castSucc / g (Fin.last k)), ?_⟩
          have h1 : Polynomial.C (g (Fin.last k)) * x =
              -(∑ i : Fin k, Polynomial.C (g i.castSucc) * S i) := eq_neg_of_add_eq_zero_right hg
          have hinv := congr_arg (fun p => Polynomial.C (g (Fin.last k))⁻¹ * p) h1
          simp only [← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hne, Polynomial.C_1, one_mul,
            mul_neg, Finset.mul_sum] at hinv
          rw [hinv, ← Finset.sum_neg_distrib]
          apply Finset.sum_congr rfl
          intro i _
          rw [Polynomial.C_neg, neg_mul]
          congr 2
          rw [inv_mul_eq_div]
        rw [hlast0, Polynomial.C_0, zero_mul, add_zero] at hg
        have hprev : ∀ i : Fin k, g i.castSucc = 0 := by
          have := (Fintype.linearIndependent_iff.mp hli) (fun i => g i.castSucc) (by
            simpa only [Polynomial.smul_eq_C_mul] using hg)
          exact this
        intro i
        refine Fin.lastCases hlast0 hprev i
      refine ⟨k + 1, S', by rw [Finset.card_insert_of_notMem hx]; omega, hli', fun i => ?_, fun f hf => ?_⟩
      · refine Fin.lastCases ?_ (fun j => ?_) i
        · simp [S']
        · simp only [S', Fin.snoc_castSucc]; exact Finset.mem_insert_of_mem (hmem j)
      · rcases Finset.mem_insert.mp hf with rfl | hfs
        · refine ⟨fun i => if i = Fin.last k then 1 else 0, ?_⟩
          rw [Fin.sum_univ_castSucc]
          simp only [S', Fin.snoc_last, ↓reduceIte, Polynomial.C_1, one_mul]
          have h0 : ∑ i : Fin k, Polynomial.C (if i.castSucc = Fin.last k then (1 : ℚ) else 0) * S' i.castSucc = 0 :=
            Finset.sum_eq_zero (fun i _ => by simp [Fin.castSucc_ne_last])
          rw [h0, zero_add]
        · rcases hspan f hfs with ⟨c, rfl⟩
          refine ⟨Fin.snoc c 0, ?_⟩
          rw [Fin.sum_univ_castSucc]
          simp [S']

/-- Explicit integer kernel basis `W : Fin (K - r) → Fin K → ℤ` for the full-grid elimination
matrix `((b j)^i - 1)` when `r < K`, together with nonzero `detA : ℤ` on the trailing block. -/
lemma exists_elim_kernel_basis {K r : ℕ} (hrK : r < K)
    (b : Fin K → ℕ) (hb_gt1 : ∀ j, 1 < b j) (hb_inj : Function.Injective b)
    (idx : Fin r → ℕ) (hidx_pos : ∀ i, 0 < idx i) (hidx : StrictMono idx) :
    ∃ (W : Fin (K - r) → Fin K → ℤ) (detA : ℤ), detA ≠ 0 ∧
      (∀ (i : Fin r) (t : Fin (K - r)),
        ∑ j : Fin K, (((b j : ℤ) ^ (idx i) - 1) * W t j) = 0) ∧
      (∀ (t : Fin (K - r)) (t' : Fin (K - r)),
        W t ⟨r + t'.1, by omega⟩ = if t = t' then detA else 0) := by
  let A : Matrix (Fin r) (Fin r) ℤ :=
    Matrix.of (fun i j => (b ⟨j.1, by omega⟩ : ℤ) ^ (idx i) - 1)
  let B : Matrix (Fin r) (Fin (K - r)) ℤ :=
    Matrix.of (fun i t => (b ⟨r + t.1, by omega⟩ : ℤ) ^ (idx i) - 1)
  have hdetA : A.det ≠ 0 := by
    intro h0
    have hR : (A.map (Int.castRingHom ℝ)).det = 0 := by
      rw [show A.map (Int.castRingHom ℝ) = (Int.castRingHom ℝ).mapMatrix A from rfl,
          ← RingHom.map_det, h0, map_zero]
    have hne := fullGrid_elimMatrix_det_ne_zero idx hidx_pos hidx
      (fun j : Fin r => (b ⟨j.1, by omega⟩ : ℝ))
      (fun j => by exact_mod_cast hb_gt1 ⟨j.1, by omega⟩)
      (fun j₁ j₂ heq => by
        have h1 : b ⟨j₁.1, by omega⟩ = b ⟨j₂.1, by omega⟩ := Nat.cast_injective heq
        have h2 := hb_inj h1
        exact Fin.ext (by simpa using congr_arg Fin.val h2))
    apply hne
    convert hR using 1
    congr 1
    ext i j; simp [A]
  let W : Fin (K - r) → Fin K → ℤ := fun t j =>
    if hj : j.1 < r then -((A.adjugate * B) ⟨j.1, hj⟩ t)
    else if j.1 - r = t.1 then A.det else 0
  refine ⟨W, A.det, hdetA, ?_, ?_⟩
  · intro i t
    have hsplit : ∀ f : Fin K → ℤ,
        ∑ j : Fin K, f j =
        (∑ j : Fin r, f ⟨j.1, by omega⟩) + ∑ t' : Fin (K - r), f ⟨r + t'.1, by omega⟩ := by
      intro f
      let e : Fin r ⊕ Fin (K - r) ≃ Fin K :=
        (finSumFinEquiv).trans (finCongr (by omega))
      rw [← e.sum_comp, Fintype.sum_sum_type]
      rfl
    rw [hsplit]
    have h1 : ∑ j : Fin r, ((b ⟨j.1, by omega⟩ : ℤ) ^ (idx i) - 1) * W t ⟨j.1, by omega⟩ =
        -(A.det * B i t) := by
      have hmul : (A * (A.adjugate * B)) i t = A.det * B i t := by
        rw [← Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_apply, smul_eq_mul]
      rw [← hmul]
      simp only [W, Fin.is_lt, ↓reduceDIte, mul_neg, Finset.sum_neg_distrib, Matrix.mul_apply]
      rfl
    have h2 : ∑ t' : Fin (K - r), ((b ⟨r + t'.1, by omega⟩ : ℤ) ^ (idx i) - 1) * W t ⟨r + t'.1, by omega⟩ =
        A.det * B i t := by
      have hterm : ∀ t' : Fin (K - r),
          ((b ⟨r + t'.1, by omega⟩ : ℤ) ^ (idx i) - 1) * W t ⟨r + t'.1, by omega⟩ =
          if t' = t then B i t * A.det else 0 := by
        intro t'
        dsimp [W]
        have hnot : ¬ (r + t'.1 < r) := by omega
        simp only [hnot, ↓reduceDIte, Nat.add_sub_cancel_left]
        by_cases ht : t' = t
        · subst ht; simp [B]
        · have hne : t'.1 ≠ t.1 := fun h => ht (Fin.ext h)
          simp [hne, ht]
      rw [Finset.sum_congr rfl (fun t' _ => hterm t'), Finset.sum_ite_eq']
      simp [mul_comm]
    rw [h1, h2, neg_add_cancel]
  · intro t t'
    dsimp [W]
    have hnot : ¬ (r + t'.1 < r) := by omega
    simp only [hnot, ↓reduceDIte, Nat.add_sub_cancel_left]
    by_cases ht : t = t'
    · subst ht; simp
    · have hne : t'.1 ≠ t.1 := fun h => ht (Fin.ext h.symm)
      simp [hne, ht]

/-- Active-set rank bound for full-grid elimination (`paper.tex` Section 9):
If `P : ℕ → ℚ[X]` is not identically zero on `Bset` and satisfies the `r` elimination equations,
then `A₀ = {b ∈ Bset : P b ≠ 0}` satisfies `r < A₀.card` and there is a `ℚ`-linearly independent
spanning basis `S : Fin k → ℚ[X]` of `{P b : b ∈ Bset}` with `1 ≤ k ≤ A₀.card - r`. -/
lemma exists_active_span_basis {D : ℕ} (Bset Iset : Finset ℕ) (P : ℕ → ℚ[X])
    (hB_gt1 : ∀ b ∈ Bset, 1 < b) (hI_pos : ∀ i ∈ Iset, 0 < i)
    (hPdeg : ∀ b ∈ Bset, (P b).natDegree ≤ D)
    (hPnz : ∃ b ∈ Bset, P b ≠ 0)
    (hElim : ∀ i ∈ Iset, ∑ b ∈ Bset, Polynomial.C (((b : ℤ) ^ i - 1 : ℤ) : ℚ) * P b = 0) :
    let A₀ := Bset.filter (fun b => P b ≠ 0)
    Iset.card < A₀.card ∧
    ∃ (k : ℕ) (S : Fin k → ℚ[X]),
      1 ≤ k ∧ k ≤ A₀.card - Iset.card ∧ LinearIndependent ℚ S ∧
      (∀ i, (S i).natDegree ≤ D) ∧
      (∀ b ∈ Bset, ∃ c : Fin k → ℚ, P b = ∑ i : Fin k, Polynomial.C (c i) * S i) := by
  classical
  set A₀ := Bset.filter (fun b => P b ≠ 0)
  have hA₀_sub : A₀ ⊆ Bset := Finset.filter_subset _ _
  have hElimA : ∀ i ∈ Iset, ∑ b ∈ A₀, Polynomial.C (((b : ℤ) ^ i - 1 : ℤ) : ℚ) * P b = 0 := by
    intro i hi
    rw [← hElim i hi]
    apply Finset.sum_subset hA₀_sub
    intro b hb hnot
    have hPb0 : P b = 0 := by
      by_contra hne; exact hnot (Finset.mem_filter.mpr ⟨hb, hne⟩)
    rw [hPb0, mul_zero]
  have hgt : Iset.card < A₀.card := by
    by_contra hle
    push Not at hle
    rcases hPnz with ⟨b₀, hb₀, hPb₀⟩
    have hb₀A : b₀ ∈ A₀ := Finset.mem_filter.mpr ⟨hb₀, hPb₀⟩
    have hcoeff_ex : ∃ m : ℕ, (P b₀).coeff m ≠ 0 := by
      by_contra hall; push Not at hall; exact hPb₀ (Polynomial.ext (fun m => by simp [hall m]))
    rcases hcoeff_ex with ⟨m, hm⟩
    set a := A₀.card
    let embA := A₀.orderEmbOfFin rfl
    let embI := Iset.orderEmbOfFin rfl
    let M : Matrix (Fin a) (Fin a) ℝ := Matrix.of (fun i j =>
      ((embA j : ℕ) : ℝ) ^ (embI ⟨i.1, lt_of_lt_of_le i.2 hle⟩ : ℕ) - 1)
    have hdet : M.det ≠ 0 := fullGrid_elimMatrix_det_ne_zero
      (fun i : Fin a => (embI ⟨i.1, lt_of_lt_of_le i.2 hle⟩ : ℕ))
      (fun i => hI_pos _ (Finset.orderEmbOfFin_mem Iset rfl _))
      (fun i₁ i₂ h => embI.strictMono (Fin.lt_def.mpr (Fin.lt_def.mp h)))
      (fun j : Fin a => ((embA j : ℕ) : ℝ))
      (fun j => by exact_mod_cast hB_gt1 _ (hA₀_sub (Finset.orderEmbOfFin_mem A₀ rfl j)))
      (fun j₁ j₂ h => embA.injective (Nat.cast_injective h))
    let v : Fin a → ℝ := fun j => ((P (embA j)).coeff m : ℝ)
    have hMv : M.mulVec v = 0 := by
      ext i
      simp only [M, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
      have hi := hElimA (embI ⟨i.1, lt_of_lt_of_le i.2 hle⟩) (Finset.orderEmbOfFin_mem Iset rfl _)
      have hcm := congr_arg (fun p : ℚ[X] => p.coeff m) hi
      simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_zero] at hcm
      have hsumA : ∑ j : Fin a, (((embA j : ℕ) : ℚ) ^ (embI ⟨i.1, lt_of_lt_of_le i.2 hle⟩ : ℕ) - 1) * (P (embA j)).coeff m = 0 := by
        rw [← hcm]
        refine Finset.sum_bij (fun j _ => embA j) (fun j _ => Finset.orderEmbOfFin_mem A₀ rfl j)
          (fun j₁ _ j₂ _ h => embA.injective h)
          (fun b hb => by
            have hrg : Set.range embA = (A₀ : Set ℕ) := Finset.range_orderEmbOfFin A₀ rfl
            have hb' : b ∈ Set.range embA := by rw [hrg]; exact hb
            rcases Set.mem_range.mp hb' with ⟨j, rfl⟩
            exact ⟨j, Finset.mem_univ j, rfl⟩)
          (fun j _ => by push_cast; rfl)
      have hR := congr_arg (algebraMap ℚ ℝ) hsumA
      simpa [v] using hR
    have hv0 : v = 0 := by
      have := congr_arg M⁻¹.mulVec hMv
      rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet),
          Matrix.one_mulVec, Matrix.mulVec_zero] at this
    have hrg : Set.range embA = (A₀ : Set ℕ) := Finset.range_orderEmbOfFin A₀ rfl
    have hb₀' : b₀ ∈ Set.range embA := by rw [hrg]; exact hb₀A
    rcases Set.mem_range.mp hb₀' with ⟨j₀, hj₀⟩
    have hj0 := congr_fun hv0 j₀
    dsimp [v] at hj0
    rw [hj₀] at hj0
    exact hm (by exact_mod_cast hj0)
  refine ⟨hgt, ?_⟩
  set r := Iset.card
  set a := A₀.card
  let embA := A₀.orderEmbOfFin rfl
  let embI := Iset.orderEmbOfFin rfl
  -- Express the first `r` active polynomials in terms of the remaining `a - r` active polynomials.
  let M : Matrix (Fin r) (Fin r) ℚ :=
    Matrix.of (fun i j => ((embA ⟨j.1, by omega⟩ : ℕ) : ℚ) ^ (embI i : ℕ) - 1)
  have hdetQ : M.det ≠ 0 := by
    intro h0
    have hR : (M.map (algebraMap ℚ ℝ)).det = 0 := by
      rw [show M.map (algebraMap ℚ ℝ) = (algebraMap ℚ ℝ).mapMatrix M from rfl,
          ← RingHom.map_det, h0, map_zero]
    apply fullGrid_elimMatrix_det_ne_zero (fun i : Fin r => (embI i : ℕ))
      (fun i => hI_pos _ (Finset.orderEmbOfFin_mem Iset rfl i)) embI.strictMono
      (fun j : Fin r => ((embA ⟨j.1, by omega⟩ : ℕ) : ℝ))
      (fun j => by exact_mod_cast hB_gt1 _ (hA₀_sub (Finset.orderEmbOfFin_mem A₀ rfl _)))
      (fun j₁ j₂ h => by
        have := embA.injective (Nat.cast_injective h)
        exact Fin.ext (by simpa using congr_arg Fin.val this))
    convert hR using 1
    congr 1
    ext i j; simp [M]
  let Trest : Finset ℚ[X] :=
    (Finset.univ : Finset (Fin (a - r))).image (fun t => P (embA ⟨r + t.1, by omega⟩))
  have hTrest_card : Trest.card ≤ a - r := (Finset.card_image_le).trans (by simp)
  rcases extract_linearIndependent_basis Trest with ⟨k, S, hkT, hSli, hSmem, hSspan⟩
  have hPspan_rest : ∀ t : Fin (a - r),
      ∃ c : Fin k → ℚ, P (embA ⟨r + t.1, by omega⟩) = ∑ l : Fin k, Polynomial.C (c l) * S l :=
    fun t => hSspan _ (Finset.mem_image.mpr ⟨t, Finset.mem_univ t, rfl⟩)
  have hPspan_piv : ∀ j : Fin r,
      ∃ c : Fin k → ℚ, P (embA ⟨j.1, by omega⟩) = ∑ l : Fin k, Polynomial.C (c l) * S l := by
    choose cRest hcRest using hPspan_rest
    -- For each `i : Fin r`, `∑ j : Fin r, M i j • P(embA j) = -∑ t, B i t • P(embA (r+t))`.
    have hsys : ∀ i : Fin r,
        ∑ j : Fin r, Polynomial.C (M i j) * P (embA ⟨j.1, by omega⟩) =
        ∑ l : Fin k, Polynomial.C (-(∑ t : Fin (a - r),
          (((embA ⟨r + t.1, by omega⟩ : ℕ) : ℚ) ^ (embI i : ℕ) - 1) * cRest t l)) * S l := by
      intro i
      have hi := hElimA (embI i) (Finset.orderEmbOfFin_mem Iset rfl i)
      have hbij : ∑ b ∈ A₀, Polynomial.C (((b : ℤ) ^ (embI i : ℕ) - 1 : ℤ) : ℚ) * P b =
          ∑ u : Fin a, Polynomial.C (((embA u : ℕ) : ℚ) ^ (embI i : ℕ) - 1) * P (embA u) := by
        symm
        refine Finset.sum_bij (fun u _ => embA u) (fun u _ => Finset.orderEmbOfFin_mem A₀ rfl u)
          (fun u₁ _ u₂ _ h => embA.injective h)
          (fun b hb => by
            have hrg : Set.range embA = (A₀ : Set ℕ) := Finset.range_orderEmbOfFin A₀ rfl
            have hb' : b ∈ Set.range embA := by rw [hrg]; exact hb
            rcases Set.mem_range.mp hb' with ⟨u, rfl⟩
            exact ⟨u, Finset.mem_univ u, rfl⟩)
          (fun u _ => by push_cast; rfl)
      rw [hbij] at hi
      let e : Fin r ⊕ Fin (a - r) ≃ Fin a := (finSumFinEquiv).trans (finCongr (by omega))
      rw [← e.sum_comp, Fintype.sum_sum_type] at hi
      have hleft : ∑ j : Fin r, Polynomial.C (((embA (e (Sum.inl j)) : ℕ) : ℚ) ^ (embI i : ℕ) - 1) * P (embA (e (Sum.inl j))) =
          ∑ j : Fin r, Polynomial.C (M i j) * P (embA ⟨j.1, by omega⟩) := by
        apply Finset.sum_congr rfl; intro j _; rfl
      have hright : ∑ t : Fin (a - r), Polynomial.C (((embA (e (Sum.inr t)) : ℕ) : ℚ) ^ (embI i : ℕ) - 1) * P (embA (e (Sum.inr t))) =
          ∑ l : Fin k, Polynomial.C (∑ t : Fin (a - r),
            (((embA ⟨r + t.1, by omega⟩ : ℕ) : ℚ) ^ (embI i : ℕ) - 1) * cRest t l) * S l := by
        have h1 : ∀ t : Fin (a - r),
            Polynomial.C (((embA (e (Sum.inr t)) : ℕ) : ℚ) ^ (embI i : ℕ) - 1) * P (embA (e (Sum.inr t))) =
            ∑ l : Fin k, Polynomial.C ((((embA ⟨r + t.1, by omega⟩ : ℕ) : ℚ) ^ (embI i : ℕ) - 1) * cRest t l) * S l := by
          intro t
          change Polynomial.C (((embA ⟨r + t.1, by omega⟩ : ℕ) : ℚ) ^ (embI i : ℕ) - 1) * P (embA ⟨r + t.1, by omega⟩) = _
          rw [hcRest t, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro l _; rw [← mul_assoc, ← Polynomial.C_mul]
        rw [Finset.sum_congr rfl (fun t _ => h1 t), Finset.sum_comm]
        apply Finset.sum_congr rfl; intro l _; rw [← Finset.sum_mul, ← map_sum]
      rw [hleft, hright] at hi
      have heq := eq_neg_of_add_eq_zero_left hi
      rw [heq, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl; intro l _; rw [Polynomial.C_neg, neg_mul]
    intro j
    let rhsC : Fin r → Fin k → ℚ := fun i l =>
      -(∑ t : Fin (a - r), (((embA ⟨r + t.1, by omega⟩ : ℕ) : ℚ) ^ (embI i : ℕ) - 1) * cRest t l)
    refine ⟨fun l => ∑ i : Fin r, M⁻¹ j i * rhsC i l, ?_⟩
    have hmul : ∑ i : Fin r, Polynomial.C (M⁻¹ j i) * (∑ u : Fin r, Polynomial.C (M i u) * P (embA ⟨u.1, by omega⟩)) =
        P (embA ⟨j.1, by omega⟩) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      have hinner : ∀ u : Fin r,
          ∑ i : Fin r, Polynomial.C (M⁻¹ j i) * (Polynomial.C (M i u) * P (embA ⟨u.1, by omega⟩)) =
          if u = j then P (embA ⟨j.1, by omega⟩) else 0 := by
        intro u
        have h1 : ∑ i : Fin r, Polynomial.C (M⁻¹ j i) * (Polynomial.C (M i u) * P (embA ⟨u.1, by omega⟩)) =
            Polynomial.C ((M⁻¹ * M) j u) * P (embA ⟨u.1, by omega⟩) := by
          rw [Matrix.mul_apply, map_sum, Finset.sum_mul]
          apply Finset.sum_congr rfl; intro i _; rw [Polynomial.C_mul, mul_assoc]
        rw [h1, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdetQ)]
        by_cases hu : u = j
        · subst hu; simp
        · simp only [Matrix.one_apply, Ne.symm hu, ↓reduceIte, hu, map_zero, zero_mul]
      rw [Finset.sum_congr rfl (fun u _ => hinner u), Finset.sum_ite_eq']
      simp
    rw [← hmul]
    simp_rw [hsys, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro l _
    rw [map_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Polynomial.C_mul, mul_assoc]
  have hPspan_all : ∀ b ∈ Bset, ∃ c : Fin k → ℚ, P b = ∑ l : Fin k, Polynomial.C (c l) * S l := by
    intro b hb
    by_cases hPb0 : P b = 0
    · exact ⟨fun _ => 0, by simp [hPb0]⟩
    · have hbA : b ∈ A₀ := Finset.mem_filter.mpr ⟨hb, hPb0⟩
      have hrg : Set.range embA = (A₀ : Set ℕ) := Finset.range_orderEmbOfFin A₀ rfl
      have hb' : b ∈ Set.range embA := by rw [hrg]; exact hbA
      rcases Set.mem_range.mp hb' with ⟨u, hu⟩
      rw [← hu]
      by_cases hur : u.1 < r
      · exact hPspan_piv ⟨u.1, hur⟩
      · have hrew : embA u = embA ⟨r + (u.1 - r), by omega⟩ := by congr 1; ext; dsimp; omega
        rw [hrew]
        exact hPspan_rest ⟨u.1 - r, by omega⟩
  have hk1 : 1 ≤ k := by
    by_contra hk0
    have hk0' : k = 0 := by omega
    subst hk0'
    rcases hPnz with ⟨b₀, hb₀, hPb₀⟩
    rcases hPspan_all b₀ hb₀ with ⟨c, hc⟩
    simp at hc
    exact hPb₀ hc
  have hSdeg : ∀ i : Fin k, (S i).natDegree ≤ D := by
    intro i
    rcases Finset.mem_image.mp (hSmem i) with ⟨t, _, ht⟩
    rw [← ht]
    exact hPdeg _ (hA₀_sub (Finset.orderEmbOfFin_mem A₀ rfl _))
  exact ⟨k, S, hk1, hkT.trans hTrest_card, hSli, hSdeg, hPspan_all⟩

/-! ## Part 3: The Effective Finite-Cutoff Criterion (`paper.tex` eq. (13)) -/

/-- Prime primitive grid `Θ_p = {a / p : 1 ≤ a < p}`. -/
def primeGrid (p : ℕ) : Finset ℚ :=
  (Finset.Ico 1 p).image (fun a : ℕ => (a : ℚ) / (p : ℚ))

lemma primeGrid_card {p : ℕ} (hp : p.Prime) : (primeGrid p).card = p - 1 := by
  unfold primeGrid
  rw [Finset.card_image_of_injective]
  · simp [Nat.card_Ico]
  · intro a b hab
    have hpQ : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have : (a : ℚ) = (b : ℚ) := (div_left_inj' hpQ).mp hab
    exact_mod_cast this

lemma primeGrid_disjoint {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    Disjoint (primeGrid p) (primeGrid q) := by
  rw [Finset.disjoint_left]
  intro θ hθp hθq
  unfold primeGrid at hθp hθq
  rcases Finset.mem_image.mp hθp with ⟨a, ha, rfl⟩
  rcases Finset.mem_image.mp hθq with ⟨b, hb, heq⟩
  simp only [Finset.mem_Ico] at ha hb
  have hpQ : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hqQ : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
  have hcross : (b : ℚ) * (p : ℚ) = (a : ℚ) * (q : ℚ) := by
    have := (div_eq_div_iff hqQ hpQ).mp heq; linarith
  have hnat : b * p = a * q := by exact_mod_cast hcross
  have hdvd : p ∣ a * q := ⟨b, by linarith⟩
  rcases hp.dvd_mul.mp hdvd with hpa | hpq
  · have := Nat.le_of_dvd (by omega) hpa; omega
  · exact hne ((hq.dvd_iff_eq hp.ne_one).mp hpq).symm

private lemma coeff_comp_neg_X_rat (p : ℚ[X]) (k : ℕ) :
    (p.comp (-Polynomial.X)).coeff k = (-1 : ℚ) ^ k * p.coeff k := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.add_comp, Polynomial.coeff_add, Polynomial.coeff_add, hp, hq, mul_add]
  | monomial m a =>
    rw [Polynomial.monomial_comp, Polynomial.coeff_C_mul, neg_eq_neg_one_mul, mul_pow,
        show (-1 : ℚ[X]) ^ m = Polynomial.C ((-1 : ℚ) ^ m) by simp,
        Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_monomial]
    by_cases hmk : m = k
    · subst hmk; simp [mul_comm]
    · simp [hmk, Ne.symm hmk]

/-- Step 5–6 helper for `finite_cutoff_criterion`: construct the even integer-basis polynomials
`Ppoly` satisfying elimination, central zeros, tail zeros, and Siegel coefficient bounds. -/
private lemma finite_cutoff_siegel_polys {pMax r n T nHalf D_half CW : ℕ}
    (Bset Iset : Finset ℕ) (_hpMax : 2 ≤ pMax)
    (hBprime : ∀ p ∈ Bset, p.Prime ∧ p ≤ pMax)
    (hI_card : Iset.card = r) (hrK : r < Bset.card)
    (hn_pos : 0 < n) (hn_even : Even n) (hn_eq_half : n = 2 * nHalf) (hTn_ge : (n : ℝ) ≤ (T : ℝ))
    (W : Fin (Bset.card - r) → Fin Bset.card → ℤ) (detA : ℤ) (hdetA : detA ≠ 0)
    (hW_elim : ∀ (i : Fin r) (t : Fin (Bset.card - r)),
      ∑ j : Fin Bset.card, (((Bset.orderEmbOfFin rfl j : ℕ) : ℤ) ^ (Iset.orderEmbOfFin hI_card i : ℕ) - 1) * W t j = 0)
    (hW_diag : ∀ (t : Fin (Bset.card - r)) (s' : Fin (Bset.card - r)),
      W t ⟨r + s'.1, by omega⟩ = if t = s' then detA else 0)
    (hCW_pos : 0 < CW) (hW_le : ∀ t j, |W t j| ≤ (CW : ℤ))
    (hFM_lt : (T + nHalf) * (∑ p ∈ Bset, (p - 1)) < (Bset.card - r) * (D_half + 1)) :
    let Z := ∑ p ∈ Bset, (p - 1)
    let u := Bset.card - r
    let D := 2 * D_half
    let F_n := (T + nHalf) * Z
    let M_var := u * (D_half + 1)
    let Λstar : ℝ := (pMax : ℝ) * Real.log (pMax : ℝ) / ((pMax : ℝ) - 1)
    let Hreal : ℝ := (CW : ℝ) * (2 * Real.exp ((D : ℝ) * Λstar) * envelopeK n (T : ℝ) ^ (D / n + 1))
    let H_n : ℕ := Nat.ceil Hreal
    let L_bd : ℝ := ((M_var * H_n + 1 : ℕ) : ℝ) ^ ((F_n : ℝ) / ((M_var - F_n : ℕ) : ℝ))
    ∃ Ppoly : ℕ → ℚ[X],
      (∀ p ∈ Bset, ∃ c : ℕ → ℤ,
        Ppoly p = ∑ h ∈ Finset.range (D_half + 1), Polynomial.C (c h : ℚ) * basisE n (2 * h) ∧
        ∀ h < D_half + 1, |(c h : ℝ)| ≤ (u : ℝ) * (CW : ℝ) * L_bd) ∧
      (∀ p ∈ Bset, (Ppoly p).natDegree ≤ D) ∧
      (∀ p ∈ Bset, (Ppoly p).comp (-Polynomial.X) = Ppoly p) ∧
      (∃ p ∈ Bset, Ppoly p ≠ 0) ∧
      (∀ i ∈ Iset, ∑ p ∈ Bset, Polynomial.C (((p : ℤ) ^ i - 1 : ℤ) : ℚ) * Ppoly p = 0) ∧
      (∀ p ∈ Bset, ∀ θ ∈ primeGrid p, ∀ ν < T, (Ppoly p).eval ((ν : ℚ) + θ + (n : ℚ) / 2) = 0) ∧
      (∀ p ∈ Bset, ∀ θ ∈ primeGrid p, ∀ k ∈ Finset.Icc 1 n, (Ppoly p).eval (-(k : ℚ) + θ + (n : ℚ) / 2) = 0) := by
  intro Z u D F_n M_var Λstar Hreal H_n L_bd
  let K := Bset.card
  let embB := Bset.orderEmbOfFin rfl
  let embI := Iset.orderEmbOfFin hI_card
  let RowIdx := Σ j : Fin K, Fin ((embB j : ℕ) - 1) × Fin (T + nHalf)
  have hRowCard : Fintype.card RowIdx = F_n := by
    dsimp [RowIdx, F_n]
    rw [Fintype.card_sigma]
    simp only [Fintype.card_prod, Fintype.card_fin, ← Finset.sum_mul, mul_comm (T + nHalf) Z]
    congr 1
    dsimp [Z]
    refine Finset.sum_bij (fun j _ => (embB j : ℕ)) (fun j _ => Finset.orderEmbOfFin_mem Bset rfl j)
      (fun j₁ _ j₂ _ h => embB.injective h)
      (fun p hp => by
        have hrg : Set.range embB = (Bset : Set ℕ) := Finset.range_orderEmbOfFin Bset rfl
        have hp' : p ∈ Set.range embB := by rw [hrg]; exact hp
        rcases Set.mem_range.mp hp' with ⟨j, rfl⟩
        exact ⟨j, Finset.mem_univ j, rfl⟩)
      (fun _ _ => rfl)
  let eRow : Fin F_n ≃ RowIdx := (Fintype.equivFinOfCardEq hRowCard).symm
  let eCol : Fin M_var ≃ Fin u × Fin (D_half + 1) :=
    (finProdFinEquiv (m := u) (n := D_half + 1)).symm
  let rowNum : RowIdx → ℤ := fun ⟨j, a, q⟩ =>
    let p : ℕ := embB j
    if q.1 < nHalf then (-(q.1 + 1 : ℤ) + (nHalf : ℤ)) * (p : ℤ) + ((a.1 + 1 : ℕ) : ℤ)
    else (((q.1 - nHalf : ℕ) : ℤ) + (nHalf : ℤ)) * (p : ℤ) + ((a.1 + 1 : ℕ) : ℤ)
  let rowPoint : RowIdx → ℚ := fun rIdx =>
    (rowNum rIdx : ℚ) / ((embB rIdx.1 : ℕ) : ℚ)
  have hrowPoint_eq : ∀ rIdx : RowIdx,
      let p : ℕ := embB rIdx.1
      let θ : ℚ := ((rIdx.2.1.1 + 1 : ℕ) : ℚ) / (p : ℚ)
      rowPoint rIdx = if rIdx.2.2.1 < nHalf then
          -(((rIdx.2.2.1 + 1 : ℕ) : ℚ)) + θ + (n : ℚ) / 2
        else
          (((rIdx.2.2.1 - nHalf : ℕ) : ℚ)) + θ + (n : ℚ) / 2 := by
    intro ⟨j, a, q⟩
    dsimp [rowPoint, rowNum]
    have hpQ : ((embB j : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hBprime _ (Finset.orderEmbOfFin_mem Bset rfl j)).1.ne_zero
    have hnH : (n : ℚ) / 2 = (nHalf : ℚ) := by rw [hn_eq_half]; push_cast; ring
    rw [hnH]
    split_ifs <;> (push_cast; field_simp; ring)
  have hrowPoint_abs : ∀ rIdx : RowIdx, |(rowPoint rIdx : ℝ)| ≤ (T : ℝ) + (n : ℝ) / 2 := by
    intro rIdx
    have h := congr_arg (fun q : ℚ => (q : ℝ)) (hrowPoint_eq rIdx)
    rw [h]
    have hp_pos : (0 : ℝ) < ((embB rIdx.1 : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (hBprime _ (Finset.orderEmbOfFin_mem Bset rfl rIdx.1)).1.pos
    have hθ0 : (0 : ℝ) < (((rIdx.2.1.1 : ℝ) + 1) / ((embB rIdx.1 : ℕ) : ℝ)) := by positivity
    have hθ1 : (((rIdx.2.1.1 : ℝ) + 1) / ((embB rIdx.1 : ℕ) : ℝ)) < 1 := by
      rw [div_lt_one hp_pos]
      have hnat : rIdx.2.1.1 + 1 < (embB rIdx.1 : ℕ) := by
        have := rIdx.2.1.2
        have hp2 := (hBprime _ (Finset.orderEmbOfFin_mem Bset rfl rIdx.1)).1.two_le
        omega
      have hcast : ((rIdx.2.1.1 + 1 : ℕ) : ℝ) < ((embB rIdx.1 : ℕ) : ℝ) := by exact_mod_cast hnat
      push_cast at hcast
      exact hcast
    split_ifs with hq
    · push_cast
      have hq1 : ((rIdx.2.2.1 : ℝ) + 1) ≤ (n : ℝ) / 2 := by
        rw [hn_eq_half]; push_cast
        have hnat : rIdx.2.2.1 + 1 ≤ nHalf := by omega
        have hcast : ((rIdx.2.2.1 + 1 : ℕ) : ℝ) ≤ (nHalf : ℝ) := by exact_mod_cast hnat
        push_cast at hcast
        linarith
      rw [abs_le]; constructor <;> linarith [Nat.cast_nonneg (α := ℝ) T, Nat.cast_nonneg (α := ℝ) rIdx.2.2.1]
    · push_cast
      have hq1 : ((rIdx.2.2.1 - nHalf : ℕ) : ℝ) + 1 ≤ (T : ℝ) := by
        have hnat : rIdx.2.2.1 - nHalf + 1 ≤ T := by have := rIdx.2.2.2; omega
        have hcast : ((rIdx.2.2.1 - nHalf + 1 : ℕ) : ℝ) ≤ (T : ℝ) := by exact_mod_cast hnat
        push_cast at hcast
        linarith
      rw [abs_le]; constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (rIdx.2.2.1 - nHalf), Nat.cast_nonneg (α := ℝ) n]
  have hclear_entry : ∀ (rIdx : RowIdx) (h : Fin (D_half + 1)),
      ∃ z : ℤ, (rowClearMul (embB rIdx.1) D : ℚ) * (basisE n (2 * h.1)).eval (rowPoint rIdx) = (z : ℚ) := by
    intro rIdx h
    exact rowClearMul_clears_basisE hn_even (hBprime _ (Finset.orderEmbOfFin_mem Bset rfl rIdx.1)).1.pos
      (by have := h.2; omega) (rowNum rIdx)
  choose E_int hE_int using hclear_entry
  let A_mat : Fin F_n → Fin M_var → ℤ := fun i col =>
    let rIdx := eRow i
    let (t, h) := eCol col
    W t rIdx.1 * E_int rIdx h
  have hA_bound : ∀ i col, |A_mat i col| ≤ (H_n : ℤ) := by
    intro i col
    dsimp [A_mat]
    set rIdx := eRow i
    set p : ℕ := embB rIdx.1
    have hp_prime := (hBprime p (Finset.orderEmbOfFin_mem Bset rfl rIdx.1)).1
    have hp_le := (hBprime p (Finset.orderEmbOfFin_mem Bset rfl rIdx.1)).2
    have hE_abs : (|E_int rIdx (eCol col).2| : ℝ) ≤
        2 * Real.exp ((D : ℝ) * Λstar) * envelopeK n (T : ℝ) ^ (D / n + 1) := by
      have hEq := congr_arg (fun q : ℚ => (q : ℝ)) (hE_int rIdx (eCol col).2)
      have hev_eq : (((basisE n (2 * (eCol col).2.1)).eval (rowPoint rIdx) : ℚ) : ℝ) =
          ((basisE n (2 * (eCol col).2.1)).map (algebraMap ℚ ℝ)).eval (rowPoint rIdx : ℝ) :=
        (Polynomial.eval_map_apply (algebraMap ℚ ℝ) (rowPoint rIdx)).symm
      rw [Rat.cast_mul, Rat.cast_natCast, hev_eq, Rat.cast_intCast] at hEq
      rw [← hEq, abs_mul, abs_of_pos (Nat.cast_pos.mpr (rowClearMul_pos hp_prime.pos D))]
      have hrc_le : (rowClearMul p D : ℝ) ≤ Real.exp ((D : ℝ) * Λstar) := by
        rw [rowClearMul_prime hp_prime D]
        have hpos : (0 : ℝ) < ((p ^ D * p ^ (D / (p - 1)) : ℕ) : ℝ) :=
          Nat.cast_pos.mpr (Nat.mul_pos (Nat.pow_pos hp_prime.pos) (Nat.pow_pos hp_prime.pos))
        rw [← Real.exp_log hpos]
        apply Real.exp_le_exp.mpr
        push_cast
        rw [Real.log_mul (pow_ne_zero _ (Nat.cast_ne_zero.mpr hp_prime.ne_zero))
            (pow_ne_zero _ (Nat.cast_ne_zero.mpr hp_prime.ne_zero)), Real.log_pow, Real.log_pow]
        have hp2R : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
        have hdiv : ((D / (p - 1) : ℕ) : ℝ) ≤ (D : ℝ) / ((p : ℝ) - 1) := by
          have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
          rw [le_div_iff₀ hp1]
          have hnat : (D / (p - 1)) * (p - 1) ≤ D := Nat.div_mul_le_self D (p - 1)
          have hcast : ((D / (p - 1) : ℕ) : ℝ) * (((p - 1 : ℕ) : ℝ)) ≤ (D : ℝ) := by exact_mod_cast hnat
          rwa [Nat.cast_sub hp_prime.one_le, Nat.cast_one] at hcast
        have hlogp0 : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp_prime.one_le)
        have hmono := mul_log_div_sub_one_le (by exact_mod_cast hp_prime.one_lt : (1 : ℝ) < (p : ℝ))
          (by exact_mod_cast hp_le : (p : ℝ) ≤ (pMax : ℝ))
        have hsum_le : (D : ℝ) * Real.log (p : ℝ) + ((D / (p - 1) : ℕ) : ℝ) * Real.log (p : ℝ) ≤
            (D : ℝ) * ((p : ℝ) * Real.log (p : ℝ) / ((p : ℝ) - 1)) := by
          have h1 := mul_le_mul_of_nonneg_right hdiv hlogp0
          have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
          have h2 : (D : ℝ) * Real.log (p : ℝ) + (D : ℝ) / ((p : ℝ) - 1) * Real.log (p : ℝ) =
              (D : ℝ) * ((p : ℝ) * Real.log (p : ℝ) / ((p : ℝ) - 1)) := by field_simp; ring
          linarith
        exact hsum_le.trans (mul_le_mul_of_nonneg_left hmono (Nat.cast_nonneg D))
      have hbasis_le : |((basisE n (2 * (eCol col).2.1)).map (algebraMap ℚ ℝ)).eval (rowPoint rIdx : ℝ)| ≤
          2 * envelopeK n (T : ℝ) ^ (D / n + 1) := by
        have h1 := abs_basisE_le_two_envelopeK_pow (j := 2 * (eCol col).2.1) hn_pos hTn_ge (hrowPoint_abs rIdx)
        refine h1.trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)
        exact pow_le_pow_right₀ (one_le_envelopeK n (Nat.cast_nonneg T))
          (Nat.add_le_add_right (Nat.div_le_div_right (by have := (eCol col).2.2; omega)) 1)
      have hprod := mul_le_mul hrc_le hbasis_le (abs_nonneg _) (by positivity)
      linarith
    have hW_abs : (|W (eCol col).1 rIdx.1| : ℝ) ≤ (CW : ℝ) := by exact_mod_cast hW_le (eCol col).1 rIdx.1
    have hprodR : (|W (eCol col).1 rIdx.1 * E_int rIdx (eCol col).2| : ℝ) ≤ Hreal := by
      rw [abs_mul]
      dsimp [Hreal]
      exact mul_le_mul hW_abs hE_abs (by positivity) (by positivity)
    have hceil := hprodR.trans (Nat.le_ceil Hreal)
    exact_mod_cast hceil
  rcases siegel_pigeonhole_int hFM_lt A_mat hA_bound with ⟨xVec, hx_ne, hx_bd, hx_ker⟩
  let Ppoly : ℕ → ℚ[X] := fun p =>
    if hp : p ∈ Bset then
      let j : Fin K := (Bset.orderIsoOfFin rfl).symm ⟨p, hp⟩
      ∑ h : Fin (D_half + 1),
        Polynomial.C ((∑ t : Fin u, W t j * xVec (eCol.symm (t, h)) : ℤ) : ℚ) * basisE n (2 * h.1)
    else 0
  have hP_emb : ∀ j : Fin K,
      Ppoly (embB j) = ∑ h : Fin (D_half + 1),
        Polynomial.C ((∑ t : Fin u, W t j * xVec (eCol.symm (t, h)) : ℤ) : ℚ) * basisE n (2 * h.1) := by
    intro j
    have hj_mem : embB j ∈ Bset := Finset.orderEmbOfFin_mem Bset rfl j
    dsimp [Ppoly]
    simp only [hj_mem, ↓reduceDIte]
    have hsym : (Bset.orderIsoOfFin rfl).symm ⟨embB j, hj_mem⟩ = j := by
      apply (Bset.orderIsoOfFin rfl).injective
      apply Subtype.ext
      simp [embB]
    rw [hsym]
  have hP_basis : ∀ p ∈ Bset, ∃ c : ℕ → ℤ,
      Ppoly p = ∑ h ∈ Finset.range (D_half + 1), Polynomial.C (c h : ℚ) * basisE n (2 * h) ∧
      ∀ h < D_half + 1, |(c h : ℝ)| ≤ (u : ℝ) * (CW : ℝ) * L_bd := by
    intro p hp
    have hrg : Set.range embB = (Bset : Set ℕ) := Finset.range_orderEmbOfFin Bset rfl
    have hp' : p ∈ Set.range embB := by rw [hrg]; exact hp
    rcases Set.mem_range.mp hp' with ⟨j, rfl⟩
    refine ⟨fun h => if hh : h < D_half + 1 then ∑ t : Fin u, W t j * xVec (eCol.symm (t, ⟨h, hh⟩)) else 0, ?_, ?_⟩
    · rw [hP_emb j, ← Fin.sum_univ_eq_sum_range]
      apply Finset.sum_congr rfl; intro h _; simp [h.2]
    · intro h hh
      simp only [hh, ↓reduceDIte]
      push_cast
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc
        ∑ t : Fin u, |(W t j : ℝ) * (xVec (eCol.symm (t, ⟨h, hh⟩)) : ℝ)|
          ≤ ∑ _t : Fin u, (CW : ℝ) * L_bd := by
              apply Finset.sum_le_sum; intro t _
              rw [abs_mul]
              exact mul_le_mul (by exact_mod_cast hW_le t j) (hx_bd _) (abs_nonneg _) (by positivity)
        _ = (u : ℝ) * (CW : ℝ) * L_bd := by simp [mul_assoc]
  have hdegE_all : ∀ h : ℕ, (basisE n (2 * h)).natDegree = 2 * h ∧ (basisE n (2 * h)).coeff (2 * h) ≠ 0 := by
    intro h
    have hq_deg : ∀ m : ℕ, (choosePolyQ m).natDegree = m := by
      intro m
      unfold choosePolyQ
      rw [Polynomial.natDegree_C_mul (one_div_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)))]
      unfold fallingPolyQ
      rw [Polynomial.natDegree_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_sub_C _)]
      rw [Finset.sum_congr rfl (fun (i : ℕ) _ => Polynomial.natDegree_X_sub_C (i : ℚ))]
      simp
    have hcomp_deg : ∀ m : ℕ, ((choosePolyQ m).comp (Polynomial.X + Polynomial.C ((n : ℚ) / 2))).natDegree = m := by
      intro m
      rw [Polynomial.natDegree_comp, hq_deg m, Polynomial.natDegree_X_add_C, mul_one]
    have hfac1_ne : ((choosePolyQ n).comp (Polynomial.X + Polynomial.C ((n : ℚ) / 2))) ^ (2 * h / n) ≠ 0 := by
      apply pow_ne_zero
      intro h0
      have := hcomp_deg n
      rw [h0, Polynomial.natDegree_zero] at this
      omega
    have hfac2_ne : (choosePolyQ (2 * h % n)).comp (Polynomial.X + Polynomial.C ((n : ℚ) / 2)) ≠ 0 := by
      intro hcz
      have hnz : choosePolyQ (2 * h % n) ≠ 0 := by
        unfold choosePolyQ
        exact mul_ne_zero (Polynomial.C_ne_zero.mpr (one_div_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))))
          (monic_fallingPolyQ _).ne_zero
      have hinv := congr_arg (fun p : ℚ[X] => p.comp (Polynomial.X - Polynomial.C ((n : ℚ) / 2))) hcz
      rw [Polynomial.comp_assoc, Polynomial.zero_comp] at hinv
      have hcancel : (Polynomial.X + Polynomial.C ((n : ℚ) / 2)).comp (Polynomial.X - Polynomial.C ((n : ℚ) / 2)) = Polynomial.X := by
        simp
      rw [hcancel, Polynomial.comp_X] at hinv
      exact hnz hinv
    have hVdeg : (basisV n (2 * h)).natDegree = 2 * h := by
      simp only [basisV, hn_pos.ne', ↓reduceIte]
      rw [Polynomial.natDegree_mul hfac1_ne hfac2_ne, Polynomial.natDegree_pow, hcomp_deg n, hcomp_deg (2 * h % n)]
      have hdiv := Nat.div_add_mod (2 * h) n
      linarith
    have hVnz : basisV n (2 * h) ≠ 0 := by
      simp only [basisV, hn_pos.ne', ↓reduceIte]
      exact mul_ne_zero hfac1_ne hfac2_ne
    have hcoeff_even : (basisE n (2 * h)).coeff (2 * h) = 2 * (basisV n (2 * h)).coeff (2 * h) := by
      unfold basisE
      rw [Polynomial.coeff_add, coeff_comp_neg_X_rat, Even.neg_one_pow (even_two_mul h), one_mul]
      ring
    have hcoeff_ne : (basisE n (2 * h)).coeff (2 * h) ≠ 0 := by
      rw [hcoeff_even]
      refine mul_ne_zero two_ne_zero ?_
      have hlc : (basisV n (2 * h)).coeff (2 * h) = (basisV n (2 * h)).leadingCoeff := by
        rw [Polynomial.leadingCoeff, hVdeg]
      rw [hlc]
      exact Polynomial.leadingCoeff_ne_zero.mpr hVnz
    have hle : (basisE n (2 * h)).natDegree ≤ 2 * h := by
      unfold basisE
      refine (Polynomial.natDegree_add_le _ _).trans (max_le hVdeg.le ?_)
      exact Polynomial.natDegree_comp_le.trans (by rw [Polynomial.natDegree_neg, Polynomial.natDegree_X, mul_one, hVdeg])
    exact ⟨le_antisymm hle (Polynomial.le_natDegree_of_ne_zero hcoeff_ne), hcoeff_ne⟩
  have hP_deg : ∀ p ∈ Bset, (Ppoly p).natDegree ≤ D := by
    intro p hp
    rcases hP_basis p hp with ⟨c, hPb, _⟩
    rw [hPb]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ (fun h hh => ?_)
    have hlt : h < D_half + 1 := Finset.mem_range.mp hh
    refine (Polynomial.natDegree_mul_le).trans ?_
    rw [Polynomial.natDegree_C, zero_add, (hdegE_all h).1]
    dsimp [D]; omega
  have hP_even : ∀ p ∈ Bset, (Ppoly p).comp (-Polynomial.X) = Ppoly p := by
    intro p hp
    rcases hP_basis p hp with ⟨c, hPb, _⟩
    rw [hPb, Polynomial.sum_comp]
    apply Finset.sum_congr rfl
    intro h _
    rw [Polynomial.mul_comp, Polynomial.C_comp, basisE_even]
  have hP_nz : ∃ p ∈ Bset, Ppoly p ≠ 0 := by
    have hex : ∃ col : Fin M_var, xVec col ≠ 0 := by
      by_contra h
      push Not at h
      exact hx_ne (funext h)
    rcases hex with ⟨col, hcol⟩
    let t : Fin u := (eCol col).1
    let j : Fin K := ⟨r + t.1, by omega⟩
    refine ⟨embB j, Finset.orderEmbOfFin_mem Bset rfl j, ?_⟩
    rw [hP_emb j]
    have hdiag_term : ∀ h : Fin (D_half + 1),
        ∑ t' : Fin u, W t' j * xVec (eCol.symm (t', h)) = detA * xVec (eCol.symm (t, h)) := by
      intro h
      have h1 : ∀ t' : Fin u, W t' j * xVec (eCol.symm (t', h)) =
          if t' = t then detA * xVec (eCol.symm (t, h)) else 0 := by
        intro t'
        have hw := hW_diag t' t
        change W t' j = if t' = t then detA else 0 at hw
        rw [hw]
        by_cases ht : t' = t
        · subst ht; simp
        · simp [ht]
      rw [Finset.sum_congr rfl (fun t' _ => h1 t'), Finset.sum_ite_eq']
      simp
    simp_rw [hdiag_term]
    have hdegE_eq : ∀ h : Fin (D_half + 1),
        (basisE n (2 * h.1)).natDegree = 2 * h.1 ∧ (basisE n (2 * h.1)).coeff (2 * h.1) ≠ 0 :=
      fun h => hdegE_all h.1
    intro hsum0
    have hcoeff_zero : ∀ h : Fin (D_half + 1), detA * xVec (eCol.symm (t, h)) = 0 := by
      have hdown : ∀ k : ℕ, ∀ h : Fin (D_half + 1), D_half - h.1 < k → detA * xVec (eCol.symm (t, h)) = 0 := by
        intro k
        induction k with
        | zero => intro _ hk; omega
        | succ k ih =>
          intro h hk
          have hcm := congr_arg (fun p : ℚ[X] => p.coeff (2 * h.1)) hsum0
          simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_zero] at hcm
          have hterm_eq : ∀ h' : Fin (D_half + 1),
              ((detA * xVec (eCol.symm (t, h')) : ℤ) : ℚ) * (basisE n (2 * h'.1)).coeff (2 * h.1) =
              if h' = h then ((detA * xVec (eCol.symm (t, h)) : ℤ) : ℚ) * (basisE n (2 * h.1)).coeff (2 * h.1) else 0 := by
            intro h'
            by_cases heq : h' = h
            · subst heq; simp
            · simp only [heq, ↓reduceIte]
              rcases lt_or_gt_of_ne (fun hval => heq (Fin.ext hval)) with hlt | hgt
              · have hdeg_lt : (basisE n (2 * h'.1)).natDegree < 2 * h.1 := by rw [(hdegE_eq h').1]; omega
                rw [Polynomial.coeff_eq_zero_of_natDegree_lt hdeg_lt, mul_zero]
              · have h0 := ih h' (by omega)
                rw [h0, Int.cast_zero, zero_mul]
          rw [Finset.sum_congr rfl (fun h' _ => hterm_eq h'), Finset.sum_ite_eq'] at hcm
          simp only [Finset.mem_univ, ↓reduceIte] at hcm
          have hq0 : ((detA * xVec (eCol.symm (t, h)) : ℤ) : ℚ) = 0 :=
            (mul_eq_zero.mp hcm).resolve_right (hdegE_eq h).2
          exact_mod_cast hq0
      intro h; exact hdown (D_half + 1) h (by omega)
    have h0 := hcoeff_zero (eCol col).2
    have hx0 : xVec (eCol.symm (t, (eCol col).2)) = 0 := (mul_eq_zero.mp h0).resolve_left hdetA
    rw [show (t, (eCol col).2) = eCol col from rfl, eCol.symm_apply_apply] at hx0
    exact hcol hx0
  have hP_elim : ∀ i ∈ Iset, ∑ p ∈ Bset, Polynomial.C (((p : ℤ) ^ i - 1 : ℤ) : ℚ) * Ppoly p = 0 := by
    intro i hi
    have hrg : Set.range embI = (Iset : Set ℕ) := Finset.range_orderEmbOfFin Iset hI_card
    have hi' : i ∈ Set.range embI := by rw [hrg]; exact hi
    rcases Set.mem_range.mp hi' with ⟨idxI, rfl⟩
    have hbij : ∑ p ∈ Bset, Polynomial.C (((p : ℤ) ^ (embI idxI : ℕ) - 1 : ℤ) : ℚ) * Ppoly p =
        ∑ j : Fin K, Polynomial.C ((((embB j : ℕ) : ℤ) ^ (embI idxI : ℕ) - 1 : ℤ) : ℚ) * Ppoly (embB j) := by
      symm
      refine Finset.sum_bij (fun j _ => (embB j : ℕ)) (fun j _ => Finset.orderEmbOfFin_mem Bset rfl j)
        (fun j₁ _ j₂ _ h => embB.injective h)
        (fun p hp => by
          have hrgB : Set.range embB = (Bset : Set ℕ) := Finset.range_orderEmbOfFin Bset rfl
          have hp' : p ∈ Set.range embB := by rw [hrgB]; exact hp
          rcases Set.mem_range.mp hp' with ⟨j, rfl⟩
          exact ⟨j, Finset.mem_univ j, rfl⟩)
        (fun _ _ => rfl)
    rw [hbij]
    simp_rw [hP_emb, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero (fun h _ => ?_)
    have hinner : ∑ j : Fin K, Polynomial.C ((((embB j : ℕ) : ℤ) ^ (embI idxI : ℕ) - 1 : ℤ) : ℚ) *
        (Polynomial.C ((∑ t : Fin u, W t j * xVec (eCol.symm (t, h)) : ℤ) : ℚ) * basisE n (2 * h.1)) =
        Polynomial.C (((∑ t : Fin u, (∑ j : Fin K, (((embB j : ℕ) : ℤ) ^ (embI idxI : ℕ) - 1) * W t j) *
          xVec (eCol.symm (t, h)) : ℤ) : ℚ)) * basisE n (2 * h.1) := by
      simp_rw [← mul_assoc, ← Polynomial.C_mul, ← Finset.sum_mul, ← map_sum]
      congr 2
      push_cast
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro t _
      apply Finset.sum_congr rfl; intro j _
      ring
    rw [hinner]
    have hzero : ∑ t : Fin u, (∑ j : Fin K, (((embB j : ℕ) : ℤ) ^ (embI idxI : ℕ) - 1) * W t j) *
        xVec (eCol.symm (t, h)) = 0 :=
      Finset.sum_eq_zero (fun t _ => by rw [hW_elim idxI t, zero_mul])
    rw [hzero, Int.cast_zero, map_zero, zero_mul]
  have hP_row_zero : ∀ rIdx : RowIdx, (Ppoly (embB rIdx.1)).eval (rowPoint rIdx) = 0 := by
    intro rIdx
    have hker := hx_ker (eRow.symm rIdx)
    have hkerQ : ((∑ col : Fin M_var, A_mat (eRow.symm rIdx) col * xVec col : ℤ) : ℚ) = 0 := by
      rw [hker, Int.cast_zero]
    have hrc_ne : (rowClearMul (embB rIdx.1) D : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (rowClearMul_pos (hBprime _ (Finset.orderEmbOfFin_mem Bset rfl rIdx.1)).1.pos D).ne'
    have hmul_eq : (rowClearMul (embB rIdx.1) D : ℚ) * (Ppoly (embB rIdx.1)).eval (rowPoint rIdx) =
        ((∑ col : Fin M_var, A_mat (eRow.symm rIdx) col * xVec col : ℤ) : ℚ) := by
      rw [hP_emb rIdx.1, Polynomial.eval_finsetSum, Finset.mul_sum]
      have hreidx : ∑ col : Fin M_var, ((A_mat (eRow.symm rIdx) col * xVec col : ℤ) : ℚ) =
          ∑ th : Fin u × Fin (D_half + 1),
            ((W th.1 rIdx.1 * E_int rIdx th.2 * xVec (eCol.symm th) : ℤ) : ℚ) := by
        refine Finset.sum_bij (fun col _ => eCol col) (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => eCol.injective h)
          (fun th _ => ⟨eCol.symm th, Finset.mem_univ _, eCol.apply_symm_apply th⟩)
          (fun col _ => by dsimp [A_mat]; rw [eRow.apply_symm_apply, eCol.symm_apply_apply])
      rw [Int.cast_sum, hreidx, Fintype.sum_prod_type_right]
      apply Finset.sum_congr rfl
      intro h _
      rw [Polynomial.eval_mul, Polynomial.eval_C]
      have hE := hE_int rIdx h
      push_cast
      rw [Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t _
      linear_combination (W t rIdx.1 : ℚ) * (xVec (eCol.symm (t, h)) : ℚ) * hE
    rw [hkerQ] at hmul_eq
    exact (mul_eq_zero.mp hmul_eq).resolve_left hrc_ne
  have hP_tail_zero : ∀ p ∈ Bset, ∀ θ ∈ primeGrid p, ∀ ν < T,
      (Ppoly p).eval ((ν : ℚ) + θ + (n : ℚ) / 2) = 0 := by
    intro p hp θ hθ ν hν
    have hrg : Set.range embB = (Bset : Set ℕ) := Finset.range_orderEmbOfFin Bset rfl
    have hp' : p ∈ Set.range embB := by rw [hrg]; exact hp
    rcases Set.mem_range.mp hp' with ⟨j, rfl⟩
    rcases Finset.mem_image.mp hθ with ⟨a, ha, rfl⟩
    simp only [Finset.mem_Ico] at ha
    let rIdx : RowIdx := ⟨j, ⟨a - 1, by omega⟩, ⟨nHalf + ν, by omega⟩⟩
    have hpt := hrowPoint_eq rIdx
    dsimp only [rIdx] at hpt
    have hge : ¬(nHalf + ν < nHalf) := by omega
    simp only [hge, ↓reduceIte, Nat.add_sub_cancel_left] at hpt
    have ha1 : a - 1 + 1 = a := by omega
    rw [ha1] at hpt
    have hz := hP_row_zero rIdx
    rwa [hpt] at hz
  have hP_central_zero : ∀ p ∈ Bset, ∀ θ ∈ primeGrid p, ∀ k ∈ Finset.Icc 1 n,
      (Ppoly p).eval (-(k : ℚ) + θ + (n : ℚ) / 2) = 0 := by
    intro p hp θ hθ k hk
    simp only [Finset.mem_Icc] at hk
    have hrg : Set.range embB = (Bset : Set ℕ) := Finset.range_orderEmbOfFin Bset rfl
    have hp' : p ∈ Set.range embB := by rw [hrg]; exact hp
    rcases Set.mem_range.mp hp' with ⟨j, rfl⟩
    rcases Finset.mem_image.mp hθ with ⟨a, ha, rfl⟩
    simp only [Finset.mem_Ico] at ha
    by_cases hkH : k ≤ nHalf
    · let rIdx : RowIdx := ⟨j, ⟨a - 1, by omega⟩, ⟨k - 1, by omega⟩⟩
      have hpt := hrowPoint_eq rIdx
      dsimp only [rIdx] at hpt
      have hlt : k - 1 < nHalf := by omega
      simp only [hlt, ↓reduceIte] at hpt
      have ha1 : a - 1 + 1 = a := by omega
      have hk1 : k - 1 + 1 = k := by omega
      rw [ha1, hk1] at hpt
      have hz := hP_row_zero rIdx
      rwa [hpt] at hz
    · let k' : ℕ := n + 1 - k
      let a' : ℕ := (embB j : ℕ) - a
      let rIdx : RowIdx := ⟨j, ⟨a' - 1, by omega⟩, ⟨k' - 1, by omega⟩⟩
      have hpt := hrowPoint_eq rIdx
      dsimp only [rIdx] at hpt
      have hlt : k' - 1 < nHalf := by omega
      simp only [hlt, ↓reduceIte] at hpt
      have ha'1 : a' - 1 + 1 = a' := by omega
      have hk'1' : k' - 1 + 1 = k' := by omega
      rw [ha'1, hk'1'] at hpt
      have hneg_eq : -(-(k : ℚ) + (a : ℚ) / ((embB j : ℕ) : ℚ) + (n : ℚ) / 2) = rowPoint rIdx := by
        rw [hpt]
        have hpQ : ((embB j : ℕ) : ℚ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (hBprime _ (Finset.orderEmbOfFin_mem Bset rfl j)).1.ne_zero
        dsimp [k', a']
        rw [Nat.cast_sub (by omega : k ≤ n + 1), Nat.cast_sub (by omega : a ≤ (embB j : ℕ))]
        push_cast; field_simp; ring
      have hev := congr_arg (fun q : ℚ[X] => q.eval (-(k : ℚ) + (a : ℚ) / ((embB j : ℕ) : ℚ) + (n : ℚ) / 2))
        (hP_even (embB j) (Finset.orderEmbOfFin_mem Bset rfl j))
      rw [Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X, hneg_eq, hP_row_zero rIdx] at hev
      exact hev.symm
  exact ⟨Ppoly, hP_basis, hP_deg, hP_even, hP_nz, hP_elim, hP_tail_zero, hP_central_zero⟩

/-- Step 10 helper for `finite_cutoff_criterion`: tail upper bound on `|zetaLinearForm|`
with opaque `L_bd` so the main proof never unfolds the Siegel height expression. -/
private lemma finite_cutoff_tail_bound {s n T D_half D u CW j : ℕ}
    (Bset : Finset ℕ) (Ppoly : ℕ → ℚ[X])
    (hs3 : 3 ≤ s) (hn_pos : 0 < n) (hTn_ge : (n : ℝ) ≤ (T : ℝ)) (hD_eq : D = 2 * D_half)
    (hΘ_rg : ∀ p ∈ Bset, ∀ θ ∈ primeGrid p, (0 : ℚ) < θ ∧ θ ≤ 1)
    {L_bd expDecay : ℝ} (hLbd_nonneg : 0 ≤ L_bd) (hdec_pos : 0 < expDecay)
    (hexp_le : ((D / n + 1 : ℕ) : ℝ) + ((j / n + 1 : ℕ) : ℝ) ≤ (s : ℝ) - expDecay)
    (hP_basis_bd : ∀ p ∈ Bset, ∃ c : ℕ → ℤ,
      Ppoly p = ∑ h ∈ Finset.range (D_half + 1), Polynomial.C (c h : ℚ) * basisE n (2 * h) ∧
      ∀ h < D_half + 1, |(c h : ℝ)| ≤ (u : ℝ) * (CW : ℝ) * L_bd)
    (hP_tail_zero : ∀ p ∈ Bset, ∀ θ ∈ primeGrid p, ∀ ν < T,
      (Ppoly p).eval ((ν : ℚ) + θ + (n : ℚ) / 2) = 0) :
    |zetaLinearForm n s Bset primeGrid Ppoly (basisV n j)| ≤
      4 * ((D_half + 1 : ℕ) : ℝ) * (u : ℝ) * (CW : ℝ) * L_bd *
      envelopeK n (T : ℝ) ^ (-expDecay) * (∑ p ∈ Bset, ∑ θ ∈ primeGrid p, hurwitzZetaNat s (θ : ℝ)) := by
  have hn_posR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hKT_pos : 0 < envelopeK n (T : ℝ) := envelopeK_pos n (lt_of_lt_of_le hn_posR hTn_ge)
  unfold zetaLinearForm
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun p hp => ?_))
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun θ hθ => ?_))
  have hθ_pos : (0 : ℝ) < (θ : ℝ) := by exact_mod_cast (hΘ_rg p hp θ hθ).1
  rcases hP_basis_bd p hp with ⟨cp, hP_eq, hcp_bd⟩
  have hterm_le : ∀ ν : ℕ,
      |commonKernel n s ((ν : ℝ) + (θ : ℝ)) *
        ((Ppoly p).map (algebraMap ℚ ℝ)).eval ((ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2) *
        (((basisV n j).map (algebraMap ℚ ℝ)).eval ((ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2) +
         ((basisV n j).map (algebraMap ℚ ℝ)).eval (-((ν : ℝ) + (θ : ℝ)) - (n : ℝ) / 2))| ≤
      (4 * ((D_half + 1 : ℕ) : ℝ) * (u : ℝ) * (CW : ℝ) * L_bd * envelopeK n (T : ℝ) ^ (-expDecay)) *
        (1 / ((ν : ℝ) + (θ : ℝ)) ^ s) := by
    intro ν
    by_cases hνT : ν < T
    · have h0q := hP_tail_zero p hp θ hθ ν hνT
      have h0r : ((Ppoly p).map (algebraMap ℚ ℝ)).eval ((ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2) = 0 := by
        have harg : ((ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2) = algebraMap ℚ ℝ ((ν : ℚ) + θ + (n : ℚ) / 2) := by
          simp [eq_ratCast]
        rw [harg, Polynomial.eval_map_apply, h0q, map_zero]
      rw [h0r, mul_zero, zero_mul, abs_zero]
      positivity
    · push Not at hνT
      set t : ℝ := (ν : ℝ) + (θ : ℝ)
      have ht_ge_T : (T : ℝ) ≤ t := by
        dsimp [t]
        have hTν : (T : ℝ) ≤ (ν : ℝ) := by exact_mod_cast hνT
        linarith
      have ht_ge_n : (n : ℝ) ≤ t := hTn_ge.trans ht_ge_T
      have ht_pos : 0 < t := lt_of_lt_of_le hn_posR ht_ge_n
      have hK_ge1 : 1 ≤ envelopeK n t := one_le_envelopeK n ht_pos.le
      have hK_mono : envelopeK n (T : ℝ) ≤ envelopeK n t :=
        envelopeK_mono (lt_of_lt_of_le hn_posR hTn_ge) ht_ge_T
      have hP_le : |((Ppoly p).map (algebraMap ℚ ℝ)).eval (t + (n : ℝ) / 2)| ≤
          2 * ((D_half + 1 : ℕ) : ℝ) * (u : ℝ) * (CW : ℝ) * L_bd * envelopeK n t ^ (D / n + 1) := by
        rw [hP_eq, Polynomial.map_sum, Polynomial.eval_finsetSum]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc
          ∑ h ∈ Finset.range (D_half + 1), |((Polynomial.C (cp h : ℚ) *
              basisE n (2 * h)).map (algebraMap ℚ ℝ)).eval (t + (n : ℝ) / 2)|
            ≤ ∑ _h ∈ Finset.range (D_half + 1), ((u : ℝ) * (CW : ℝ) * L_bd) * (2 * envelopeK n t ^ (D / n + 1)) := by
                apply Finset.sum_le_sum
                intro h hh
                simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_mul, Polynomial.eval_C,
                  eq_ratCast, Rat.cast_intCast, abs_mul]
                have hc_le : |(cp h : ℝ)| ≤ (u : ℝ) * (CW : ℝ) * L_bd := hcp_bd h (Finset.mem_range.mp hh)
                have hb_le : |((basisE n (2 * h)).map (algebraMap ℚ ℝ)).eval (t + (n : ℝ) / 2)| ≤
                    2 * envelopeK n t ^ (D / n + 1) := by
                  have h1 := abs_basisE_le_two_envelopeK_pow (j := 2 * h) hn_pos ht_ge_n
                    (by rw [abs_of_pos (by positivity : 0 < t + (n : ℝ) / 2)])
                  refine h1.trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)
                  exact pow_le_pow_right₀ hK_ge1 (Nat.add_le_add_right (Nat.div_le_div_right (by have := Finset.mem_range.mp hh; omega)) 1)
                exact mul_le_mul hc_le hb_le (abs_nonneg _) (by positivity)
          _ = 2 * ((D_half + 1 : ℕ) : ℝ) * (u : ℝ) * (CW : ℝ) * L_bd * envelopeK n t ^ (D / n + 1) := by
                simp; ring
      have hV_le : |((basisV n j).map (algebraMap ℚ ℝ)).eval (t + (n : ℝ) / 2) +
          ((basisV n j).map (algebraMap ℚ ℝ)).eval (-t - (n : ℝ) / 2)| ≤
          2 * envelopeK n t ^ (j / n + 1) := by
        have h1 := abs_basisV_le_envelopeK_pow (j := j) (x := t + (n : ℝ) / 2) hn_pos ht_ge_n
          (by rw [abs_of_pos (by positivity : 0 < t + (n : ℝ) / 2)])
        have h2 := abs_basisV_le_envelopeK_pow (j := j) (x := -t - (n : ℝ) / 2) hn_pos ht_ge_n
          (by rw [show -t - (n : ℝ) / 2 = -(t + (n : ℝ) / 2) by ring, abs_neg, abs_of_pos (by positivity)])
        calc
          _ ≤ |((basisV n j).map (algebraMap ℚ ℝ)).eval (t + (n : ℝ) / 2)| +
              |((basisV n j).map (algebraMap ℚ ℝ)).eval (-t - (n : ℝ) / 2)| := abs_add_le _ _
          _ ≤ _ := by linarith
      have hK_pow : (envelopeK n t ^ s)⁻¹ * envelopeK n t ^ (D / n + 1) * envelopeK n t ^ (j / n + 1) ≤
          envelopeK n (T : ℝ) ^ (-expDecay) := by
        have hKt_pos : 0 < envelopeK n t := envelopeK_pos n ht_pos
        have h1 : (envelopeK n t ^ s)⁻¹ * envelopeK n t ^ (D / n + 1) * envelopeK n t ^ (j / n + 1) =
            envelopeK n t ^ (((D / n + 1 : ℕ) : ℝ) + ((j / n + 1 : ℕ) : ℝ) - (s : ℝ)) := by
          rw [← Real.rpow_natCast (envelopeK n t) s, ← Real.rpow_neg hKt_pos.le,
              ← Real.rpow_natCast (envelopeK n t) (D / n + 1),
              ← Real.rpow_natCast (envelopeK n t) (j / n + 1),
              ← Real.rpow_add hKt_pos, ← Real.rpow_add hKt_pos]
          congr 1; ring
        rw [h1]
        have h2 : envelopeK n t ^ (((D / n + 1 : ℕ) : ℝ) + ((j / n + 1 : ℕ) : ℝ) - (s : ℝ)) ≤
            envelopeK n t ^ (-expDecay) :=
          Real.rpow_le_rpow_of_exponent_le hK_ge1 (by linarith)
        refine h2.trans ?_
        rw [Real.rpow_neg hKt_pos.le, Real.rpow_neg hKT_pos.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hKT_pos _)
          (Real.rpow_le_rpow hKT_pos.le hK_mono hdec_pos.le)
      have hkern_eq := commonKernel_eq_inv_envelopeK n s ht_pos
      have hkern_pos : 0 < commonKernel n s t := (commonKernel_le_pow_inv n s ht_pos).1
      rw [abs_mul, abs_mul, abs_of_pos hkern_pos, hkern_eq, mul_assoc]
      have hprod1 := mul_le_mul hP_le hV_le (abs_nonneg _) (by positivity)
      have hprod2 := mul_le_mul_of_nonneg_left hprod1 (by positivity : 0 ≤ (t ^ s)⁻¹ * (envelopeK n t ^ s)⁻¹)
      refine hprod2.trans ?_
      have hre : (t ^ s)⁻¹ * (envelopeK n t ^ s)⁻¹ *
          (2 * ((D_half + 1 : ℕ) : ℝ) * (u : ℝ) * (CW : ℝ) * L_bd * envelopeK n t ^ (D / n + 1) *
            (2 * envelopeK n t ^ (j / n + 1))) =
          (4 * ((D_half + 1 : ℕ) : ℝ) * (u : ℝ) * (CW : ℝ) * L_bd * (1 / t ^ s)) *
            ((envelopeK n t ^ s)⁻¹ * envelopeK n t ^ (D / n + 1) * envelopeK n t ^ (j / n + 1)) := by ring
      rw [hre]
      calc
        _ ≤ (4 * ((D_half + 1 : ℕ) : ℝ) * (u : ℝ) * (CW : ℝ) * L_bd * (1 / t ^ s)) *
              envelopeK n (T : ℝ) ^ (-expDecay) :=
            mul_le_mul_of_nonneg_left hK_pow (by positivity)
        _ = _ := by ring
  set g : ℕ → ℝ := fun ν =>
    commonKernel n s ((ν : ℝ) + (θ : ℝ)) *
      ((Ppoly p).map (algebraMap ℚ ℝ)).eval ((ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2) *
      (((basisV n j).map (algebraMap ℚ ℝ)).eval ((ν : ℝ) + (θ : ℝ) + (n : ℝ) / 2) +
       ((basisV n j).map (algebraMap ℚ ℝ)).eval (-((ν : ℝ) + (θ : ℝ)) - (n : ℝ) / 2))
  have hsumm_rhs : Summable (fun ν : ℕ =>
      (4 * ((D_half + 1 : ℕ) : ℝ) * (u : ℝ) * (CW : ℝ) * L_bd * envelopeK n (T : ℝ) ^ (-expDecay)) *
        (1 / ((ν : ℝ) + (θ : ℝ)) ^ s)) :=
    (summable_hurwitzZetaNat (show 2 ≤ s by omega) hθ_pos).mul_left _
  have hsumm_lhs : Summable (fun ν : ℕ => |g ν|) :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hterm_le hsumm_rhs
  have htsum_abs : |∑' ν : ℕ, g ν| ≤ ∑' ν : ℕ, |g ν| := by
    have hnorm : Summable (fun ν : ℕ => ‖g ν‖) := by
      simpa only [Real.norm_eq_abs] using hsumm_lhs
    have h := norm_tsum_le_tsum_norm hnorm
    simpa only [Real.norm_eq_abs] using h
  refine htsum_abs.trans ((hsumm_lhs.tsum_le_tsum hterm_le hsumm_rhs).trans ?_)
  rw [tsum_mul_left]; rfl

/-- Helper for the final logarithmic contradiction in `finite_cutoff_criterion` (isolated so the
proof context stays tiny and elaboration completes instantaneously). -/
private lemma finite_cutoff_log_contra {s n T D_half D u CW A_s M_var F_n H_n : ℕ}
    {η Λstar dstar cOffR C_hurw Cconst CconstM Dval UexpVal : ℝ}
    (hn_pos : 0 < n) (hTn_ge : (n : ℝ) ≤ (T : ℝ)) (hη_pos : 0 < η)
    (hu_pos : 0 < u) (hCW_pos : 0 < CW) (hAs_pos : 0 < A_s) (hF_pos : 0 < F_n)
    (hChurw_pos : 0 < C_hurw) (hΛ0 : 0 ≤ Λstar) (hDval_eq : Dval = (D : ℝ) / (n : ℝ))
    (hM_eq : (M_var : ℝ) = (u : ℝ) * ((D_half + 1 : ℕ) : ℝ))
    (hH_le : (H_n : ℝ) ≤ 2 * (CW : ℝ) * Real.exp ((D : ℝ) * Λstar) * envelopeK n (T : ℝ) ^ (D / n + 1) + 1)
    (hMF_ge : η * (F_n : ℝ) ≤ ((M_var - F_n : ℕ) : ℝ))
    (hCconst : Cconst = (A_s : ℝ) * (4 * (u : ℝ) * (CW : ℝ) * C_hurw))
    (hCconstM : CconstM = 2 * (u : ℝ) * (CW : ℝ) + (u : ℝ) + 1)
    (hUexp_eq : UexpVal =
      Real.log (Cconst * ((D_half + 1 : ℕ) : ℝ)) / (n : ℝ) +
      (s : ℝ) * (Real.log (lcmUpTo n : ℝ) / (n : ℝ)) +
      (Dval * Λstar + (Dval + 1) * (Real.log (envelopeK n (T : ℝ)) / (n : ℝ)) +
        Real.log (CconstM * ((D_half + 1 : ℕ) : ℝ) + 1) / (n : ℝ)) / η -
      ((s : ℝ) - Dval - (dstar + cOffR / (n : ℝ)) - 2) * (Real.log (envelopeK n (T : ℝ)) / (n : ℝ)))
    (hUneg : UexpVal < 0)
    (hge1 : (1 : ℝ) ≤ (A_s : ℝ) * (lcmUpTo n : ℝ) ^ s *
      (4 * ((D_half + 1 : ℕ) : ℝ) * (u : ℝ) * (CW : ℝ) *
        (((M_var * H_n + 1 : ℕ) : ℝ) ^ ((F_n : ℝ) / ((M_var - F_n : ℕ) : ℝ))) *
        envelopeK n (T : ℝ) ^ (-((s : ℝ) - Dval - (dstar + cOffR / (n : ℝ)) - 2)) * C_hurw)) :
    False := by
  have hn_posR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hKT_pos : 0 < envelopeK n (T : ℝ) := envelopeK_pos n (lt_of_lt_of_le hn_posR hTn_ge)
  set L_bd : ℝ := ((M_var * H_n + 1 : ℕ) : ℝ) ^ ((F_n : ℝ) / ((M_var - F_n : ℕ) : ℝ))
  have hLbd_pos : 0 < L_bd := Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.succ_pos _)) _
  have hlog_ge0 : 0 ≤ Real.log ((A_s : ℝ) * (lcmUpTo n : ℝ) ^ s *
      (4 * ((D_half + 1 : ℕ) : ℝ) * (u : ℝ) * (CW : ℝ) * L_bd *
        envelopeK n (T : ℝ) ^ (-((s : ℝ) - Dval - (dstar + cOffR / (n : ℝ)) - 2)) * C_hurw)) :=
    Real.log_nonneg hge1
  have hlog_Lbd : Real.log L_bd / (n : ℝ) ≤
      (Dval * Λstar + (Dval + 1) * (Real.log (envelopeK n (T : ℝ)) / (n : ℝ)) +
        Real.log (CconstM * ((D_half + 1 : ℕ) : ℝ) + 1) / (n : ℝ)) / η := by
    have hMH_le : ((M_var * H_n + 1 : ℕ) : ℝ) ≤
        (CconstM * ((D_half + 1 : ℕ) : ℝ) + 1) * Real.exp ((D : ℝ) * Λstar) * envelopeK n (T : ℝ) ^ (D / n + 1) := by
      have hK1 : (1 : ℝ) ≤ Real.exp ((D : ℝ) * Λstar) * envelopeK n (T : ℝ) ^ (D / n + 1) :=
        one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by positivity))
          (one_le_pow₀ (one_le_envelopeK n (Nat.cast_nonneg T)))
      have hM0 : (0 : ℝ) ≤ (M_var : ℝ) := Nat.cast_nonneg _
      have h1 : (M_var : ℝ) * (H_n : ℝ) + 1 ≤
          (M_var : ℝ) * (2 * (CW : ℝ) * Real.exp ((D : ℝ) * Λstar) * envelopeK n (T : ℝ) ^ (D / n + 1)) +
          ((M_var : ℝ) + 1) * (Real.exp ((D : ℝ) * Λstar) * envelopeK n (T : ℝ) ^ (D / n + 1)) := by
        nlinarith
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_one]
      refine h1.trans ?_
      have hu1 : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu_pos
      have hCW1 : (1 : ℝ) ≤ (CW : ℝ) := by exact_mod_cast hCW_pos
      have hDh1 : (1 : ℝ) ≤ ((D_half + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos D_half
      rw [hCconstM, hM_eq]
      have hcoef : (u : ℝ) * ((D_half + 1 : ℕ) : ℝ) * (2 * (CW : ℝ)) + ((u : ℝ) * ((D_half + 1 : ℕ) : ℝ) + 1) ≤
          (2 * (u : ℝ) * (CW : ℝ) + (u : ℝ) + 1) * ((D_half + 1 : ℕ) : ℝ) + 1 := by
        nlinarith
      nlinarith
    have hratio : (F_n : ℝ) / ((M_var - F_n : ℕ) : ℝ) ≤ 1 / η := by
      have hFposR : (0 : ℝ) < (F_n : ℝ) := Nat.cast_pos.mpr hF_pos
      rw [div_le_div_iff₀ (lt_of_lt_of_le (by positivity) hMF_ge) hη_pos]
      linarith
    have hlog_pos : 0 ≤ Real.log ((M_var * H_n + 1 : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast Nat.succ_pos _)
    dsimp [L_bd]
    rw [Real.log_rpow (by positivity)]
    have hstep1 : (F_n : ℝ) / ((M_var - F_n : ℕ) : ℝ) * Real.log ((M_var * H_n + 1 : ℕ) : ℝ) / (n : ℝ) ≤
        (Real.log ((M_var * H_n + 1 : ℕ) : ℝ) / (n : ℝ)) / η := by
      have h1 := mul_le_mul_of_nonneg_right hratio hlog_pos
      have h2 := div_le_div_of_nonneg_right h1 hn_posR.le
      linarith [show 1 / η * Real.log ((M_var * H_n + 1 : ℕ) : ℝ) / (n : ℝ) =
        (Real.log ((M_var * H_n + 1 : ℕ) : ℝ) / (n : ℝ)) / η by ring]
    refine hstep1.trans (div_le_div_of_nonneg_right ?_ hη_pos.le)
    have hCconstM_pos : 0 < CconstM := by rw [hCconstM]; positivity
    have hlog_MH : Real.log ((M_var * H_n + 1 : ℕ) : ℝ) ≤
        Real.log (CconstM * ((D_half + 1 : ℕ) : ℝ) + 1) + (D : ℝ) * Λstar +
        ((D / n + 1 : ℕ) : ℝ) * Real.log (envelopeK n (T : ℝ)) := by
      have h := Real.log_le_log (by positivity) hMH_le
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (Real.exp_pos _).ne',
          Real.log_exp, Real.log_pow] at h
      linarith
    have hdiv_n := div_le_div_of_nonneg_right hlog_MH hn_posR.le
    have hDn_le : ((D / n + 1 : ℕ) : ℝ) ≤ Dval + 1 := by
      rw [hDval_eq]; push_cast
      have : ((D / n : ℕ) : ℝ) ≤ (D : ℝ) / (n : ℝ) := by rw [le_div_iff₀ hn_posR]; exact_mod_cast Nat.div_mul_le_self D n
      linarith
    have hlogK0 : 0 ≤ Real.log (envelopeK n (T : ℝ)) := Real.log_nonneg (one_le_envelopeK n (Nat.cast_nonneg T))
    have h1 : ((D / n + 1 : ℕ) : ℝ) * Real.log (envelopeK n (T : ℝ)) / (n : ℝ) ≤
        (Dval + 1) * (Real.log (envelopeK n (T : ℝ)) / (n : ℝ)) := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_right hDn_le (div_nonneg hlogK0 hn_posR.le)
    have h2 : (D : ℝ) * Λstar / (n : ℝ) = Dval * Λstar := by rw [hDval_eq]; ring
    linarith [show (Real.log (CconstM * ((D_half + 1 : ℕ) : ℝ) + 1) + (D : ℝ) * Λstar +
      ((D / n + 1 : ℕ) : ℝ) * Real.log (envelopeK n (T : ℝ))) / (n : ℝ) =
      Real.log (CconstM * ((D_half + 1 : ℕ) : ℝ) + 1) / (n : ℝ) + (D : ℝ) * Λstar / (n : ℝ) +
      ((D / n + 1 : ℕ) : ℝ) * Real.log (envelopeK n (T : ℝ)) / (n : ℝ) by ring]
  have hRHS_eq : Real.log ((A_s : ℝ) * (lcmUpTo n : ℝ) ^ s *
      (4 * ((D_half + 1 : ℕ) : ℝ) * (u : ℝ) * (CW : ℝ) * L_bd *
        envelopeK n (T : ℝ) ^ (-((s : ℝ) - Dval - (dstar + cOffR / (n : ℝ)) - 2)) * C_hurw)) / (n : ℝ) =
      Real.log (Cconst * ((D_half + 1 : ℕ) : ℝ)) / (n : ℝ) +
      (s : ℝ) * (Real.log (lcmUpTo n : ℝ) / (n : ℝ)) +
      Real.log L_bd / (n : ℝ) -
      ((s : ℝ) - Dval - (dstar + cOffR / (n : ℝ)) - 2) * (Real.log (envelopeK n (T : ℝ)) / (n : ℝ)) := by
    have hCconst_pos : 0 < Cconst := by rw [hCconst]; positivity
    have hprod_eq : (A_s : ℝ) * (lcmUpTo n : ℝ) ^ s *
        (4 * ((D_half + 1 : ℕ) : ℝ) * (u : ℝ) * (CW : ℝ) * L_bd *
          envelopeK n (T : ℝ) ^ (-((s : ℝ) - Dval - (dstar + cOffR / (n : ℝ)) - 2)) * C_hurw) =
        (Cconst * ((D_half + 1 : ℕ) : ℝ)) * (lcmUpTo n : ℝ) ^ s * L_bd *
          envelopeK n (T : ℝ) ^ (-((s : ℝ) - Dval - (dstar + cOffR / (n : ℝ)) - 2)) := by
      rw [hCconst]; ring
    have hC1_pos : 0 < Cconst * ((D_half + 1 : ℕ) : ℝ) := by positivity
    have hlcm_pos : 0 < (lcmUpTo n : ℝ) ^ s := pow_pos (Nat.cast_pos.mpr (lcmUpTo_pos n)) s
    rw [hprod_eq, Real.log_mul (mul_pos (mul_pos hC1_pos hlcm_pos) hLbd_pos).ne' (Real.rpow_pos_of_pos hKT_pos _).ne',
        Real.log_mul (mul_pos hC1_pos hlcm_pos).ne' hLbd_pos.ne',
        Real.log_mul hC1_pos.ne' hlcm_pos.ne',
        Real.log_pow, Real.log_rpow hKT_pos]
    ring
  have hge0_div : 0 ≤ Real.log ((A_s : ℝ) * (lcmUpTo n : ℝ) ^ s *
      (4 * ((D_half + 1 : ℕ) : ℝ) * (u : ℝ) * (CW : ℝ) * L_bd *
        envelopeK n (T : ℝ) ^ (-((s : ℝ) - Dval - (dstar + cOffR / (n : ℝ)) - 2)) * C_hurw)) / (n : ℝ) :=
    div_nonneg hlog_ge0 hn_posR.le
  linarith

set_option maxHeartbeats 800000 in
/-- Fixed-`n` contradiction step for `finite_cutoff_criterion`: takes `n, T, nHalf, D_half, D, F_n, M_var`
as opaque `ℕ` parameters so the kernel never unfolds `Nat.ceil` / `nOf` / `DOf` / `Uexp` chains! -/
private lemma finite_cutoff_fixed_n_contra {s pMax r n T nHalf D_half D F_n M_var CW A_s cOff : ℕ}
    {τ η : ℚ} {Dstar dstar Λstar C_hurw Cconst CconstM UexpVal : ℝ}
    (hs_odd : Odd s) (hs3 : 3 ≤ s)
    (Bset Iset : Finset ℕ) (U : Finset ℚ) (hpMax : 2 ≤ pMax)
    (hBprime : ∀ p ∈ Bset, p.Prime ∧ p ≤ pMax)
    (hrK : r < Bset.card) (hI_odd : Iset ⊆ oddIndicesUpTo s) (hI_card : Iset.card = r)
    (hτ1 : 1 ≤ τ) (hη0 : 0 < η)
    (hn_pos : 0 < n) (hn_even : Even n) (hn_eq_half : n = 2 * nHalf)
    (hun : Bset.card - r < n)
    (hT_eqR : (T : ℝ) = (τ : ℝ) * (n : ℝ)) (hTn_ge : (n : ℝ) ≤ (T : ℝ))
    (hD_eq : D = 2 * D_half) (hFn_eq : F_n = (T + nHalf) * (∑ p ∈ Bset, (p - 1)))
    (hM_eq : M_var = (Bset.card - r) * (D_half + 1))
    (hFM_lt : F_n < M_var) (hMF_ge : (η : ℝ) * (F_n : ℝ) ≤ ((M_var - F_n : ℕ) : ℝ))
    (hDstar_eq : Dstar = (1 + 2 * (τ : ℝ)) * (1 + (η : ℝ)) * ((∑ p ∈ Bset, (p - 1) : ℕ) : ℝ) / ((Bset.card - r : ℕ) : ℝ))
    (hdstar_eq : dstar = (1 + 2 * (τ : ℝ)) * (η : ℝ) * ((∑ p ∈ Bset, (p - 1) : ℕ) : ℝ))
    (hΛstar_eq : Λstar = (pMax : ℝ) * Real.log (pMax : ℝ) / ((pMax : ℝ) - 1))
    (hDstar_ge : (1 + 2 * (τ : ℝ)) * ((pMax : ℝ) - 1) ≤ Dstar)
    (hD_le_Dstar : (D : ℝ) ≤ Dstar * (n : ℝ) + 2)
    (hcOff_eq : cOff = (Bset.card - r) * (2 * s + 3 * (∑ p ∈ Bset, (p - 1))) + 2 * (Bset.card - r) + 1)
    (hU_eq : U = Bset.biUnion primeGrid) (hU_card : U.card = ∑ p ∈ Bset, (p - 1))
    (hChurw_eq : C_hurw = ∑ p ∈ Bset, ∑ θ ∈ primeGrid p, hurwitzZetaNat s (θ : ℝ))
    (hChurw_pos : 0 < C_hurw)
    (hAs_pos : 0 < A_s) (hCW_pos : 0 < CW)
    (hIntLemma : ∀ (n D j : ℕ), Even n → 0 < n → ∀ (B : Finset ℕ) (Θ : ℕ → Finset ℚ)
      (w : ℕ → ℕ → ℤ) (P : ℕ → ℚ[X]),
      (∀ p ∈ B, ∀ θ ∈ Θ p, (0 : ℚ) < θ ∧ θ ≤ 1) →
      (∀ p ∈ B, ∀ i ∈ Finset.Icc 2 s, ∑ θ ∈ Θ p, hurwitzZetaNat i (θ : ℝ) = (w i p : ℝ) * zetaNat i) →
      (∀ p ∈ B, ∃ c : ℕ → ℤ, P p = ∑ h ∈ Finset.range (D / 2 + 1), Polynomial.C (c h : ℚ) * basisE n (2 * h)) →
      (∀ i ∈ Iset, ∑ p ∈ B, Polynomial.C (w i p : ℚ) * P p = 0) →
      (∀ θ ∈ B.biUnion Θ, θ < 1 → ∀ k ∈ Finset.Icc 1 n, (aggregatePoly B Θ P θ).eval (-(k : ℚ) + θ + (n : ℚ) / 2) = 0) →
      D + j + 2 ≤ (n + 1) * s →
      ∃ z : ℤ, (A_s : ℝ) * (lcmUpTo n : ℝ) ^ s * zetaLinearForm n s B Θ P (basisV n j) = (z : ℝ))
    (W : Fin (Bset.card - r) → Fin Bset.card → ℤ) (detA : ℤ) (hdetA : detA ≠ 0)
    (hW_elim : ∀ (i : Fin r) (t : Fin (Bset.card - r)),
      ∑ j : Fin Bset.card, (((Bset.orderEmbOfFin rfl j : ℕ) : ℤ) ^ (Iset.orderEmbOfFin hI_card i : ℕ) - 1) * W t j = 0)
    (hW_diag : ∀ (t : Fin (Bset.card - r)) (s' : Fin (Bset.card - r)),
      W t ⟨r + s'.1, by omega⟩ = if t = s' then detA else 0)
    (hW_le : ∀ t j, |W t j| ≤ (CW : ℤ))
    (hCconst : Cconst = (A_s : ℝ) * (4 * ((Bset.card - r : ℕ) : ℝ) * (CW : ℝ) * C_hurw))
    (hCconstM : CconstM = 2 * ((Bset.card - r : ℕ) : ℝ) * (CW : ℝ) + ((Bset.card - r : ℕ) : ℝ) + 1)
    (hdec_m : 0 < (s : ℝ) - (D : ℝ) / (n : ℝ) - (dstar + (cOff : ℝ) / (n : ℝ)) - 2)
    (hUexp_eq : UexpVal =
      Real.log (Cconst * ((D_half + 1 : ℕ) : ℝ)) / (n : ℝ) +
      (s : ℝ) * (Real.log (lcmUpTo n : ℝ) / (n : ℝ)) +
      ((D : ℝ) / (n : ℝ) * Λstar + ((D : ℝ) / (n : ℝ) + 1) * (Real.log (envelopeK n (T : ℝ)) / (n : ℝ)) +
        Real.log (CconstM * ((D_half + 1 : ℕ) : ℝ) + 1) / (n : ℝ)) / (η : ℝ) -
      ((s : ℝ) - (D : ℝ) / (n : ℝ) - (dstar + (cOff : ℝ) / (n : ℝ)) - 2) * (Real.log (envelopeK n (T : ℝ)) / (n : ℝ)))
    (hUneg : UexpVal < 0) :
    False := by
  classical
  let K := Bset.card
  let Z := ∑ p ∈ Bset, (p - 1)
  let u := K - r
  have hu_pos : 0 < u := by omega
  have hK_pos : 0 < K := by omega
  have hZ_pos : 0 < Z := by
    have hne : Bset.Nonempty := Finset.card_pos.mp hK_pos
    rcases hne with ⟨p₀, hp₀⟩
    have hp02 : 2 ≤ p₀ := (hBprime p₀ hp₀).1.two_le
    calc
      0 < p₀ - 1 := by omega
      _ ≤ ∑ p ∈ Bset, (p - 1) := Finset.single_le_sum (f := fun p => p - 1) (fun _ _ => Nat.zero_le _) hp₀
  have hn_posR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hη_pos : (0 : ℝ) < (η : ℝ) := by exact_mod_cast hη0
  have hFM_lt' : (T + nHalf) * Z < u * (D_half + 1) := by rwa [← hFn_eq, ← hM_eq]
  rcases finite_cutoff_siegel_polys Bset Iset hpMax hBprime hI_card hrK hn_pos hn_even hn_eq_half hTn_ge
      W detA hdetA hW_elim hW_diag hCW_pos hW_le hFM_lt' with
    ⟨Ppoly, hP_basis_bd, hP_deg, hP_even, hP_nz, hP_elim, hP_tail_zero, hP_central_zero⟩
  -- Bind `H_n` and `L_bd` to match `finite_cutoff_siegel_polys`'s exact return expressions:
  let Hreal : ℝ := (CW : ℝ) * (2 * Real.exp ((D : ℝ) * Λstar) * envelopeK n (T : ℝ) ^ (D / n + 1))
  let H_n : ℕ := Nat.ceil Hreal
  let L_bd : ℝ := ((M_var * H_n + 1 : ℕ) : ℝ) ^ ((F_n : ℝ) / ((M_var - F_n : ℕ) : ℝ))
  have hP_basis_bd' : ∀ p ∈ Bset, ∃ c : ℕ → ℤ,
      Ppoly p = ∑ h ∈ Finset.range (D_half + 1), Polynomial.C (c h : ℚ) * basisE n (2 * h) ∧
      ∀ h < D_half + 1, |(c h : ℝ)| ≤ (u : ℝ) * (CW : ℝ) * L_bd := by
    rw [← hD_eq, ← hFn_eq, ← hM_eq, ← hΛstar_eq] at hP_basis_bd
    exact hP_basis_bd
  have hP_deg' : ∀ p ∈ Bset, (Ppoly p).natDegree ≤ D := by simpa only [← hD_eq] using hP_deg
  have hP_basis : ∀ p ∈ Bset, ∃ c : ℕ → ℤ,
      Ppoly p = ∑ h ∈ Finset.range (D / 2 + 1), Polynomial.C (c h : ℚ) * basisE n (2 * h) := by
    intro p hp
    rcases hP_basis_bd' p hp with ⟨c, hPb, _⟩
    exact ⟨c, by rwa [show D / 2 + 1 = D_half + 1 by omega]⟩
  have hAgg_eq : ∀ p ∈ Bset, ∀ θ ∈ primeGrid p, aggregatePoly Bset primeGrid Ppoly θ = Ppoly p := by
    intro p hp θ hθ
    unfold aggregatePoly
    have h1 : ∀ q ∈ Bset, (if θ ∈ primeGrid q then Ppoly q else 0) = if q = p then Ppoly p else 0 := by
      intro q hq
      by_cases hqp : q = p
      · subst hqp; simp [hθ]
      · have hnot : θ ∉ primeGrid q :=
          fun hθq => Finset.disjoint_left.mp (primeGrid_disjoint (hBprime p hp).1 (hBprime q hq).1 (Ne.symm hqp)) hθ hθq
        simp [hqp, hnot]
    rw [Finset.sum_filter, Finset.sum_congr rfl h1, Finset.sum_ite_eq' Bset p (fun _ => Ppoly p)]
    simp [hp]
  rcases exists_active_span_basis Bset Iset Ppoly
      (fun p hp => (hBprime p hp).1.one_lt)
      (fun i hi => by have := (mem_oddIndicesUpTo.mp (hI_odd hi)).1; omega)
      hP_deg' hP_nz hP_elim with ⟨hA₀_gt, k, S, hk1, hk_le, hSli, hSdeg, hPspan⟩
  set A₀ := Bset.filter (fun p => Ppoly p ≠ 0)
  have hk_le_u : k ≤ u := by
    have : A₀.card ≤ K := Finset.card_le_card (Finset.filter_subset _ _)
    omega
  have hku_lt : k ≤ n := by omega
  set Z_a : ℕ := ∑ p ∈ A₀, (p - 1)
  have hZ_loss : Z - Z_a ≤ (u - k) * (pMax - 1) := by
    have hsplit : Z = Z_a + ∑ p ∈ Bset \ A₀, (p - 1) := by
      dsimp [Z, Z_a]
      rw [← Finset.sum_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset (Finset.filter_subset _ _)]
    have hdiff : Z - Z_a = ∑ p ∈ Bset \ A₀, (p - 1) := by omega
    rw [hdiff]
    calc
      ∑ p ∈ Bset \ A₀, (p - 1) ≤ ∑ _p ∈ Bset \ A₀, (pMax - 1) :=
        Finset.sum_le_sum (fun p hp => by have := (hBprime p (Finset.mem_sdiff.mp hp).1).2; omega)
      _ = (Bset \ A₀).card * (pMax - 1) := by simp
      _ ≤ (u - k) * (pMax - 1) := by
        apply Nat.mul_le_mul_right
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.filter_subset _ _)]
        change Bset.card - A₀.card ≤ u - k
        have hA0_le : A₀.card ≤ Bset.card := Finset.card_le_card (Finset.filter_subset _ _)
        have hu_eq : u = Bset.card - r := rfl
        have hr_lt : r < A₀.card := hI_card ▸ hA₀_gt
        have hk_le' : k ≤ A₀.card - r := hI_card ▸ hk_le
        omega
  have hspan_len : k ≤ 2 * T + n := by omega
  let R : Finset ℚ :=
    A₀.biUnion (fun p => (primeGrid p).biUnion (fun θ =>
      (Finset.range (2 * T + n - k)).image (fun l : ℕ =>
        (((l : ℤ) - (T + n : ℤ) : ℤ) : ℚ) + θ + (n : ℚ) / 2)))
  have hR_card : R.card = Z_a * (2 * T + n - k) := by
    have hdisj1 : Set.PairwiseDisjoint (A₀ : Set ℕ) (fun p => (primeGrid p).biUnion (fun θ =>
        (Finset.range (2 * T + n - k)).image (fun l : ℕ =>
          (((l : ℤ) - (T + n : ℤ) : ℤ) : ℚ) + θ + (n : ℚ) / 2))) := by
      intro p₁ hp₁ p₂ hp₂ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_range] at hx1 hx2
      rcases hx1 with ⟨θ₁, hθ₁, l₁, _, rfl⟩
      rcases hx2 with ⟨θ₂, hθ₂, l₂, _, heq⟩
      have hθ1_rg : (0 : ℚ) < θ₁ ∧ θ₁ < 1 := by
        rcases Finset.mem_image.mp hθ₁ with ⟨a, ha, rfl⟩
        simp only [Finset.mem_Ico] at ha
        have hp_pos : (0 : ℚ) < (p₁ : ℚ) := Nat.cast_pos.mpr (hBprime p₁ (Finset.mem_filter.mp hp₁).1).1.pos
        exact ⟨div_pos (by exact_mod_cast (show 0 < a by omega)) hp_pos, (div_lt_one hp_pos).mpr (by exact_mod_cast ha.2)⟩
      have hθ2_rg : (0 : ℚ) < θ₂ ∧ θ₂ < 1 := by
        rcases Finset.mem_image.mp hθ₂ with ⟨a, ha, rfl⟩
        simp only [Finset.mem_Ico] at ha
        have hp_pos : (0 : ℚ) < (p₂ : ℚ) := Nat.cast_pos.mpr (hBprime p₂ (Finset.mem_filter.mp hp₂).1).1.pos
        exact ⟨div_pos (by exact_mod_cast (show 0 < a by omega)) hp_pos, (div_lt_one hp_pos).mpr (by exact_mod_cast ha.2)⟩
      have hdiff_int : θ₁ - θ₂ = ((((l₂ : ℤ) - (l₁ : ℤ)) : ℤ) : ℚ) := by push_cast at heq ⊢; linarith
      have hlt1 : |θ₁ - θ₂| < 1 := by rw [abs_lt]; constructor <;> linarith
      rw [hdiff_int] at hlt1
      have hZ0 : (l₂ : ℤ) - (l₁ : ℤ) = 0 := by
        have h1 : |(l₂ : ℤ) - (l₁ : ℤ)| < 1 := by exact_mod_cast hlt1
        rw [abs_lt] at h1
        omega
      have hθeq : θ₁ = θ₂ := by rw [hZ0, Int.cast_zero] at hdiff_int; linarith
      subst hθeq
      exact Finset.disjoint_left.mp (primeGrid_disjoint (hBprime p₁ (Finset.mem_filter.mp hp₁).1).1
        (hBprime p₂ (Finset.mem_filter.mp hp₂).1).1 hne) hθ₁ hθ₂
    dsimp [R]
    rw [Finset.card_biUnion hdisj1]
    have hinner : ∀ p ∈ A₀, ((primeGrid p).biUnion (fun θ =>
        (Finset.range (2 * T + n - k)).image (fun l : ℕ =>
          (((l : ℤ) - (T + n : ℤ) : ℤ) : ℚ) + θ + (n : ℚ) / 2))).card = (p - 1) * (2 * T + n - k) := by
      intro p hp
      have hp_prime := (hBprime p (Finset.mem_filter.mp hp).1).1
      rw [Finset.card_biUnion]
      · have hcard_l : ∀ θ ∈ primeGrid p, ((Finset.range (2 * T + n - k)).image (fun l : ℕ =>
            (((l : ℤ) - (T + n : ℤ) : ℤ) : ℚ) + θ + (n : ℚ) / 2)).card = 2 * T + n - k := by
          intro θ _
          rw [Finset.card_image_of_injective _ (fun l₁ l₂ h => by push_cast at h; exact_mod_cast (by linarith : (l₁ : ℚ) = (l₂ : ℚ)))]
          exact Finset.card_range _
        rw [Finset.sum_congr rfl hcard_l, Finset.sum_const, primeGrid_card hp_prime, smul_eq_mul]
      · intro θ₁ hθ₁ θ₂ hθ₂ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [Finset.mem_image, Finset.mem_range] at hx1 hx2
        rcases hx1 with ⟨l₁, _, rfl⟩; rcases hx2 with ⟨l₂, _, heq⟩
        have hθ1_rg : (0 : ℚ) < θ₁ ∧ θ₁ < 1 := by
          rcases Finset.mem_image.mp hθ₁ with ⟨a, ha, rfl⟩; simp only [Finset.mem_Ico] at ha
          have hp_pos : (0 : ℚ) < (p : ℚ) := Nat.cast_pos.mpr hp_prime.pos
          exact ⟨div_pos (by exact_mod_cast (show 0 < a by omega)) hp_pos, (div_lt_one hp_pos).mpr (by exact_mod_cast ha.2)⟩
        have hθ2_rg : (0 : ℚ) < θ₂ ∧ θ₂ < 1 := by
          rcases Finset.mem_image.mp hθ₂ with ⟨a, ha, rfl⟩; simp only [Finset.mem_Ico] at ha
          have hp_pos : (0 : ℚ) < (p : ℚ) := Nat.cast_pos.mpr hp_prime.pos
          exact ⟨div_pos (by exact_mod_cast (show 0 < a by omega)) hp_pos, (div_lt_one hp_pos).mpr (by exact_mod_cast ha.2)⟩
        have hdiff_int : θ₁ - θ₂ = ((((l₂ : ℤ) - (l₁ : ℤ)) : ℤ) : ℚ) := by push_cast at heq ⊢; linarith
        have hlt1 : |θ₁ - θ₂| < 1 := by rw [abs_lt]; constructor <;> linarith
        rw [hdiff_int] at hlt1
        have hZ0 : (l₂ : ℤ) - (l₁ : ℤ) = 0 := by
          have h1 : |(l₂ : ℤ) - (l₁ : ℤ)| < 1 := by exact_mod_cast hlt1
          rw [abs_lt] at h1
          omega
        exact hne (by rw [hZ0, Int.cast_zero] at hdiff_int; linarith)
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_mul]
  have hR_roots : ∀ x ∈ R, ∃ c : Fin k → ℚ, c ≠ 0 ∧
      ∀ j : Fin (k + 1), (∑ i : Fin k, Polynomial.C (c i) * S i).eval (x + (j.1 : ℚ)) = 0 := by
    intro x hx
    simp only [R, Finset.mem_biUnion, Finset.mem_image, Finset.mem_range] at hx
    rcases hx with ⟨p, hpA, θ, hθ, l, hl, rfl⟩
    have hpB : p ∈ Bset := (Finset.mem_filter.mp hpA).1
    have hPne : Ppoly p ≠ 0 := (Finset.mem_filter.mp hpA).2
    rcases hPspan p hpB with ⟨c, hc⟩
    refine ⟨c, fun hc0 => hPne (by rw [hc]; simp [hc0]), fun j => ?_⟩
    rw [← hc]
    set m_idx : ℤ := (l : ℤ) + (j.1 : ℤ) - (T + n : ℤ)
    have harg : ((((l : ℤ) - (T + n : ℤ) : ℤ) : ℚ) + θ + (n : ℚ) / 2) + (j.1 : ℚ) =
        (m_idx : ℚ) + θ + (n : ℚ) / 2 := by dsimp [m_idx]; push_cast; ring
    rw [harg]
    have hm_lo : -(T + n : ℤ) ≤ m_idx := by dsimp [m_idx]; omega
    have hm_hi : m_idx < (T : ℤ) := by dsimp [m_idx]; have := j.2; omega
    by_cases hm0 : 0 ≤ m_idx
    · have hcast : (m_idx : ℚ) = ((m_idx.toNat : ℕ) : ℚ) := by exact_mod_cast (Int.toNat_of_nonneg hm0).symm
      rw [hcast]
      exact hP_tail_zero p hpB θ hθ m_idx.toNat (by omega)
    · by_cases hmn : -(n : ℤ) ≤ m_idx
      · set k_idx : ℕ := (-m_idx).toNat
        have hcast : (m_idx : ℚ) = -((k_idx : ℕ) : ℚ) := by
          dsimp [k_idx]; have : ((-m_idx).toNat : ℤ) = -m_idx := Int.toNat_of_nonneg (by omega)
          have hq : (((-m_idx).toNat : ℕ) : ℚ) = (-m_idx : ℚ) := by exact_mod_cast this
          linarith
        rw [hcast]
        exact hP_central_zero p hpB θ hθ k_idx (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      · set ν_idx : ℕ := (-m_idx - (n : ℤ) - 1).toNat
        have hθ_sym : 1 - θ ∈ primeGrid p := by
          rcases Finset.mem_image.mp hθ with ⟨a, ha, rfl⟩
          simp only [Finset.mem_Ico] at ha
          refine Finset.mem_image.mpr ⟨p - a, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
          have hpQ : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hBprime p hpB).1.ne_zero
          rw [Nat.cast_sub (by omega : a ≤ p)]; field_simp
        have hneg_eq : -((m_idx : ℚ) + θ + (n : ℚ) / 2) = (ν_idx : ℚ) + (1 - θ) + (n : ℚ) / 2 := by
          have h1 : (ν_idx : ℤ) = -m_idx - (n : ℤ) - 1 := Int.toNat_of_nonneg (by omega)
          have h1q : (ν_idx : ℚ) = -(m_idx : ℚ) - (n : ℚ) - 1 := by exact_mod_cast h1
          linarith
        have hev := congr_arg (fun q : ℚ[X] => q.eval ((m_idx : ℚ) + θ + (n : ℚ) / 2)) (hP_even p hpB)
        rw [Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X, hneg_eq] at hev
        rw [← hev]
        exact hP_tail_zero p hpB (1 - θ) hθ_sym ν_idx (by omega)
  set d_test : ℕ := (k * D - R.card) + k * (2 * s + 2 * U.card) + 1
  have hd_bound : (d_test : ℝ) ≤ dstar * (n : ℝ) + (cOff : ℝ) := by
    have hR_ge : (R.card : ℝ) ≥ (Z_a : ℝ) * ((1 + 2 * (τ : ℝ)) * (n : ℝ) - (k : ℝ)) := by
      rw [hR_card]; push_cast
      rw [Nat.cast_sub hspan_len]; push_cast; rw [hT_eqR]; linarith
    have hZ_diffR : (Z : ℝ) - (Z_a : ℝ) ≤ ((u : ℝ) - (k : ℝ)) * ((pMax : ℝ) - 1) := by
      have hZa_le : Z_a ≤ Z := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      have h1 : ((Z - Z_a : ℕ) : ℝ) ≤ (((u - k) * (pMax - 1) : ℕ) : ℝ) := by exact_mod_cast hZ_loss
      rw [Nat.cast_sub hZa_le, Nat.cast_mul, Nat.cast_sub hk_le_u, Nat.cast_sub (by omega : 1 ≤ pMax), Nat.cast_one] at h1
      exact h1
    have hmain_sub : (k : ℝ) * (D : ℝ) - (R.card : ℝ) ≤ dstar * (n : ℝ) + 2 * (u : ℝ) + (k : ℝ) * (Z : ℝ) := by
      have hku0 : (0 : ℝ) ≤ (u : ℝ) - (k : ℝ) := by
        have : (k : ℝ) ≤ (u : ℝ) := by exact_mod_cast hk_le_u
        linarith
      have huR : (u : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hu_pos.ne'
      have halg : (k : ℝ) * Dstar - (1 + 2 * (τ : ℝ)) * (Z : ℝ) + ((u : ℝ) - (k : ℝ)) * ((1 + 2 * (τ : ℝ)) * ((pMax : ℝ) - 1)) =
          dstar - ((u : ℝ) - (k : ℝ)) * (Dstar - (1 + 2 * (τ : ℝ)) * ((pMax : ℝ) - 1)) := by
        rw [hDstar_eq, hdstar_eq]
        change (k : ℝ) * ((1 + 2 * (τ : ℝ)) * (1 + (η : ℝ)) * (Z : ℝ) / (u : ℝ)) -
            (1 + 2 * (τ : ℝ)) * (Z : ℝ) + ((u : ℝ) - (k : ℝ)) * ((1 + 2 * (τ : ℝ)) * ((pMax : ℝ) - 1)) =
          (1 + 2 * (τ : ℝ)) * (η : ℝ) * (Z : ℝ) -
            ((u : ℝ) - (k : ℝ)) * ((1 + 2 * (τ : ℝ)) * (1 + (η : ℝ)) * (Z : ℝ) / (u : ℝ) -
              (1 + 2 * (τ : ℝ)) * ((pMax : ℝ) - 1))
        field_simp [huR]; ring
      have hstep1 : (k : ℝ) * Dstar - (1 + 2 * (τ : ℝ)) * (Z_a : ℝ) ≤ dstar := by
        have h1 : (1 + 2 * (τ : ℝ)) * ((Z : ℝ) - (Z_a : ℝ)) ≤
            ((u : ℝ) - (k : ℝ)) * ((1 + 2 * (τ : ℝ)) * ((pMax : ℝ) - 1)) := by
          have := mul_le_mul_of_nonneg_left hZ_diffR (show 0 ≤ 1 + 2 * (τ : ℝ) by
            have : (1 : ℝ) ≤ (τ : ℝ) := by exact_mod_cast hτ1
            linarith)
          linarith
        have h2 : 0 ≤ ((u : ℝ) - (k : ℝ)) * (Dstar - (1 + 2 * (τ : ℝ)) * ((pMax : ℝ) - 1)) :=
          mul_nonneg hku0 (by linarith)
        linarith
      have hZa_leR : (Z_a : ℝ) ≤ (Z : ℝ) := by
        exact_mod_cast (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _) : Z_a ≤ Z)
      have hk_leR : (k : ℝ) ≤ (u : ℝ) := by exact_mod_cast hk_le_u
      have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      nlinarith
    have hsub_nat : ((k * D - R.card : ℕ) : ℝ) ≤ max 0 ((k : ℝ) * (D : ℝ) - (R.card : ℝ)) := by
      by_cases hle : R.card ≤ k * D
      · rw [Nat.cast_sub hle, Nat.cast_mul]; exact le_max_right _ _
      · rw [Nat.sub_eq_zero_of_le (le_of_not_ge hle), Nat.cast_zero]; exact le_max_left _ _
    have hmax_le : max 0 ((k : ℝ) * (D : ℝ) - (R.card : ℝ)) ≤ dstar * (n : ℝ) + 2 * (u : ℝ) + (k : ℝ) * (Z : ℝ) :=
      max_le (by
        have hτ0 : (0 : ℝ) ≤ (τ : ℝ) := by exact_mod_cast (le_trans zero_le_one hτ1)
        rw [hdstar_eq]; positivity) hmain_sub
    dsimp [d_test]
    rw [hcOff_eq, hU_card]
    change (((k * D - R.card : ℕ) + k * (2 * s + 2 * Z) + 1 : ℕ) : ℝ) ≤
      dstar * (n : ℝ) + ((u * (2 * s + 3 * Z) + 2 * u + 1 : ℕ) : ℝ)
    push_cast
    have hk_leR : (k : ℝ) ≤ (u : ℝ) := by exact_mod_cast hk_le_u
    have hZ0 : (0 : ℝ) ≤ (Z : ℝ) := Nat.cast_nonneg Z
    have hs0 : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
    nlinarith
  have hDegCond : D + d_test + 2 ≤ (n + 1) * s := by
    have h1 : (D : ℝ) + (d_test : ℝ) + 2 * (n : ℝ) < (s : ℝ) * (n : ℝ) := by
      have hmul := mul_pos hdec_m hn_posR
      have hrew : ((s : ℝ) - (D : ℝ) / (n : ℝ) - (dstar + (cOff : ℝ) / (n : ℝ)) - 2) * (n : ℝ) =
          (s : ℝ) * (n : ℝ) - (D : ℝ) - (dstar * (n : ℝ) + (cOff : ℝ)) - 2 * (n : ℝ) := by field_simp
      rw [hrew] at hmul
      linarith
    have h2 : (D : ℝ) + (d_test : ℝ) + 2 < ((n + 1) * s : ℝ) := by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
      have hs1 : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
      nlinarith
    have h3 : D + d_test + 2 < (n + 1) * s := by
      have hcast : ((D + d_test + 2 : ℕ) : ℝ) < (((n + 1) * s : ℕ) : ℝ) := by push_cast; exact h2
      exact_mod_cast hcast
    omega
  rcases hP_nz with ⟨p_act, hp_act, hP_act_ne⟩
  have hp_act2 : 2 ≤ p_act := (hBprime p_act hp_act).1.two_le
  let θ₀ : ℚ := (1 : ℚ) / (p_act : ℚ)
  have hθ₀_grid : θ₀ ∈ primeGrid p_act :=
    Finset.mem_image.mpr ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, hp_act2⟩, by simp [θ₀]⟩
  have hθ₀_U : θ₀ ∈ Bset.biUnion primeGrid := Finset.mem_biUnion.mpr ⟨p_act, hp_act, hθ₀_grid⟩
  have hAgg_ne : aggregatePoly Bset primeGrid Ppoly θ₀ ≠ 0 := by
    rwa [hAgg_eq p_act hp_act θ₀ hθ₀_grid]
  have hΘ_rg : ∀ p ∈ Bset, ∀ θ ∈ primeGrid p, (0 : ℚ) < θ ∧ θ ≤ 1 := by
    intro p hp θ hθ
    rcases Finset.mem_image.mp hθ with ⟨a, ha, rfl⟩
    simp only [Finset.mem_Ico] at ha
    have hp_pos : (0 : ℚ) < (p : ℚ) := Nat.cast_pos.mpr (hBprime p hp).1.pos
    exact ⟨div_pos (by exact_mod_cast (show 0 < a by omega)) hp_pos, (div_le_one hp_pos).mpr (by exact_mod_cast ha.2.le)⟩
  have hΘ_sym : ∀ p ∈ Bset, ∀ θ ∈ primeGrid p, θ < 1 → 1 - θ ∈ primeGrid p := by
    intro p hp θ hθ _
    rcases Finset.mem_image.mp hθ with ⟨a, ha, rfl⟩
    simp only [Finset.mem_Ico] at ha
    refine Finset.mem_image.mpr ⟨p - a, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
    have hpQ : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hBprime p hp).1.ne_zero
    rw [Nat.cast_sub (by omega : a ≤ p)]; field_simp
  rcases nonvanishing_lemma hn_even hn_pos hs_odd hs3 Bset primeGrid Ppoly hΘ_rg hΘ_sym
      hP_deg' hP_even S hSli hSdeg hPspan R hR_roots hθ₀_U hAgg_ne (by rwa [← hU_eq]) with ⟨j, hj_lt, hLF_ne⟩
  have hHurwitz : ∀ p ∈ Bset, ∀ i ∈ Finset.Icc 2 s,
      ∑ θ ∈ primeGrid p, hurwitzZetaNat i (θ : ℝ) = (((p : ℤ) ^ i - 1 : ℤ) : ℝ) * zetaNat i := by
    intro p hp i hi
    have hp_prime := (hBprime p hp).1
    have hi2 : 2 ≤ i := (Finset.mem_Icc.mp hi).1
    unfold primeGrid
    rw [Finset.sum_image]
    · have h := hurwitz_mul_full hi2 hp_prime.pos
      push_cast at h ⊢; exact h
    · intro a _ b _ hab
      have hpQ : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp_prime.ne_zero
      exact_mod_cast (div_left_inj' hpQ).mp hab
  have hCentral_agg : ∀ θ ∈ Bset.biUnion primeGrid, θ < 1 → ∀ k ∈ Finset.Icc 1 n,
      (aggregatePoly Bset primeGrid Ppoly θ).eval (-(k : ℚ) + θ + (n : ℚ) / 2) = 0 := by
    intro θ hθ _ k hk
    rcases Finset.mem_biUnion.mp hθ with ⟨p, hp, hθp⟩
    rw [hAgg_eq p hp θ hθp]
    exact hP_central_zero p hp θ hθp k hk
  rcases hIntLemma n D j hn_even hn_pos Bset primeGrid (fun i p => (p : ℤ) ^ i - 1) Ppoly
      hΘ_rg hHurwitz hP_basis hP_elim hCentral_agg (by
        have hj_le : j ≤ d_test := by
          have : j < (k * D - R.card) + k * (2 * s + 2 * (Bset.biUnion primeGrid).card) + 1 := hj_lt
          rw [← hU_eq] at this; dsimp [d_test]; omega
        omega) with ⟨zInt, hzInt⟩
  have hge1 : (1 : ℝ) ≤ (A_s : ℝ) * (lcmUpTo n : ℝ) ^ s * |zetaLinearForm n s Bset primeGrid Ppoly (basisV n j)| := by
    have hz_ne : zInt ≠ 0 := by
      intro h0
      rw [h0, Int.cast_zero] at hzInt
      have hpos : 0 < (A_s : ℝ) * (lcmUpTo n : ℝ) ^ s :=
        mul_pos (Nat.cast_pos.mpr hAs_pos) (pow_pos (Nat.cast_pos.mpr (lcmUpTo_pos n)) s)
      exact hLF_ne ((mul_eq_zero.mp hzInt).resolve_left hpos.ne')
    have h1z : (1 : ℝ) ≤ |(zInt : ℝ)| := by
      have : (1 : ℤ) ≤ |zInt| := Int.one_le_abs hz_ne
      exact_mod_cast this
    rw [← hzInt, abs_mul, abs_of_pos (mul_pos (Nat.cast_pos.mpr hAs_pos)
      (pow_pos (Nat.cast_pos.mpr (lcmUpTo_pos n)) s))] at h1z
    exact h1z
  have hLbd_pos : 0 < L_bd := Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.succ_pos _)) _
  have hLF_upper : |zetaLinearForm n s Bset primeGrid Ppoly (basisV n j)| ≤
      4 * ((D_half + 1 : ℕ) : ℝ) * (u : ℝ) * (CW : ℝ) * L_bd *
      envelopeK n (T : ℝ) ^ (-((s : ℝ) - (D : ℝ) / (n : ℝ) - (dstar + (cOff : ℝ) / (n : ℝ)) - 2)) * C_hurw := by
    have hexp_le : ((D / n + 1 : ℕ) : ℝ) + ((j / n + 1 : ℕ) : ℝ) ≤
        (s : ℝ) - ((s : ℝ) - (D : ℝ) / (n : ℝ) - (dstar + (cOff : ℝ) / (n : ℝ)) - 2) := by
      have h1 : ((D / n : ℕ) : ℝ) ≤ (D : ℝ) / (n : ℝ) := by
        rw [le_div_iff₀ hn_posR]; exact_mod_cast Nat.div_mul_le_self D n
      have hj_le : j ≤ d_test := by
        have : j < (k * D - R.card) + k * (2 * s + 2 * (Bset.biUnion primeGrid).card) + 1 := hj_lt
        rw [← hU_eq] at this; dsimp [d_test]; omega
      have h2 : ((j / n : ℕ) : ℝ) ≤ (d_test : ℝ) / (n : ℝ) := by
        rw [le_div_iff₀ hn_posR]
        exact_mod_cast (Nat.div_mul_le_self j n).trans hj_le
      have h3 : (d_test : ℝ) / (n : ℝ) ≤ dstar + (cOff : ℝ) / (n : ℝ) := by
        rw [div_le_iff₀ hn_posR, add_mul, div_mul_cancel₀ _ hn_posR.ne']; exact hd_bound
      push_cast; linarith
    rw [hChurw_eq]
    exact finite_cutoff_tail_bound Bset Ppoly hs3 hn_pos hTn_ge hD_eq hΘ_rg hLbd_pos.le hdec_m
      hexp_le hP_basis_bd' hP_tail_zero
  have hΛ0 : 0 ≤ Λstar := by
    rw [hΛstar_eq]
    have h1 : (1 : ℝ) ≤ (pMax : ℝ) := by exact_mod_cast (show 1 ≤ pMax by omega)
    have h2 : (0 : ℝ) < (pMax : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (pMax : ℝ) := by exact_mod_cast hpMax
      linarith
    exact div_nonneg (mul_nonneg (by positivity) (Real.log_nonneg h1)) h2.le
  have hF_pos : 0 < F_n := by
    rw [hFn_eq]
    exact Nat.mul_pos (by omega) hZ_pos
  have hH_le : (H_n : ℝ) ≤ 2 * (CW : ℝ) * Real.exp ((D : ℝ) * Λstar) * envelopeK n (T : ℝ) ^ (D / n + 1) + 1 := by
    have hKT0 : 0 ≤ envelopeK n (T : ℝ) := zero_le_one.trans (one_le_envelopeK n (Nat.cast_nonneg T))
    have hH0 : 0 ≤ Hreal := by dsimp [Hreal]; positivity
    have h := (Nat.ceil_lt_add_one hH0).le
    dsimp [Hreal] at h
    linarith
  exact finite_cutoff_log_contra hn_pos hTn_ge hη_pos hu_pos hCW_pos hAs_pos hF_pos hChurw_pos
    hΛ0 rfl (by rw [hM_eq]; push_cast; rfl) hH_le hMF_ge hCconst hCconstM hUexp_eq hUneg
    (hge1.trans (mul_le_mul_of_nonneg_left hLF_upper (by positivity)))

set_option maxHeartbeats 800000 in
/-- **Finite Cutoff Criterion (`paper.tex` Section 9, eq. (13))**:
If a finite set `Bset` of primes `≤ pMax` of cardinality `K` and totient sum `Z = ∑ (p - 1)`
satisfies the degree and exponent inequalities for odd `s ≥ 3`, `0 ≤ r < K`, `2r ≤ s - 1`,
`τ ≥ 1`, `η > 0`, then `oddZetaIrrationalCount s ≥ r + 1`. -/
theorem finite_cutoff_criterion {s pMax r : ℕ} (hs_odd : Odd s) (hs3 : 3 ≤ s)
    (Bset : Finset ℕ) (hpMax : 2 ≤ pMax)
    (hBprime : ∀ p ∈ Bset, p.Prime ∧ p ≤ pMax)
    (hrK : r < Bset.card) (h2r : 2 * r ≤ s - 1)
    (τ η : ℚ) (hτ1 : 1 ≤ τ) (hη0 : 0 < η)
    (hDstar_ge : (1 + 2 * (τ : ℝ)) * ((pMax : ℝ) - 1) ≤
      (1 + 2 * (τ : ℝ)) * (1 + (η : ℝ)) * ((∑ p ∈ Bset, (p - 1) : ℕ) : ℝ) / ((Bset.card - r : ℕ) : ℝ))
    (hdecay : 0 < (s : ℝ) -
      (1 + 2 * (τ : ℝ)) * (1 + (η : ℝ)) * ((∑ p ∈ Bset, (p - 1) : ℕ) : ℝ) / ((Bset.card - r : ℕ) : ℝ) -
      (1 + 2 * (τ : ℝ)) * (η : ℝ) * ((∑ p ∈ Bset, (p - 1) : ℕ) : ℝ) - 2)
    (hcrit : (s : ℝ) -
      ((s : ℝ) -
        (1 + 2 * (τ : ℝ)) * (1 + (η : ℝ)) * ((∑ p ∈ Bset, (p - 1) : ℕ) : ℝ) / ((Bset.card - r : ℕ) : ℝ) -
        (1 + 2 * (τ : ℝ)) * (η : ℝ) * ((∑ p ∈ Bset, (p - 1) : ℕ) : ℝ) - 2) * growthRateI (τ : ℝ) +
      (((1 + 2 * (τ : ℝ)) * (1 + (η : ℝ)) * ((∑ p ∈ Bset, (p - 1) : ℕ) : ℝ) / ((Bset.card - r : ℕ) : ℝ)) *
          ((pMax : ℝ) * Real.log (pMax : ℝ) / ((pMax : ℝ) - 1) + growthRateI (τ : ℝ)) +
        growthRateI (τ : ℝ)) / (η : ℝ) < 0) :
    r + 1 ≤ oddZetaIrrationalCount s := by
  classical
  by_contra hlt
  have hle_r : oddZetaIrrationalCount s ≤ r := by omega
  set K := Bset.card
  set Z := ∑ p ∈ Bset, (p - 1)
  set u := K - r
  have hu_pos : 0 < u := by omega
  have hK_pos : 0 < K := by omega
  have hZ_pos : 0 < Z := by
    have hne : Bset.Nonempty := Finset.card_pos.mp hK_pos
    rcases hne with ⟨p₀, hp₀⟩
    have hp02 : 2 ≤ p₀ := (hBprime p₀ hp₀).1.two_le
    calc
      0 < p₀ - 1 := by omega
      _ ≤ ∑ p ∈ Bset, (p - 1) := Finset.single_le_sum (f := fun p => p - 1) (fun _ _ => Nat.zero_le _) hp₀
  set Dstar : ℝ := (1 + 2 * (τ : ℝ)) * (1 + (η : ℝ)) * (Z : ℝ) / (u : ℝ)
  set dstar : ℝ := (1 + 2 * (τ : ℝ)) * (η : ℝ) * (Z : ℝ)
  set Λstar : ℝ := (pMax : ℝ) * Real.log (pMax : ℝ) / ((pMax : ℝ) - 1)
  -- Step 1: Pad the irrational odd indices up to `s` to a subset `Iset ⊆ oddIndicesUpTo s` of size `r`.
  set IrrSet : Finset ℕ := (oddIndicesUpTo s).filter (fun m => Irrational ((riemannZeta (m : ℂ)).re))
  have hIrr_sub : IrrSet ⊆ oddIndicesUpTo s := Finset.filter_subset _ _
  have hIrr_card : IrrSet.card ≤ r := hle_r
  have hOdd_card : r ≤ (oddIndicesUpTo s).card := by
    rcases hs_odd with ⟨m, rfl⟩
    have hm1 : 1 ≤ m := by omega
    have hrew : 2 * m + 1 = 2 * (m - 1) + 3 := by omega
    rw [hrew, oddIndicesUpTo_card_odd]; omega
  have hPad_ex : ∃ Iset : Finset ℕ, IrrSet ⊆ Iset ∧ Iset ⊆ oddIndicesUpTo s ∧ Iset.card = r := by
    have hdiff_le : r - IrrSet.card ≤ (oddIndicesUpTo s \ IrrSet).card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hIrr_sub]; omega
    rcases Finset.exists_subset_card_eq hdiff_le with ⟨Extra, hExtra_sub, hExtra_card⟩
    refine ⟨IrrSet ∪ Extra, Finset.subset_union_left,
      Finset.union_subset hIrr_sub (hExtra_sub.trans Finset.sdiff_subset), ?_⟩
    have hdisj : Disjoint IrrSet Extra :=
      Disjoint.mono_right hExtra_sub disjoint_sdiff_self_right
    rw [Finset.card_union_of_disjoint hdisj, hExtra_card]; omega
  rcases hPad_ex with ⟨Iset, hIrr_I, hI_odd, hI_card⟩
  -- Step 2: Obtain the `n`-independent clearing integer `A_s` from `integerization_lemma`.
  have hI_covers : ∀ i ∈ oddIndicesUpTo s, Irrational (zetaNat i) → i ∈ Iset := by
    intro i hi hirr
    apply hIrr_I
    rw [Finset.mem_filter]
    refine ⟨hi, ?_⟩
    have hi2 : 2 ≤ i := by have := (mem_oddIndicesUpTo.mp hi).1; omega
    rwa [← zetaNat_eq_re_riemannZeta hi2]
  rcases integerization_lemma s hs_odd hs3 Iset hI_covers with ⟨A_s, hAs_pos, hIntLemma⟩
  -- Step 3: Build the fixed `n`-independent elimination kernel basis `W : Fin u → Fin K → ℤ`.
  let embB := Bset.orderEmbOfFin rfl
  let embI := Iset.orderEmbOfFin hI_card
  rcases exists_elim_kernel_basis hrK (fun j => embB j)
      (fun j => (hBprime _ (Finset.orderEmbOfFin_mem Bset rfl j)).1.one_lt) embB.injective
      (fun i => embI i)
      (fun i => lt_of_lt_of_le (by norm_num) (mem_oddIndicesUpTo.mp (hI_odd (Finset.orderEmbOfFin_mem Iset hI_card i))).1)
      embI.strictMono with ⟨W, detA, hdetA, hW_elim, hW_diag⟩
  let CW : ℕ := (∑ t : Fin u, ∑ j : Fin K, (W t j).natAbs) + 1
  have hCW_pos : 0 < CW := by positivity
  have hW_le : ∀ (t : Fin u) (j : Fin K), |W t j| ≤ (CW : ℤ) := by
    intro t j
    have h1 : (W t j).natAbs ≤ ∑ t' : Fin u, ∑ j' : Fin K, (W t' j').natAbs := by
      calc
        (W t j).natAbs ≤ ∑ j' : Fin K, (W t j').natAbs :=
          Finset.single_le_sum (f := fun j' => (W t j').natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
        _ ≤ ∑ t' : Fin u, ∑ j' : Fin K, (W t' j').natAbs :=
          Finset.single_le_sum (f := fun t' => ∑ j' : Fin K, (W t' j').natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)
    have h2 : (W t j).natAbs ≤ CW := by dsimp [CW]; omega
    exact_mod_cast (show |W t j| = ((W t j).natAbs : ℤ) from (Int.natCast_natAbs _).symm).trans_le (by exact_mod_cast h2)
  -- Constants independent of `n`:
  let U : Finset ℚ := Bset.biUnion primeGrid
  have hU_card : U.card = Z := by
    dsimp [U]
    rw [Finset.card_biUnion (fun p hp q hq hne => primeGrid_disjoint (hBprime p hp).1 (hBprime q hq).1 hne)]
    exact Finset.sum_congr rfl (fun p hp => primeGrid_card (hBprime p hp).1)
  let C_hurw : ℝ := ∑ p ∈ Bset, ∑ θ ∈ primeGrid p, hurwitzZetaNat s (θ : ℝ)
  have hChurw_pos : 0 < C_hurw := by
    dsimp [C_hurw]
    have hne : Bset.Nonempty := Finset.card_pos.mp hK_pos
    rcases hne with ⟨p₀, hp₀⟩
    have hp02 : 2 ≤ p₀ := (hBprime p₀ hp₀).1.two_le
    let θ0 : ℚ := (1 : ℚ) / (p₀ : ℚ)
    have hθ0_mem : θ0 ∈ primeGrid p₀ :=
      Finset.mem_image.mpr ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, hp02⟩, by simp [θ0]⟩
    have hpos_term : ∀ p ∈ Bset, ∀ θ ∈ primeGrid p, 0 < hurwitzZetaNat s (θ : ℝ) := by
      intro p hp θ hθ
      have hθR : (0 : ℝ) < (θ : ℝ) := by
        rcases Finset.mem_image.mp hθ with ⟨a, ha, rfl⟩
        simp only [Finset.mem_Ico] at ha
        have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (hBprime p hp).1.pos
        have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (show 0 < a by omega)
        push_cast; positivity
      unfold hurwitzZetaNat
      have hsumm := summable_hurwitzZetaNat (show 2 ≤ s by omega) hθR
      have h0 : 0 < 1 / (((0 : ℕ) : ℝ) + (θ : ℝ)) ^ s := by positivity
      exact lt_of_lt_of_le h0 (hsumm.le_tsum 0 (fun ν _ => by positivity))
    calc
      0 < hurwitzZetaNat s (θ0 : ℝ) := hpos_term p₀ hp₀ θ0 hθ0_mem
      _ ≤ ∑ θ ∈ primeGrid p₀, hurwitzZetaNat s (θ : ℝ) :=
          Finset.single_le_sum (fun θ hθ => (hpos_term p₀ hp₀ θ hθ).le) hθ0_mem
      _ ≤ ∑ p ∈ Bset, ∑ θ ∈ primeGrid p, hurwitzZetaNat s (θ : ℝ) :=
          Finset.single_le_sum (fun p hp => Finset.sum_nonneg (fun θ hθ => (hpos_term p hp θ hθ).le)) hp₀
  -- Step 4: Take `n(m) = 2 * τ.den * m` and show the limiting exponent is `< 0`, so pick one large `m`.
  have hτ_pos : (0 : ℝ) < (τ : ℝ) := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hτ1)
  have hη_pos : (0 : ℝ) < (η : ℝ) := by exact_mod_cast hη0
  let step : ℕ := 2 * τ.den
  have hstep_pos : 0 < step := by dsimp [step]; have := τ.pos; omega
  let nOf : ℕ → ℕ := fun m => step * m
  have hnOf_tendsto : Tendsto nOf atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr (fun N => ⟨N, fun m hm => by dsimp [nOf]; nlinarith⟩)
  have hlim_dn : Tendsto (fun m => Real.log (lcmUpTo (nOf m) : ℝ) / (nOf m : ℝ)) atTop (nhds 1) :=
    log_lcmUpTo_div_tendsto_one.comp hnOf_tendsto
  have hlim_K : Tendsto (fun m => Real.log (envelopeK (nOf m) ((τ : ℝ) * (nOf m : ℝ))) / (nOf m : ℝ))
      atTop (nhds (growthRateI (τ : ℝ))) :=
    (log_envelopeK_div_tendsto hτ_pos).comp hnOf_tendsto
  let cOff : ℕ := u * (2 * s + 3 * Z) + 2 * u + 1
  let DOf : ℕ → ℕ := fun m =>
    2 * Nat.ceil ((1 + (η : ℝ)) * ((1 + 2 * (τ : ℝ)) * (nOf m : ℝ) * (Z : ℝ) / 2) / (u : ℝ))
  let DvalOf : ℕ → ℝ := fun m => (DOf m : ℝ) / (nOf m : ℝ)
  have hDval_lim : Tendsto DvalOf atTop (nhds Dstar) := by
    have hupper : Tendsto (fun m => 2 / (nOf m : ℝ)) atTop (nhds 0) :=
      (tendsto_const_div_atTop_nhds_zero_nat 2).comp hnOf_tendsto
    have hdiff : Tendsto (fun m => DvalOf m - Dstar) atTop (nhds 0) := by
      refine squeeze_zero' ?_ ?_ hupper
      · filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
        have hn_pos : (0 : ℝ) < (nOf m : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hstep_pos hm)
        have hceil := Nat.le_ceil ((1 + (η : ℝ)) * ((1 + 2 * (τ : ℝ)) * (nOf m : ℝ) * (Z : ℝ) / 2) / (u : ℝ))
        have h1 : Dstar * (nOf m : ℝ) ≤ (DOf m : ℝ) := by
          dsimp [DOf, Dstar]; push_cast
          have : 2 * ((1 + (η : ℝ)) * ((1 + 2 * (τ : ℝ)) * (nOf m : ℝ) * (Z : ℝ) / 2) / (u : ℝ)) =
              (1 + 2 * (τ : ℝ)) * (1 + (η : ℝ)) * (Z : ℝ) / (u : ℝ) * (nOf m : ℝ) := by ring
          linarith
        dsimp [DvalOf]; rw [sub_nonneg, le_div_iff₀ hn_pos]; exact h1
      · filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
        have hn_pos : (0 : ℝ) < (nOf m : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hstep_pos hm)
        have hceil := (Nat.ceil_lt_add_one (by positivity :
          0 ≤ (1 + (η : ℝ)) * ((1 + 2 * (τ : ℝ)) * (nOf m : ℝ) * (Z : ℝ) / 2) / (u : ℝ))).le
        have h1 : (DOf m : ℝ) ≤ Dstar * (nOf m : ℝ) + 2 := by
          dsimp [DOf, Dstar]; push_cast
          have : 2 * ((1 + (η : ℝ)) * ((1 + 2 * (τ : ℝ)) * (nOf m : ℝ) * (Z : ℝ) / 2) / (u : ℝ)) =
              (1 + 2 * (τ : ℝ)) * (1 + (η : ℝ)) * (Z : ℝ) / (u : ℝ) * (nOf m : ℝ) := by ring
          linarith
        dsimp [DvalOf]; rw [sub_le_iff_le_add, div_le_iff₀ hn_pos]
        have hrew : (2 / (nOf m : ℝ) + Dstar) * (nOf m : ℝ) = Dstar * (nOf m : ℝ) + 2 := by field_simp; ring
        linarith
    simpa using hdiff.add_const Dstar
  let Cconst : ℝ := (A_s : ℝ) * 4 * (u : ℝ) * (CW : ℝ) * C_hurw
  let CconstM : ℝ := 2 * (u : ℝ) * (CW : ℝ) + (u : ℝ) + 1
  have hlog_poly_lim : ∀ (c₁ c₂ : ℝ), 0 < c₁ → 0 < c₂ →
      Tendsto (fun m => Real.log (c₁ * (nOf m : ℝ) + c₂) / (nOf m : ℝ)) atTop (nhds 0) := by
    intro c₁ c₂ hc₁ hc₂
    have hlog_n : Tendsto (fun k : ℕ => Real.log (k : ℝ) / (k : ℝ)) atTop (nhds 0) := by
      have := Real.tendsto_pow_log_div_pow_atTop 1 1 one_pos
      simp only [rpow_one] at this
      exact this.comp tendsto_natCast_atTop_atTop
    have hup : Tendsto (fun m => (Real.log (c₁ + c₂) + Real.log (nOf m : ℝ)) / (nOf m : ℝ)) atTop (nhds 0) := by
      have h1 := (tendsto_const_div_atTop_nhds_zero_nat (Real.log (c₁ + c₂))).comp hnOf_tendsto
      have h2 := hlog_n.comp hnOf_tendsto
      simpa [add_div] using h1.add h2
    refine squeeze_zero' ?_ ?_ hup
    · filter_upwards [eventually_ge_atTop (Nat.ceil (1 / c₁) + 1)] with m hm
      have hn_pos : (0 : ℝ) < (nOf m : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hstep_pos (by omega))
      have hge1 : 1 ≤ c₁ * (nOf m : ℝ) + c₂ := by
        have hm1 : 1 / c₁ ≤ (m : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (show Nat.ceil (1 / c₁) ≤ m by omega))
        have hstep1 : (1 : ℝ) ≤ (step : ℝ) := by exact_mod_cast hstep_pos
        have hnm : (m : ℝ) ≤ (nOf m : ℝ) := by dsimp [nOf]; push_cast; nlinarith
        have : 1 ≤ c₁ * (nOf m : ℝ) := by
          have := (div_le_iff₀ hc₁).mp (hm1.trans hnm)
          linarith
        linarith
      exact div_nonneg (Real.log_nonneg hge1) hn_pos.le
    · filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
      have hn_pos : (0 : ℝ) < (nOf m : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hstep_pos hm)
      have hn1 : (1 : ℝ) ≤ (nOf m : ℝ) := by exact_mod_cast Nat.mul_pos hstep_pos hm
      have hle : c₁ * (nOf m : ℝ) + c₂ ≤ (c₁ + c₂) * (nOf m : ℝ) := by nlinarith
      rw [← Real.log_mul (by positivity) hn_pos.ne']
      exact div_le_div_of_nonneg_right (Real.log_le_log (by positivity) hle) hn_pos.le
  -- Combined upper-bound expression whose limit is `< 0`:
  let Uexp : ℕ → ℝ := fun m =>
    Real.log (Cconst * ((DOf m / 2 + 1 : ℕ) : ℝ)) / (nOf m : ℝ) +
    (s : ℝ) * (Real.log (lcmUpTo (nOf m) : ℝ) / (nOf m : ℝ)) +
    (DvalOf m * Λstar + (DvalOf m + 1) * (Real.log (envelopeK (nOf m) ((τ : ℝ) * (nOf m : ℝ))) / (nOf m : ℝ)) +
      Real.log (CconstM * ((DOf m / 2 + 1 : ℕ) : ℝ) + 1) / (nOf m : ℝ)) / (η : ℝ) -
    ((s : ℝ) - DvalOf m - (dstar + (cOff : ℝ) / (nOf m : ℝ)) - 2) *
      (Real.log (envelopeK (nOf m) ((τ : ℝ) * (nOf m : ℝ))) / (nOf m : ℝ))
  have hUexp_lim : Tendsto Uexp atTop (nhds (
      (s : ℝ) - ((s : ℝ) - Dstar - dstar - 2) * growthRateI (τ : ℝ) +
      (Dstar * (Λstar + growthRateI (τ : ℝ)) + growthRateI (τ : ℝ)) / (η : ℝ))) := by
    have hD_le_lin : ∀ᶠ m in atTop, ((DOf m / 2 + 1 : ℕ) : ℝ) ≤ (Dstar + 1) * (nOf m : ℝ) + 2 := by
      filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
      have hceil := (Nat.ceil_lt_add_one (by positivity :
        0 ≤ (1 + (η : ℝ)) * ((1 + 2 * (τ : ℝ)) * (nOf m : ℝ) * (Z : ℝ) / 2) / (u : ℝ))).le
      have hD : ((DOf m / 2 : ℕ) : ℝ) ≤ Dstar / 2 * (nOf m : ℝ) + 1 := by
        dsimp [DOf, Dstar]; rw [Nat.mul_div_cancel_left _ two_pos]
        have : (1 + (η : ℝ)) * ((1 + 2 * (τ : ℝ)) * (nOf m : ℝ) * (Z : ℝ) / 2) / (u : ℝ) =
            (1 + 2 * (τ : ℝ)) * (1 + (η : ℝ)) * (Z : ℝ) / (u : ℝ) / 2 * (nOf m : ℝ) := by ring
        linarith
      have hDstar0 : 0 ≤ Dstar := by positivity
      have hn0 : (0 : ℝ) ≤ (nOf m : ℝ) := Nat.cast_nonneg _
      push_cast; nlinarith
    have hlog1 : Tendsto (fun m => Real.log (Cconst * ((DOf m / 2 + 1 : ℕ) : ℝ)) / (nOf m : ℝ)) atTop (nhds 0) := by
      have hCpos : 0 < Cconst := by dsimp [Cconst]; positivity
      have hhi := hlog_poly_lim (Cconst * (Dstar + 1)) (Cconst * 2) (by positivity) (by positivity)
      have hlo : Tendsto (fun m => Real.log Cconst / (nOf m : ℝ)) atTop (nhds 0) :=
        (tendsto_const_div_atTop_nhds_zero_nat _).comp hnOf_tendsto
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
      · filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
        have hn_pos : (0 : ℝ) < (nOf m : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hstep_pos hm)
        apply div_le_div_of_nonneg_right _ hn_pos.le
        apply Real.log_le_log hCpos
        have h1 : (1 : ℝ) ≤ ((DOf m / 2 + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos _
        nlinarith
      · filter_upwards [hD_le_lin, eventually_gt_atTop (0 : ℕ)] with m hDm hm
        have hn_pos : (0 : ℝ) < (nOf m : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hstep_pos hm)
        apply div_le_div_of_nonneg_right _ hn_pos.le
        apply Real.log_le_log (by positivity)
        nlinarith
    have hlog2 : Tendsto (fun m => Real.log (CconstM * ((DOf m / 2 + 1 : ℕ) : ℝ) + 1) / (nOf m : ℝ)) atTop (nhds 0) := by
      have hCMpos : 0 < CconstM := by dsimp [CconstM]; positivity
      have hhi := hlog_poly_lim (CconstM * (Dstar + 1)) (CconstM * 2 + 1) (by positivity) (by positivity)
      refine squeeze_zero' ?_ ?_ hhi
      · filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
        have hn_pos : (0 : ℝ) < (nOf m : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hstep_pos hm)
        have hge1 : 1 ≤ CconstM * ((DOf m / 2 + 1 : ℕ) : ℝ) + 1 := by
          have : 0 ≤ CconstM * ((DOf m / 2 + 1 : ℕ) : ℝ) := by positivity
          linarith
        exact div_nonneg (Real.log_nonneg hge1) hn_pos.le
      · filter_upwards [hD_le_lin, eventually_gt_atTop (0 : ℕ)] with m hDm hm
        have hn_pos : (0 : ℝ) < (nOf m : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hstep_pos hm)
        apply div_le_div_of_nonneg_right _ hn_pos.le
        apply Real.log_le_log (by positivity)
        nlinarith
    have hcOff_lim : Tendsto (fun m => (cOff : ℝ) / (nOf m : ℝ)) atTop (nhds 0) :=
      (tendsto_const_div_atTop_nhds_zero_nat _).comp hnOf_tendsto
    have hcomb := ((hlog1.add (hlim_dn.const_mul (s : ℝ))).add
      ((((hDval_lim.mul_const Λstar).add ((hDval_lim.add_const 1).mul hlim_K)).add hlog2).div_const (η : ℝ))).sub
      ((((tendsto_const_nhds (x := (s : ℝ))).sub hDval_lim).sub ((tendsto_const_nhds (x := dstar)).add hcOff_lim) |>.sub_const 2).mul hlim_K)
    convert hcomb using 2
    ring
  have hev_neg : ∀ᶠ m in atTop, Uexp m < 0 := hUexp_lim.eventually (gt_mem_nhds hcrit)
  have hev_decay : ∀ᶠ m in atTop, 0 < (s : ℝ) - DvalOf m - (dstar + (cOff : ℝ) / (nOf m : ℝ)) - 2 := by
    have hlim_dec : Tendsto (fun m => (s : ℝ) - DvalOf m - (dstar + (cOff : ℝ) / (nOf m : ℝ)) - 2)
        atTop (nhds ((s : ℝ) - Dstar - dstar - 2)) := by
      have hcOff_lim : Tendsto (fun m => (cOff : ℝ) / (nOf m : ℝ)) atTop (nhds 0) :=
        (tendsto_const_div_atTop_nhds_zero_nat _).comp hnOf_tendsto
      have h := (((tendsto_const_nhds (x := (s : ℝ))).sub hDval_lim).sub
        ((tendsto_const_nhds (x := dstar)).add hcOff_lim)).sub_const 2
      simpa using h
    exact hlim_dec.eventually (lt_mem_nhds hdecay)
  have hev_big : ∀ᶠ m in atTop, 1 ≤ m ∧ u < nOf m ∧ 0 < nOf m :=
    (eventually_ge_atTop (u + 1)).mono (fun m hm => ⟨by omega, by dsimp [nOf]; nlinarith, Nat.mul_pos hstep_pos (by omega)⟩)
  rcases ((hev_neg.and hev_decay).and hev_big).exists with ⟨m, ⟨⟨hUneg, hdec_m⟩, ⟨hm1, hun, hn_pos⟩⟩⟩
  -- Fix `n = nOf m`, `T = τ * n`, `D = DOf m`, `D_half = D / 2`, `F_n = (T + n/2) * Z`, `M = u * (D_half + 1)`.
  set n := nOf m
  have hn_even : Even n := ⟨τ.den * m, by dsimp [n, nOf, step]; ring⟩
  have hn_posR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hτ_num_pos : 0 < τ.num := Rat.num_pos.mpr (lt_of_lt_of_le zero_lt_one hτ1)
  set T : ℕ := 2 * τ.num.toNat * m
  have hT_eq : (T : ℚ) = τ * (n : ℚ) := by
    dsimp [T, n, nOf, step]
    have hnum : (τ.num.toNat : ℚ) = (τ.num : ℚ) := by exact_mod_cast Int.toNat_of_nonneg hτ_num_pos.le
    have hτ_mul : τ * (τ.den : ℚ) = (τ.num : ℚ) := Rat.mul_den_eq_num τ
    push_cast; rw [hnum]
    linear_combination -2 * (m : ℚ) * hτ_mul
  have hT_eqR : (T : ℝ) = (τ : ℝ) * (n : ℝ) := by exact_mod_cast hT_eq
  have hTn_ge : (n : ℝ) ≤ (T : ℝ) := by
    rw [hT_eqR]
    have hτ1R : (1 : ℝ) ≤ (τ : ℝ) := by exact_mod_cast hτ1
    nlinarith
  set nHalf : ℕ := τ.den * m
  have hn_eq_half : n = 2 * nHalf := by dsimp [n, nOf, step, nHalf]; ring
  set F_n : ℕ := (T + nHalf) * Z
  have hFn_eqR : (F_n : ℝ) = (1 + 2 * (τ : ℝ)) * (n : ℝ) * (Z : ℝ) / 2 := by
    dsimp [F_n]; push_cast
    have h1 : (nHalf : ℝ) = (n : ℝ) / 2 := by rw [hn_eq_half]; push_cast; ring
    rw [hT_eqR, h1]; ring
  set D_half : ℕ := Nat.ceil ((1 + (η : ℝ)) * ((1 + 2 * (τ : ℝ)) * (n : ℝ) * (Z : ℝ) / 2) / (u : ℝ))
  set D : ℕ := 2 * D_half
  have hD_eq : D = DOf m := rfl
  set M_var : ℕ := u * (D_half + 1)
  have hMF_ge : (η : ℝ) * (F_n : ℝ) ≤ ((M_var - F_n : ℕ) : ℝ) := by
    have hceil : (1 + (η : ℝ)) * (F_n : ℝ) / (u : ℝ) ≤ (D_half : ℝ) := by rw [hFn_eqR]; exact Nat.le_ceil _
    have huR : (0 : ℝ) < (u : ℝ) := Nat.cast_pos.mpr hu_pos
    have huD : (1 + (η : ℝ)) * (F_n : ℝ) ≤ (u : ℝ) * (D_half : ℝ) := by
      have := (div_le_iff₀ huR).mp hceil; linarith
    have hFM_lt : F_n < M_var := by
      have h1 : (F_n : ℝ) < (M_var : ℝ) := by
        dsimp [M_var]; push_cast; have hF0 : (0 : ℝ) ≤ (F_n : ℝ) := Nat.cast_nonneg _; nlinarith
      exact_mod_cast h1
    rw [Nat.cast_sub hFM_lt.le]
    dsimp [M_var]; push_cast; linarith
  have hFM_lt : F_n < M_var := by
    have hFpos : 0 < F_n := Nat.mul_pos (by dsimp [T, nHalf]; positivity) hZ_pos
    have h1 : (0 : ℝ) < ((M_var - F_n : ℕ) : ℝ) := lt_of_lt_of_le (by positivity) hMF_ge
    have h2 : 0 < M_var - F_n := by exact_mod_cast h1
    omega
  have hD_le_Dstar : (D : ℝ) ≤ Dstar * (n : ℝ) + 2 := by
    have hceil := (Nat.ceil_lt_add_one (by positivity :
      0 ≤ (1 + (η : ℝ)) * ((1 + 2 * (τ : ℝ)) * (n : ℝ) * (Z : ℝ) / 2) / (u : ℝ))).le
    dsimp [D, D_half, Dstar]; push_cast
    have : 2 * ((1 + (η : ℝ)) * ((1 + 2 * (τ : ℝ)) * (n : ℝ) * (Z : ℝ) / 2) / (u : ℝ)) =
        (1 + 2 * (τ : ℝ)) * (1 + (η : ℝ)) * (Z : ℝ) / (u : ℝ) * (n : ℝ) := by ring
    linarith
  have hDh_eq : DOf m / 2 = D_half := by dsimp [DOf, D_half]; exact Nat.mul_div_cancel_left _ two_pos
  have hDval_eq : DvalOf m = (D : ℝ) / (n : ℝ) := rfl
  exact finite_cutoff_fixed_n_contra (Cconst := Cconst) (CconstM := CconstM)
    (Dstar := Dstar) (dstar := dstar) (Λstar := Λstar) (C_hurw := C_hurw) (UexpVal := Uexp m)
    hs_odd hs3 Bset Iset U hpMax hBprime hrK hI_odd hI_card
    hτ1 hη0 hn_pos hn_even hn_eq_half hun hT_eqR hTn_ge rfl rfl rfl hFM_lt hMF_ge
    rfl rfl rfl hDstar_ge hD_le_Dstar rfl rfl hU_card rfl hChurw_pos hAs_pos hCW_pos
    hIntLemma W detA hdetA hW_elim hW_diag hW_le (by dsimp [Cconst]; ring) rfl hdec_m
    (by dsimp [Uexp]; rw [← hT_eqR, hDh_eq, hDval_eq])
    hUneg

/-! ## Part 4: Computable rational certification and the 5 unconditional cutoffs -/

/-- Exact rational enclosure for `I(7 / 4) = (11/4) log(11/4) - (7/4) log(7/4) ∈ [1.8025, 1.8026]`. -/
lemma growthRateI_7_4_bounds :
    ((18025 / 10000 : ℚ) : ℝ) ≤ growthRateI ((7 / 4 : ℚ) : ℝ) ∧
      growthRateI ((7 / 4 : ℚ) : ℝ) ≤ ((18026 / 10000 : ℚ) : ℝ) := by
  have h11 := RationalLogBounds.sound (11 / 4) 1 6 (by norm_num) (by unfold RationalLogBounds.mantissa; norm_num)
  have h7 := RationalLogBounds.sound (7 / 4) 0 6 (by norm_num) (by unfold RationalLogBounds.mantissa; norm_num)
  have h11_lo : ((101159 / 100000 : ℚ) : ℝ) ≤ (RationalLogBounds.lower (11 / 4) 1 6 : ℝ) := by
    exact_mod_cast (by
      norm_num [RationalLogBounds.lower, RationalLogBounds.unitLower, RationalLogBounds.logTwoLower,
        RationalLogBounds.atanhLower, RationalLogBounds.mantissa, RationalLogBounds.argument,
        Finset.sum_range_succ] : (101159 / 100000 : ℚ) ≤ RationalLogBounds.lower (11 / 4) 1 6)
  have h11_hi : (RationalLogBounds.upper (11 / 4) 1 6 : ℝ) ≤ ((1011605 / 1000000 : ℚ) : ℝ) := by
    exact_mod_cast (by
      norm_num [RationalLogBounds.upper, RationalLogBounds.unitUpper, RationalLogBounds.logTwoUpper,
        RationalLogBounds.atanhUpper, RationalLogBounds.atanhLower, RationalLogBounds.atanhError,
        RationalLogBounds.mantissa, RationalLogBounds.argument,
        Finset.sum_range_succ] : RationalLogBounds.upper (11 / 4) 1 6 ≤ 1011605 / 1000000)
  have h7_lo : ((559615 / 1000000 : ℚ) : ℝ) ≤ (RationalLogBounds.lower (7 / 4) 0 6 : ℝ) := by
    exact_mod_cast (by
      norm_num [RationalLogBounds.lower, RationalLogBounds.unitLower, RationalLogBounds.atanhLower,
        RationalLogBounds.mantissa, RationalLogBounds.argument,
        Finset.sum_range_succ] : (559615 / 1000000 : ℚ) ≤ RationalLogBounds.lower (7 / 4) 0 6)
  have h7_hi : (RationalLogBounds.upper (7 / 4) 0 6 : ℝ) ≤ ((55962 / 100000 : ℚ) : ℝ) := by
    exact_mod_cast (by
      norm_num [RationalLogBounds.upper, RationalLogBounds.unitUpper, RationalLogBounds.atanhUpper,
        RationalLogBounds.atanhLower, RationalLogBounds.atanhError, RationalLogBounds.mantissa,
        RationalLogBounds.argument, Finset.sum_range_succ] : RationalLogBounds.upper (7 / 4) 0 6 ≤ 55962 / 100000)
  unfold growthRateI
  have h1 : (1 : ℝ) + ((7 / 4 : ℚ) : ℝ) = ((11 / 4 : ℚ) : ℝ) := by push_cast; norm_num
  rw [h1]
  push_cast at h11_lo h11_hi h7_lo h7_hi ⊢
  constructor <;> linarith [h11.1, h11.2, h7.1, h7.2]

/-- Certified rational checker for `finite_cutoff_criterion` with `τ = 7 / 4` and an explicit
rational upper bound `logpHi` on `Real.log pMax`. -/
lemma certify_finite_cutoff_7_4 {s pMax r K Z : ℕ} (hs_odd : Odd s) (hs3 : 3 ≤ s)
    (L : List ℕ) (hpMax : 2 ≤ pMax) (hL : checkPrimeList pMax K Z L = true)
    (hrK : r < K) (h2r : 2 * r ≤ s - 1)
    (η logpHi : ℚ) (hη0 : 0 < η) (hlogp : Real.log (pMax : ℝ) ≤ (logpHi : ℝ))
    (hDstar_ge : (9 : ℚ) / 2 * ((pMax : ℚ) - 1) ≤ (9 : ℚ) / 2 * (1 + η) * (Z : ℚ) / ((K - r : ℕ) : ℚ))
    (hdecay : 0 < (s : ℚ) - (9 : ℚ) / 2 * (1 + η) * (Z : ℚ) / ((K - r : ℕ) : ℚ) -
      (9 : ℚ) / 2 * η * (Z : ℚ) - 2)
    (hcritQ :
      let Ilo : ℚ := 18025 / 10000
      let Ihi : ℚ := 18026 / 10000
      let Λhi : ℚ := (pMax : ℚ) * logpHi / ((pMax : ℚ) - 1)
      let Dq : ℚ := (9 : ℚ) / 2 * (1 + η) * (Z : ℚ) / ((K - r : ℕ) : ℚ)
      let dq : ℚ := (9 : ℚ) / 2 * η * (Z : ℚ)
      (s : ℚ) - ((s : ℚ) - Dq - dq - 2) * Ilo + (Dq * (Λhi + Ihi) + Ihi) / η < 0) :
    r + 1 ≤ oddZetaIrrationalCount s := by
  rcases finset_of_checkPrimeList hL with ⟨hBprime, hKeq, hZeq⟩
  have hI := growthRateI_7_4_bounds
  set Ilo : ℚ := 18025 / 10000
  set Ihi : ℚ := 18026 / 10000
  set Λhi : ℚ := (pMax : ℚ) * logpHi / ((pMax : ℚ) - 1)
  have hΛ_hi : (pMax : ℝ) * Real.log (pMax : ℝ) / ((pMax : ℝ) - 1) ≤ (Λhi : ℝ) := by
    dsimp [Λhi]; push_cast
    have hp1 : (0 : ℝ) < (pMax : ℝ) - 1 := by
      have h2 : (2 : ℝ) ≤ (pMax : ℝ) := by exact_mod_cast hpMax
      linarith
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlogp (Nat.cast_nonneg pMax)) hp1.le
  refine finite_cutoff_criterion hs_odd hs3 L.toFinset hpMax hBprime (by rwa [hKeq]) h2r (7 / 4) η
    (by norm_num) hη0 ?_ ?_ ?_
  · rw [hKeq, hZeq]
    have hR : (((9 : ℚ) / 2 * ((pMax : ℚ) - 1) : ℚ) : ℝ) ≤
        (((9 : ℚ) / 2 * (1 + η) * (Z : ℚ) / ((K - r : ℕ) : ℚ) : ℚ) : ℝ) := by exact_mod_cast hDstar_ge
    push_cast at hR ⊢; linarith
  · rw [hKeq, hZeq]
    have hR : (0 : ℝ) < (((s : ℚ) - (9 : ℚ) / 2 * (1 + η) * (Z : ℚ) / ((K - r : ℕ) : ℚ) -
        (9 : ℚ) / 2 * η * (Z : ℚ) - 2 : ℚ) : ℝ) := by exact_mod_cast hdecay
    push_cast at hR ⊢; linarith
  · rw [hKeq, hZeq]
    have hcritR : ((((s : ℚ) - ((s : ℚ) - (9 : ℚ) / 2 * (1 + η) * (Z : ℚ) / ((K - r : ℕ) : ℚ) -
        (9 : ℚ) / 2 * η * (Z : ℚ) - 2) * Ilo +
        (((9 : ℚ) / 2 * (1 + η) * (Z : ℚ) / ((K - r : ℕ) : ℚ)) * (Λhi + Ihi) + Ihi) / η) : ℚ) : ℝ) < 0 := by
      exact_mod_cast hcritQ
    have hdecR : (0 : ℝ) < (s : ℝ) - (9 / 2 : ℝ) * (1 + (η : ℝ)) * (Z : ℝ) / ((K - r : ℕ) : ℝ) -
        (9 / 2 : ℝ) * (η : ℝ) * (Z : ℝ) - 2 := by
      have hR : (0 : ℝ) < (((s : ℚ) - (9 : ℚ) / 2 * (1 + η) * (Z : ℚ) / ((K - r : ℕ) : ℚ) -
          (9 : ℚ) / 2 * η * (Z : ℚ) - 2 : ℚ) : ℝ) := by exact_mod_cast hdecay
      push_cast at hR; exact hR
    have hDq0 : (0 : ℝ) ≤ (9 / 2 : ℝ) * (1 + (η : ℝ)) * (Z : ℝ) / ((K - r : ℕ) : ℝ) := by
      have hηR : (0 : ℝ) < (η : ℝ) := by exact_mod_cast hη0
      positivity
    have hηR : (0 : ℝ) < (η : ℝ) := by exact_mod_cast hη0
    have h1 : ((s : ℝ) - (9 / 2 : ℝ) * (1 + (η : ℝ)) * (Z : ℝ) / ((K - r : ℕ) : ℝ) -
        (9 / 2 : ℝ) * (η : ℝ) * (Z : ℝ) - 2) * (Ilo : ℝ) ≤
        ((s : ℝ) - (9 / 2 : ℝ) * (1 + (η : ℝ)) * (Z : ℝ) / ((K - r : ℕ) : ℝ) -
        (9 / 2 : ℝ) * (η : ℝ) * (Z : ℝ) - 2) * growthRateI ((7 / 4 : ℚ) : ℝ) :=
      mul_le_mul_of_nonneg_left hI.1 hdecR.le
    have h2 : (((9 / 2 : ℝ) * (1 + (η : ℝ)) * (Z : ℝ) / ((K - r : ℕ) : ℝ)) *
          ((pMax : ℝ) * Real.log (pMax : ℝ) / ((pMax : ℝ) - 1) + growthRateI ((7 / 4 : ℚ) : ℝ)) +
        growthRateI ((7 / 4 : ℚ) : ℝ)) / (η : ℝ) ≤
        (((9 / 2 : ℝ) * (1 + (η : ℝ)) * (Z : ℝ) / ((K - r : ℕ) : ℝ)) * ((Λhi : ℝ) + (Ihi : ℝ)) + (Ihi : ℝ)) / (η : ℝ) :=
      div_le_div_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_left (add_le_add hΛ_hi hI.2) hDq0) hI.2) hηR.le
    push_cast at hcritR ⊢
    have h92 : (1 : ℝ) + 2 * ((7 : ℝ) / 4) = 9 / 2 := by norm_num
    rw [h92]
    linarith

private lemma log_le_of_upper {p : ℕ} {kp : ℤ} {hi : ℚ} (hp : 0 < p)
    (hkp : 1 ≤ RationalLogBounds.mantissa (p : ℚ) kp ∧ RationalLogBounds.mantissa (p : ℚ) kp ≤ 2)
    (hle : RationalLogBounds.upper (p : ℚ) kp 5 ≤ hi) :
    Real.log (p : ℝ) ≤ (hi : ℝ) := by
  have h := (RationalLogBounds.sound (p : ℚ) kp 5 (by exact_mod_cast hp) hkp).2
  have hR : (RationalLogBounds.upper (p : ℚ) kp 5 : ℝ) ≤ (hi : ℝ) := by exact_mod_cast hle
  simpa using h.trans hR

/-- Unconditional finite cutoff: at least `4` of `ζ(3), ζ(5), ..., ζ(1001)` are irrational. -/
theorem oddZetaIrrationalCount_1001_ge_4 : 4 ≤ oddZetaIrrationalCount 1001 := by
  have hlog : Real.log (7 : ℝ) ≤ ((1946 / 1000 : ℚ) : ℝ) :=
    log_le_of_upper (p := 7) (kp := 2) (by norm_num) (by unfold RationalLogBounds.mantissa; norm_num)
      (by norm_num [RationalLogBounds.upper, RationalLogBounds.unitUpper, RationalLogBounds.logTwoUpper,
        RationalLogBounds.atanhUpper, RationalLogBounds.atanhLower, RationalLogBounds.atanhError,
        RationalLogBounds.mantissa, RationalLogBounds.argument, Finset.sum_range_succ])
  exact certify_finite_cutoff_7_4 (s := 1001) (pMax := 7) (r := 3) (K := 4) (Z := 13)
    ⟨500, by norm_num⟩ (by norm_num) CertData.primes7 (by norm_num) (by decide)
    (by norm_num) (by norm_num) (53344757 / 50000000) (1946 / 1000) (by norm_num) hlog
    (by norm_num) (by norm_num) (by norm_num)

/-- Unconditional finite cutoff: at least `12` of `ζ(3), ζ(5), ..., ζ(10001)` are irrational. -/
theorem oddZetaIrrationalCount_10001_ge_12 : 12 ≤ oddZetaIrrationalCount 10001 := by
  have hlog : Real.log (47 : ℝ) ≤ ((3851 / 1000 : ℚ) : ℝ) :=
    log_le_of_upper (p := 47) (kp := 5) (by norm_num) (by unfold RationalLogBounds.mantissa; norm_num)
      (by norm_num [RationalLogBounds.upper, RationalLogBounds.unitUpper, RationalLogBounds.logTwoUpper,
        RationalLogBounds.atanhUpper, RationalLogBounds.atanhLower, RationalLogBounds.atanhError,
        RationalLogBounds.mantissa, RationalLogBounds.argument, Finset.sum_range_succ])
  exact certify_finite_cutoff_7_4 (s := 10001) (pMax := 47) (r := 11) (K := 15) (Z := 313)
    ⟨5000, by norm_num⟩ (by norm_num) CertData.primes47 (by norm_num) (by decide)
    (by norm_num) (by norm_num) (997683 / 1250000) (3851 / 1000) (by norm_num) hlog
    (by norm_num) (by norm_num) (by norm_num)

/-- Unconditional finite cutoff: at least `43` of `ζ(3), ζ(5), ..., ζ(100001)` are irrational. -/
theorem oddZetaIrrationalCount_100001_ge_43 : 43 ≤ oddZetaIrrationalCount 100001 := by
  have hlog : Real.log (271 : ℝ) ≤ ((5603 / 1000 : ℚ) : ℝ) :=
    log_le_of_upper (p := 271) (kp := 8) (by norm_num) (by unfold RationalLogBounds.mantissa; norm_num)
      (by norm_num [RationalLogBounds.upper, RationalLogBounds.unitUpper, RationalLogBounds.logTwoUpper,
        RationalLogBounds.atanhUpper, RationalLogBounds.atanhLower, RationalLogBounds.atanhError,
        RationalLogBounds.mantissa, RationalLogBounds.argument, Finset.sum_range_succ])
  exact certify_finite_cutoff_7_4 (s := 100001) (pMax := 271) (r := 42) (K := 58) (Z := 7083)
    ⟨50000, by norm_num⟩ (by norm_num) CertData.primes271 (by norm_num) (by decide)
    (by norm_num) (by norm_num) (49228489 / 100000000) (5603 / 1000) (by norm_num) hlog
    (by norm_num) (by norm_num) (by norm_num)

set_option maxRecDepth 4000 in
/-- Unconditional finite cutoff: at least `166` of `ζ(3), ζ(5), ..., ζ(1000001)` are irrational. -/
theorem oddZetaIrrationalCount_1000001_ge_166 : 166 ≤ oddZetaIrrationalCount 1000001 := by
  have hlog : Real.log (1381 : ℝ) ≤ ((7231 / 1000 : ℚ) : ℝ) :=
    log_le_of_upper (p := 1381) (kp := 10) (by norm_num) (by unfold RationalLogBounds.mantissa; norm_num)
      (by norm_num [RationalLogBounds.upper, RationalLogBounds.unitUpper, RationalLogBounds.logTwoUpper,
        RationalLogBounds.atanhUpper, RationalLogBounds.atanhLower, RationalLogBounds.atanhError,
        RationalLogBounds.mantissa, RationalLogBounds.argument, Finset.sum_range_succ])
  exact certify_finite_cutoff_7_4 (s := 1000001) (pMax := 1381) (r := 165) (K := 221) (Z := 138647)
    ⟨500000, by norm_num⟩ (by norm_num) CertData.primes1381 (by norm_num) (by decide)
    (by norm_num) (by norm_num) (463431 / 1562500) (7231 / 1000) (by norm_num) hlog
    (by norm_num) (by norm_num) (by norm_num)

set_option maxRecDepth 4000 in
/-- Unconditional finite cutoff: at least `654` of `ζ(3), ζ(5), ..., ζ(10000001)` are irrational. -/
theorem oddZetaIrrationalCount_10000001_ge_654 : 654 ≤ oddZetaIrrationalCount 10000001 := by
  have hlog : Real.log (6719 : ℝ) ≤ ((8813 / 1000 : ℚ) : ℝ) :=
    log_le_of_upper (p := 6719) (kp := 12) (by norm_num) (by unfold RationalLogBounds.mantissa; norm_num)
      (by norm_num [RationalLogBounds.upper, RationalLogBounds.unitUpper, RationalLogBounds.logTwoUpper,
        RationalLogBounds.atanhUpper, RationalLogBounds.atanhLower, RationalLogBounds.atanhError,
        RationalLogBounds.mantissa, RationalLogBounds.argument, Finset.sum_range_succ])
  exact certify_finite_cutoff_7_4 (s := 10000001) (pMax := 6719) (r := 653) (K := 867) (Z := 2707831)
    ⟨5000000, by norm_num⟩ (by norm_num) CertData.primes6719 (by norm_num) (by decide)
    (by norm_num) (by norm_num) (1655111 / 10000000) (8813 / 1000) (by norm_num) hlog
    (by norm_num) (by norm_num) (by norm_num)

end OddZetaCount
