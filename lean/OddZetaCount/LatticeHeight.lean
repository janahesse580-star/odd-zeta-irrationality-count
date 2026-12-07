import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Bombieri–Vaaler Lattice Height, Hadamard Gram Bounds, and Minor-GCD Divisibility

Provides the exact geometry-of-numbers machinery used in `advances/paper.tex`:
1. `exists_gram_cholesky`: inductive Gram-Schmidt / Cholesky factorization `L * Lᵀ = B * Bᵀ`
   with lower-triangular `L`, giving both `gram_hadamard` (`det(A Aᵀ) ≤ ∏_i ‖row_i‖_2^2`) and
   norm preservation `‖Bᵀ z‖_2 = ‖Lᵀ z‖_2`.
2. `exists_primitive_kernel_extension`: unimodular `ℤ`-basis extension `[B_K ; E] ∈ GL_M(ℤ)`
   of `ker_ℤ(A)` via Mathlib's `Submodule.exists_smith_normal_form_of_le`, together with the
   exact covolume duality identity `det(B_K B_Kᵀ) * det(A Eᵀ)^2 = det(A Aᵀ)`.
3. `bombieri_vaaler_int` and `bombieri_vaaler_hadamard`: Minkowski-based Bombieri–Vaaler
   theorem over `ℤ` with exact minor-gcd saving `g`:
   `|x j| ≤ √(M - R) * (√det(A Aᵀ) / g)^(1 / (M - R))`.
4. `mod_prime_rank_dvd_minor` and `coprime_prod_dvd_minor`: exact minor-gcd divisibility from
   low `𝔽_p`-rank row blocks (used for both reduced-denominator and auxiliary-prime savings).
-/

noncomputable section
set_option autoImplicit false

namespace OddZetaCount

open Finset BigOperators Matrix MeasureTheory Real

/-! ## Part 1: Inductive Cholesky Factorization and Gram Hadamard Inequality -/

/-- Exact inductive Gram-Schmidt / Cholesky factorization for any `d × M` real matrix `B`:
there exists a lower-triangular `d × d` matrix `L` with nonnegative diagonal such that
`L * Lᵀ = B * Bᵀ`, `(B * Bᵀ).det = ∏ i, (L i i)^2`, and `(L i i)^2 ≤ ∑ j, (B i j)^2`. -/
theorem exists_gram_cholesky : ∀ {d M : ℕ} (B : Matrix (Fin d) (Fin M) ℝ),
    ∃ L : Matrix (Fin d) (Fin d) ℝ,
      (∀ i j : Fin d, i < j → L i j = 0) ∧
      (∀ i : Fin d, 0 ≤ L i i) ∧
      L * Lᵀ = B * Bᵀ ∧
      (B * Bᵀ).det = ∏ i : Fin d, (L i i) ^ 2 ∧
      (∀ i : Fin d, (L i i) ^ 2 ≤ ∑ j : Fin M, (B i j) ^ 2)
  | 0, M, B => by
    refine ⟨0, fun i => Fin.elim0 i, fun i => Fin.elim0 i, ?_, ?_, fun i => Fin.elim0 i⟩
    · ext i; exact Fin.elim0 i
    · simp
  | d + 1, M, B => by
    let v : Fin M → ℝ := fun j => B 0 j
    let d0 : ℝ := ∑ j : Fin M, (v j) ^ 2
    have hd0_nonneg : 0 ≤ d0 := Finset.sum_nonneg (fun j _ => sq_nonneg (v j))
    let B_rest : Matrix (Fin d) (Fin M) ℝ := fun i j => B i.succ j
    by_cases hv0 : d0 = 0
    · have hv_zero : ∀ j : Fin M, B 0 j = 0 := by
        intro j
        have hsq : (v j) ^ 2 = 0 := by
          have hle : (v j) ^ 2 ≤ d0 :=
            Finset.single_le_sum (f := fun k => (v k) ^ 2) (fun k _ => sq_nonneg _) (Finset.mem_univ j)
          nlinarith [sq_nonneg (v j)]
        exact sq_eq_zero_iff.mp hsq
      rcases exists_gram_cholesky B_rest with ⟨L', hL'tri, hL'diag, hL'mul, hL'det, hL'row⟩
      let L : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
        Matrix.of (Fin.cases (fun _ => 0) (fun i => Fin.cases 0 (fun j => L' i j)))
      have hL_tri : ∀ i j : Fin (d + 1), i < j → L i j = 0 := by
        intro i j
        refine Fin.cases ?_ (fun i' => ?_) i
        · intro _; simp [L]
        · refine Fin.cases ?_ (fun j' => ?_) j
          · intro hij; exact absurd hij (not_lt_of_ge (Fin.zero_le _))
          · intro hij; exact hL'tri i' j' (Fin.succ_lt_succ_iff.mp hij)
      have hL_diag : ∀ i : Fin (d + 1), 0 ≤ L i i := by
        intro i; refine Fin.cases (by simp [L]) (fun i' => hL'diag i') i
      have hL_mul : L * Lᵀ = B * Bᵀ := by
        ext i k
        simp only [Matrix.mul_apply, Matrix.transpose_apply]
        refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun k' => ?_) k
        · simp [L, hv_zero]
        · simp [L, hv_zero]
        · simp [L, hv_zero]
        · rw [Fin.sum_univ_succ]
          have hsub := congr_fun (congr_fun hL'mul i') k'
          simp only [Matrix.mul_apply, Matrix.transpose_apply] at hsub
          simpa [L, B_rest] using hsub
      have hL_det : (B * Bᵀ).det = ∏ i : Fin (d + 1), (L i i) ^ 2 := by
        rw [← hL_mul, Matrix.det_mul, Matrix.det_transpose]
        have hdet0 : L.det = 0 := Matrix.det_eq_zero_of_row_eq_zero 0 (fun j => by simp [L])
        rw [hdet0, mul_zero, Fin.prod_univ_succ]
        simp [L]
      have hL_row : ∀ i : Fin (d + 1), (L i i) ^ 2 ≤ ∑ j : Fin M, (B i j) ^ 2 := by
        intro i
        refine Fin.cases ?_ (fun i' => hL'row i') i
        simp [L, hv0, d0, v]
      exact ⟨L, hL_tri, hL_diag, hL_mul, hL_det, hL_row⟩
    · have hd0_pos : 0 < d0 := lt_of_le_of_ne hd0_nonneg (Ne.symm hv0)
      set s0 : ℝ := Real.sqrt d0
      have hs0_pos : 0 < s0 := Real.sqrt_pos.mpr hd0_pos
      have hs0_sq : s0 ^ 2 = d0 := Real.sq_sqrt hd0_nonneg
      let c : Fin d → ℝ := fun i => (∑ j : Fin M, B_rest i j * v j) / s0
      let B' : Matrix (Fin d) (Fin M) ℝ := fun i j => B_rest i j - (c i / s0) * v j
      have hB'_orth : ∀ i : Fin d, ∑ j : Fin M, B' i j * v j = 0 := by
        intro i
        dsimp [B', c]
        have h1 : ∑ j : Fin M, (B_rest i j - (∑ k : Fin M, B_rest i k * v k) / s0 / s0 * v j) * v j =
            (∑ j : Fin M, B_rest i j * v j) - (∑ k : Fin M, B_rest i k * v k) / s0 / s0 * d0 := by
          simp_rw [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum, ← sq]
          rfl
        rw [h1, ← hs0_sq]
        field_simp [hs0_pos.ne']
        ring
      have hB'_gram : ∀ i k : Fin d, (B' * B'ᵀ) i k + c i * c k = (B_rest * B_restᵀ) i k := by
        intro i k
        simp only [Matrix.mul_apply, Matrix.transpose_apply]
        have h1 : ∀ j : Fin M, B' i j * B' k j =
            B_rest i j * B_rest k j - (c i / s0) * (B_rest k j * v j) -
            (c k / s0) * (B_rest i j * v j) + (c i / s0) * (c k / s0) * (v j) ^ 2 := by
          intro j; dsimp [B']; ring
        simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
        have hci : ∑ j : Fin M, B_rest i j * v j = c i * s0 := (div_mul_cancel₀ _ hs0_pos.ne').symm
        have hck : ∑ j : Fin M, B_rest k j * v j = c k * s0 := (div_mul_cancel₀ _ hs0_pos.ne').symm
        change _ + (c i / s0) * (c k / s0) * d0 + c i * c k = _
        rw [hci, hck, ← hs0_sq]
        field_simp [hs0_pos.ne']
        ring
      rcases exists_gram_cholesky B' with ⟨L', hL'tri, hL'diag, hL'mul, hL'det, hL'row⟩
      let L : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
        Matrix.of (Fin.cases (Fin.cases s0 (fun _ => 0)) (fun i => Fin.cases (c i) (fun j => L' i j)))
      have hL_tri : ∀ i j : Fin (d + 1), i < j → L i j = 0 := by
        intro i j
        refine Fin.cases ?_ (fun i' => ?_) i
        · refine Fin.cases (fun hij => absurd hij (lt_irrefl _)) (fun j' _ => by simp [L]) j
        · refine Fin.cases (fun hij => absurd hij (not_lt_of_ge (Fin.zero_le _)))
            (fun j' hij => hL'tri i' j' (Fin.succ_lt_succ_iff.mp hij)) j
      have hL_diag : ∀ i : Fin (d + 1), 0 ≤ L i i := by
        intro i
        refine Fin.cases hs0_pos.le (fun i' => hL'diag i') i
      have hL_mul : L * Lᵀ = B * Bᵀ := by
        ext i k
        simp only [Matrix.mul_apply, Matrix.transpose_apply]
        refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun k' => ?_) k
        · rw [Fin.sum_univ_succ]
          simp only [L, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, zero_mul,
            Finset.sum_const_zero, add_zero]
          rw [← sq, hs0_sq]
          exact Finset.sum_congr rfl (fun j _ => sq _)
        · rw [Fin.sum_univ_succ]
          have hzero : ∑ x : Fin d, L 0 x.succ * L k'.succ x.succ = 0 :=
            Finset.sum_eq_zero (fun x _ => by simp [L])
          rw [hzero, add_zero]
          change s0 * c k' = ∑ x : Fin M, B 0 x * B k'.succ x
          dsimp [c, B_rest, v]
          rw [mul_div_cancel₀ _ hs0_pos.ne']
          apply Finset.sum_congr rfl; intro x _; ring
        · rw [Fin.sum_univ_succ]
          have hzero : ∑ x : Fin d, L i'.succ x.succ * L 0 x.succ = 0 :=
            Finset.sum_eq_zero (fun x _ => by simp [L])
          rw [hzero, add_zero]
          change c i' * s0 = ∑ x : Fin M, B i'.succ x * B 0 x
          dsimp [c, B_rest, v]
          exact div_mul_cancel₀ _ hs0_pos.ne'
        · rw [Fin.sum_univ_succ]
          have hsub := congr_fun (congr_fun hL'mul i') k'
          simp only [Matrix.mul_apply, Matrix.transpose_apply] at hsub
          have hbg := hB'_gram i' k'
          simp only [Matrix.mul_apply, Matrix.transpose_apply] at hbg
          change c i' * c k' + ∑ x : Fin d, L' i' x * L' k' x = ∑ x : Fin M, B i'.succ x * B k'.succ x
          rw [hsub]
          linarith
      have hL_det_eq : L.det = ∏ i : Fin (d + 1), L i i := by
        have htri : Lᵀ.BlockTriangular id := by
          intro i j hij
          simpa [Matrix.transpose_apply] using hL_tri j i hij
        rw [← Matrix.det_transpose L]
        simpa [Matrix.transpose_apply] using Matrix.det_of_isUpperTriangular htri
      have hL_det : (B * Bᵀ).det = ∏ i : Fin (d + 1), (L i i) ^ 2 := by
        rw [← hL_mul, Matrix.det_mul, Matrix.det_transpose, hL_det_eq, ← sq, ← Finset.prod_pow]
      have hL_row : ∀ i : Fin (d + 1), (L i i) ^ 2 ≤ ∑ j : Fin M, (B i j) ^ 2 := by
        intro i
        refine Fin.cases ?_ (fun i' => ?_) i
        · change s0 ^ 2 ≤ d0; rw [hs0_sq]
        · have h1 := hL'row i'
          have hbg := hB'_gram i' i'
          simp only [Matrix.mul_apply, Matrix.transpose_apply] at hbg
          have hsq1 : ∑ j : Fin M, (B' i' j) ^ 2 = ∑ j : Fin M, B' i' j * B' i' j :=
            Finset.sum_congr rfl (fun j _ => sq _)
          have hsq2 : ∑ j : Fin M, (B i'.succ j) ^ 2 = ∑ j : Fin M, B_rest i' j * B_rest i' j :=
            Finset.sum_congr rfl (fun j _ => sq _)
          change (L' i' i') ^ 2 ≤ ∑ j : Fin M, (B i'.succ j) ^ 2
          rw [hsq2]; rw [hsq1] at h1
          nlinarith [sq_nonneg (c i')]
      exact ⟨L, hL_tri, hL_diag, hL_mul, hL_det, hL_row⟩

/-- Nonnegativity of Gram determinants: `0 ≤ det(A Aᵀ)`. -/
theorem gram_det_nonneg {R M : ℕ} (A : Matrix (Fin R) (Fin M) ℝ) :
    0 ≤ (A * Aᵀ).det := by
  rcases exists_gram_cholesky A with ⟨L, _, _, _, hdet, _⟩
  rw [hdet]
  exact Finset.prod_nonneg (fun i _ => sq_nonneg _)

/-- **Hadamard's inequality for Gram matrices**: `det(A Aᵀ) ≤ ∏_i ∑_j (A i j)^2`. -/
theorem gram_hadamard {R M : ℕ} (A : Matrix (Fin R) (Fin M) ℝ) :
    (A * Aᵀ).det ≤ ∏ i : Fin R, ∑ j : Fin M, (A i j) ^ 2 := by
  rcases exists_gram_cholesky A with ⟨L, _, _, _, hdet, hrow⟩
  rw [hdet]
  have hprod : ∀ (S : Finset (Fin R)),
      ∏ i ∈ S, (L i i) ^ 2 ≤ ∏ i ∈ S, ∑ j : Fin M, (A i j) ^ 2 := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      exact mul_le_mul (hrow a) ih (Finset.prod_nonneg (fun i _ => sq_nonneg _))
        (Finset.sum_nonneg (fun j _ => sq_nonneg _))
  exact hprod Finset.univ

/-- Norm-preservation of the Cholesky factor: if `L * Lᵀ = B * Bᵀ`, then
`∑_j (∑_i z_i B_{i,j})^2 = ∑_k (∑_i z_i L_{i,k})^2` for every `z : Fin d → ℝ`. -/
lemma gram_cholesky_norm_eq {d M : ℕ} {B : Matrix (Fin d) (Fin M) ℝ} {L : Matrix (Fin d) (Fin d) ℝ}
    (hmul : L * Lᵀ = B * Bᵀ) (z : Fin d → ℝ) :
    ∑ j : Fin M, (∑ i : Fin d, z i * B i j) ^ 2 = ∑ k : Fin d, (∑ i : Fin d, z i * L i k) ^ 2 := by
  have hB : ∑ j : Fin M, (∑ i : Fin d, z i * B i j) ^ 2 =
      ∑ i₁ : Fin d, ∑ i₂ : Fin d, z i₁ * z i₂ * (B * Bᵀ) i₁ i₂ := by
    simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i₁ _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i₂ _
    rw [Matrix.mul_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _
    simp only [Matrix.transpose_apply]; ring
  have hL : ∑ k : Fin d, (∑ i : Fin d, z i * L i k) ^ 2 =
      ∑ i₁ : Fin d, ∑ i₂ : Fin d, z i₁ * z i₂ * (L * Lᵀ) i₁ i₂ := by
    simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i₁ _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i₂ _
    rw [Matrix.mul_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro k _
    simp only [Matrix.transpose_apply]; ring
  rw [hB, hL, hmul]

/-! ## Part 2: Primitive Kernel Extension and Exact Block-Matrix Duality -/

/-- Cauchy–Binet style divisibility: if `g : ℤ` divides every `R × R` minor of `A : Fin R × Fin M`
over `ℤ`, then `g` divides the determinant of `A * Eᵀ` for any `E : Matrix (Fin R) (Fin M) ℤ`. -/
lemma minor_gcd_dvd_det_mul {R M : ℕ} (A E : Matrix (Fin R) (Fin M) ℤ) (g : ℤ)
    (hg : ∀ colIdx : Fin R → Fin M, g ∣ (Matrix.of fun i j => A i (colIdx j)).det) :
    g ∣ (A * Eᵀ).det := by
  -- Expand `(A * Eᵀ).det = ∑ σ, ε(σ) ∏_i ∑_k A i k * E (σ i) k` via multilinear expansion in rows
  -- (or `Fintype.prod_sum` over `f : Fin R → Fin M`!).
  rw [Matrix.det_apply]
  have hprod_sum : ∀ σ : Equiv.Perm (Fin R),
      ∏ i : Fin R, (A * Eᵀ) (σ i) i =
      ∑ f : Fin R → Fin M, (∏ i : Fin R, A (σ i) (f i)) * (∏ i : Fin R, E i (f i)) := by
    intro σ
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    rw [Fintype.prod_sum]
    apply Finset.sum_congr rfl
    intro f _
    rw [Finset.prod_mul_distrib]
  simp_rw [hprod_sum, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.dvd_sum (fun f _ => ?_)
  have hrew : ∑ σ : Equiv.Perm (Fin R), Equiv.Perm.sign σ •
      ((∏ i : Fin R, A (σ i) (f i)) * ∏ i : Fin R, E i (f i)) =
      (Matrix.of fun i j => A i (f j)).det * ∏ i : Fin R, E i (f i) := by
    rw [Matrix.det_apply, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro σ _
    simp [Units.smul_def, mul_assoc]
  rw [hrew]
  exact dvd_mul_of_dvd_left (hg f) _

/-- Exact 6-line block-matrix duality over `Fin d ⊕ Fin R` indexed via an equivalence
`e : Fin d ⊕ Fin R ≃ Fin M`:
given `B_K : Fin d × Fin M`, `E : Fin R × Fin M`, `A : Fin R × Fin M` over `ℝ` with
`A * B_Kᵀ = 0`, `|det U| = 1` (where `U` stacks `B_K` over `E`), and `det(B_K B_Kᵀ) ≠ 0`,
we have `det(B_K B_Kᵀ) * det(A Eᵀ)^2 = det(A Aᵀ)`. -/
theorem gram_covolume_duality {d R M : ℕ} (e : Fin d ⊕ Fin R ≃ Fin M)
    (B_K : Matrix (Fin d) (Fin M) ℝ) (E A : Matrix (Fin R) (Fin M) ℝ)
    (hAB : A * B_Kᵀ = 0)
    (hU_det : |(Matrix.of fun r : Fin d ⊕ Fin R => fun c : Fin d ⊕ Fin R =>
      Sum.elim (fun i => B_K i (e c)) (fun i => E i (e c)) r).det| = 1)
    (hBK_det : (B_K * B_Kᵀ).det ≠ 0) :
    (B_K * B_Kᵀ).det * (A * Eᵀ).det ^ 2 = (A * Aᵀ).det := by
  let X : Matrix (Fin d ⊕ Fin R) (Fin d ⊕ Fin R) ℝ :=
    Matrix.of (fun r c => Sum.elim (fun i => B_K i (e c)) (fun i => A i (e c)) r)
  let U : Matrix (Fin d ⊕ Fin R) (Fin d ⊕ Fin R) ℝ :=
    Matrix.of (fun r c => Sum.elim (fun i => B_K i (e c)) (fun i => E i (e c)) r)
  have hsum_e : ∀ (f : Fin M → ℝ), ∑ c : Fin d ⊕ Fin R, f (e c) = ∑ j : Fin M, f j := fun f =>
    Fintype.sum_equiv e _ _ (fun _ => rfl)
  have hBA : B_K * Aᵀ = 0 := by
    have := congr_arg Matrix.transpose hAB
    simpa [Matrix.transpose_mul] using this
  -- 1. `X * Uᵀ = fromBlocks (B_K * B_Kᵀ) (B_K * Eᵀ) 0 (A * Eᵀ)`:
  have hXU : X * Uᵀ = Matrix.fromBlocks (B_K * B_Kᵀ) (B_K * Eᵀ) 0 (A * Eᵀ) := by
    ext r₁ r₂
    rcases r₁ with i₁ | i₁ <;> rcases r₂ with i₂ | i₂ <;>
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, X, U]
    · exact hsum_e (fun j => B_K i₁ j * B_K i₂ j)
    · exact hsum_e (fun j => B_K i₁ j * E i₂ j)
    · rw [hsum_e (fun j => A i₁ j * B_K i₂ j)]
      exact congr_fun (congr_fun hAB i₁) i₂
    · exact hsum_e (fun j => A i₁ j * E i₂ j)
  -- 2. `X * Xᵀ = fromBlocks (B_K * B_Kᵀ) 0 0 (A * Aᵀ)`:
  have hXX : X * Xᵀ = Matrix.fromBlocks (B_K * B_Kᵀ) 0 0 (A * Aᵀ) := by
    ext r₁ r₂
    rcases r₁ with i₁ | i₁ <;> rcases r₂ with i₂ | i₂ <;>
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, X]
    · exact hsum_e (fun j => B_K i₁ j * B_K i₂ j)
    · rw [hsum_e (fun j => B_K i₁ j * A i₂ j)]
      exact congr_fun (congr_fun hBA i₁) i₂
    · rw [hsum_e (fun j => A i₁ j * B_K i₂ j)]
      exact congr_fun (congr_fun hAB i₁) i₂
    · exact hsum_e (fun j => A i₁ j * A i₂ j)
  have hdet1 : X.det * U.det = (B_K * B_Kᵀ).det * (A * Eᵀ).det := by
    have h := congr_arg Matrix.det hXU
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_fromBlocks_zero₂₁] at h
    exact h
  have hdet2 : X.det ^ 2 = (B_K * B_Kᵀ).det * (A * Aᵀ).det := by
    have h := congr_arg Matrix.det hXX
    rw [Matrix.det_mul, Matrix.det_transpose, ← sq, Matrix.det_fromBlocks_zero₂₁] at h
    exact h
  have hU_sq : U.det ^ 2 = 1 := by
    have h1 : |U.det| ^ 2 = 1 ^ 2 := congr_arg (fun t => t ^ 2) hU_det
    simpa [sq_abs] using h1
  have hcomb : (B_K * B_Kᵀ).det * ((B_K * B_Kᵀ).det * (A * Eᵀ).det ^ 2) =
      (B_K * B_Kᵀ).det * (A * Aᵀ).det := by
    have h1 : (X.det * U.det) ^ 2 = ((B_K * B_Kᵀ).det * (A * Eᵀ).det) ^ 2 :=
      congr_arg (fun t => t ^ 2) hdet1
    rw [mul_pow, hU_sq, mul_one, hdet2] at h1
    linarith
  exact mul_left_cancel₀ hBK_det hcomb

/-- Unimodular `ℤ`-basis extension of `ker_ℤ(A)` via Mathlib's `Submodule.exists_smith_normal_form_of_le`:
for any full-row-rank `A : Matrix (Fin R) (Fin M) ℤ` (`R < M`), there exist
`B_K : Matrix (Fin (M - R)) (Fin M) ℤ` and `E : Matrix (Fin R) (Fin M) ℤ` such that:
1. `A * B_Kᵀ = 0` (rows of `B_K` lie in `ker_ℤ(A)`),
2. stacking `B_K` over `E` gives a unimodular `M × M` integer matrix (`|det U| = 1`),
3. `(A * Eᵀ).det ≠ 0`. -/
theorem exists_primitive_kernel_extension {R M : ℕ} (hRM : R < M)
    (A : Matrix (Fin R) (Fin M) ℤ)
    (hRank : ∃ colIdx : Fin R → Fin M, (Matrix.of fun i j => A i (colIdx j)).det ≠ 0) :
    ∃ (B_K : Matrix (Fin (M - R)) (Fin M) ℤ) (E : Matrix (Fin R) (Fin M) ℤ),
      A * B_Kᵀ = 0 ∧
      |(Matrix.of fun r : Fin (M - R) ⊕ Fin R => fun c : Fin (M - R) ⊕ Fin R =>
        Sum.elim (fun i => B_K i ((finSumFinEquiv.trans (finCongr (by omega : (M - R) + R = M))) c))
                 (fun i => E i ((finSumFinEquiv.trans (finCongr (by omega : (M - R) + R = M))) c)) r).det| = 1 ∧
      (A * Eᵀ).det ≠ 0 := by
  let K : Submodule ℤ (Fin M → ℤ) := LinearMap.ker A.mulVecLin
  rcases K.exists_smith_normal_form_of_le (Pi.basisFun ℤ (Fin M)) ⊤ le_top with
    ⟨d, m, hdm, bTop, bK, a, hsnf⟩
  have hmM : M = m := by
    have h1 := Module.finrank_eq_card_basis bTop
    have h2 : Module.finrank ℤ (⊤ : Submodule ℤ (Fin M → ℤ)) = M := by
      rw [finrank_top, Module.finrank_fin_fun]
    simpa [Fintype.card_fin] using h2.symm.trans h1
  subst hmM
  -- Every `bTop (Fin.castLE hdm i)` already lies in `K` because `K = ker A` is saturated!
  have hbTop_mem_K : ∀ i : Fin d, (bTop (Fin.castLE hdm i) : Fin M → ℤ) ∈ K := by
    intro i
    have hi_mem : (bK i : Fin M → ℤ) ∈ K := (bK i).2
    rw [hsnf i] at hi_mem
    have ha_ne : a i ≠ 0 := by
      intro ha0
      have h0 : (bK i : Fin M → ℤ) = 0 := by rw [hsnf i, ha0, zero_smul]
      have hsub : bK i = 0 := Subtype.ext h0
      exact bK.ne_zero i hsub
    change A.mulVec (a i • (bTop (Fin.castLE hdm i) : Fin M → ℤ)) = 0 at hi_mem
    rw [Matrix.mulVec_smul] at hi_mem
    change A.mulVec (bTop (Fin.castLE hdm i) : Fin M → ℤ) = 0
    funext r
    have hr := congr_fun hi_mem r
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hr
    exact (mul_eq_zero.mp hr).resolve_left ha_ne
  -- Conversely, the remaining `M - d` vectors `bTop ⟨d + t, _⟩` map linearly independently under `A`!
  have hImg_li : LinearIndependent ℤ (fun t : Fin (M - d) =>
      A.mulVec (bTop ⟨d + t.1, by omega⟩ : Fin M → ℤ)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hmemK : (∑ t : Fin (M - d), g t • (bTop ⟨d + t.1, by omega⟩ : Fin M → ℤ)) ∈ K := by
      change A.mulVec _ = 0
      rw [Matrix.mulVec_sum]
      simp_rw [Matrix.mulVec_smul]
      exact hg
    -- Express this element of `K` in the `bK`-basis, hence as a linear combination of `bTop 0 .. bTop (d-1)`!
    let xK : K := ⟨∑ t : Fin (M - d), g t • (bTop ⟨d + t.1, by omega⟩ : Fin M → ℤ), hmemK⟩
    have hx_eq : (xK : Fin M → ℤ) = ∑ i : Fin d, (bK.repr xK i * a i) • (bTop (Fin.castLE hdm i) : Fin M → ℤ) := by
      have hrepr := (bK.sum_repr xK).symm
      have hval := congr_arg Subtype.val hrepr
      simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower] at hval
      rw [hval]
      apply Finset.sum_congr rfl
      intro i _
      rw [hsnf i, smul_smul]
    -- Apply `bTop.repr` to the identity in `⊤`!
    have htop_eq : (∑ t : Fin (M - d), g t • bTop ⟨d + t.1, by omega⟩ : (⊤ : Submodule ℤ (Fin M → ℤ))) =
        ∑ i : Fin d, (bK.repr xK i * a i) • bTop (Fin.castLE hdm i) := by
      apply Subtype.ext
      simpa [xK] using hx_eq
    intro t
    have hrepr_t := congr_arg (fun v => bTop.repr v ⟨d + t.1, by omega⟩) htop_eq
    simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul,
      Module.Basis.repr_self, Finsupp.single_apply] at hrepr_t
    have hlhs : ∑ t' : Fin (M - d), g t' * (if (⟨d + t'.1, by omega⟩ : Fin M) = ⟨d + t.1, by omega⟩ then 1 else 0) = g t := by
      have h1 : ∀ t' : Fin (M - d),
          g t' * (if (⟨d + t'.1, by omega⟩ : Fin M) = ⟨d + t.1, by omega⟩ then 1 else 0) =
          if t' = t then g t else 0 := by
        intro t'
        by_cases ht : t' = t
        · subst ht; simp
        · have hne : (⟨d + t'.1, by omega⟩ : Fin M) ≠ ⟨d + t.1, by omega⟩ := by
            intro h; apply ht; apply Fin.ext; have := congr_arg Fin.val h; dsimp at this; omega
          simp [ht, hne]
      rw [Finset.sum_congr rfl (fun t' _ => h1 t'), Finset.sum_ite_eq']
      simp
    have hrhs : ∑ i : Fin d, (bK.repr xK i * a i) *
        (if Fin.castLE hdm i = (⟨d + t.1, by omega⟩ : Fin M) then 1 else 0) = 0 := by
      refine Finset.sum_eq_zero (fun i _ => ?_)
      have hne : Fin.castLE hdm i ≠ (⟨d + t.1, by omega⟩ : Fin M) := by
        intro h; have := congr_arg Fin.val h; dsimp at this; omega
      simp [hne]
    linarith
  -- Deduce `M - d = R`, i.e., `d = M - R`!
  have hd_eq : d = M - R := by
    have hle1 : M - d ≤ R := by
      have := hImg_li.fintype_card_le_finrank
      simpa [Fintype.card_fin, Module.finrank_fin_fun] using this
    -- Conversely, `A` has an invertible `R × R` minor, so `rank(A) ≥ R`, hence `M - d ≥ R`!
    rcases hRank with ⟨colIdx, hdet⟩
    have hcol_li : LinearIndependent ℤ (fun j : Fin R => fun i : Fin R => A i (colIdx j)) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      let S : Matrix (Fin R) (Fin R) ℤ := Matrix.of (fun i j => A i (colIdx j))
      have hSc : S.mulVec c = 0 := by
        funext i
        have hi := congr_fun hc i
        simpa [S, Matrix.mulVec, dotProduct, mul_comm] using hi
      have hdetc : S.det • c = 0 := by
        have h1 := congr_arg S.adjugate.mulVec hSc
        rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.mulVec_zero, Matrix.smul_mulVec,
            Matrix.one_mulVec] at h1
        exact h1
      intro j
      have hj := congr_fun hdetc j
      exact (mul_eq_zero.mp hj).resolve_left hdet
    -- Every column `j` of `A` lies in the `ℤ`-span of `{A * bTop(d + t) : t : Fin (M - d)}`!
    let imgSpan : Submodule ℤ (Fin R → ℤ) :=
      Submodule.span ℤ (Set.range (fun t : Fin (M - d) => A.mulVec (bTop ⟨d + t.1, by omega⟩ : Fin M → ℤ)))
    have hcol_in : ∀ j : Fin R, (fun i : Fin R => A i (colIdx j)) ∈ imgSpan := by
      intro j
      let ej : (⊤ : Submodule ℤ (Fin M → ℤ)) := ⟨Pi.single (colIdx j) 1, trivial⟩
      have hej : (ej : Fin M → ℤ) = ∑ k : Fin M, bTop.repr ej k • (bTop k : Fin M → ℤ) := by
        have h := congr_arg Subtype.val (bTop.sum_repr ej).symm
        simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower] at h
        exact h
      have hAej : (fun i : Fin R => A i (colIdx j)) =
          ∑ k : Fin M, bTop.repr ej k • A.mulVec (bTop k : Fin M → ℤ) := by
        have h1 : A.mulVec (ej : Fin M → ℤ) = fun i => A i (colIdx j) := by
          funext i; simp [ej, Matrix.mulVec, dotProduct, Pi.single_apply]
        rw [← h1, hej, Matrix.mulVec_sum]
        simp_rw [Matrix.mulVec_smul]
      rw [hAej]
      refine Submodule.sum_mem _ (fun k _ => ?_)
      by_cases hkd : k.1 < d
      · have h0 : A.mulVec (bTop k : Fin M → ℤ) = 0 := by
          have hk : k = Fin.castLE hdm ⟨k.1, hkd⟩ := Fin.ext rfl
          rw [hk]; exact hbTop_mem_K ⟨k.1, hkd⟩
        rw [h0, smul_zero]; exact Submodule.zero_mem _
      · refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
        refine ⟨⟨k.1 - d, by omega⟩, ?_⟩
        have hk : (⟨d + (k.1 - d), by omega⟩ : Fin M) = k := Fin.ext (by dsimp; omega)
        simp only [hk]
    have hle2 : R ≤ M - d := by
      have hcard_le : R ≤ Module.finrank ℤ imgSpan := by
        let f : Fin R → imgSpan := fun j => ⟨fun i => A i (colIdx j), hcol_in j⟩
        have hfli : LinearIndependent ℤ f := by
          rw [Fintype.linearIndependent_iff]
          intro c hc
          have hval : ∑ j : Fin R, c j • (fun i => A i (colIdx j)) = 0 := by
            have := congr_arg Subtype.val hc; simpa [f] using this
          exact Fintype.linearIndependent_iff.mp hcol_li c hval
        simpa [Fintype.card_fin] using hfli.fintype_card_le_finrank
      have hfin_le : Module.finrank ℤ imgSpan ≤ M - d := by
        have hcard : (Set.range (fun t : Fin (M - d) => A.mulVec (bTop ⟨d + t.1, by omega⟩ : Fin M → ℤ))).toFinset.card ≤ M - d := by
          have hset : (Set.range (fun t : Fin (M - d) => A.mulVec (bTop ⟨d + t.1, by omega⟩ : Fin M → ℤ))).toFinset =
              Finset.univ.image (fun t : Fin (M - d) => A.mulVec (bTop ⟨d + t.1, by omega⟩ : Fin M → ℤ)) := by
            ext x; simp
          rw [hset]
          exact Finset.card_image_le.trans (by simp)
        exact (finrank_span_le_card (R := ℤ) _).trans hcard
      omega
    omega
  subst hd_eq
  -- Define `B_K` (first `M - R` vectors of `bTop`) and `E` (last `R` vectors of `bTop`)!
  let B_K : Matrix (Fin (M - R)) (Fin M) ℤ := fun i j => (bTop (Fin.castLE hdm i) : Fin M → ℤ) j
  let E : Matrix (Fin R) (Fin M) ℤ := fun i j => (bTop ⟨(M - R) + i.1, by omega⟩ : Fin M → ℤ) j
  have hAB : A * B_Kᵀ = 0 := by
    ext r i
    have hmem := hbTop_mem_K i
    change A.mulVec (bTop (Fin.castLE hdm i) : Fin M → ℤ) = 0 at hmem
    have hr := congr_fun hmem r
    simp only [Matrix.mul_apply, Matrix.zero_apply, B_K]
    exact hr
  -- Unimodularity of `U`: its rows are `bTop` reindexed by `e = finSumFinEquiv`, so `U` is
  -- the transition matrix of a `ℤ`-basis of `Fin M → ℤ`, hence `U` is invertible over `ℤ` (`|det U| = 1`)!
  let e : Fin (M - R) ⊕ Fin R ≃ Fin M := finSumFinEquiv.trans (finCongr (by omega))
  let U : Matrix (Fin (M - R) ⊕ Fin R) (Fin (M - R) ⊕ Fin R) ℤ :=
    Matrix.of (fun r c => Sum.elim (fun i => B_K i (e c)) (fun i => E i (e c)) r)
  have hU_row_eq : ∀ r : Fin (M - R) ⊕ Fin R, ∀ c : Fin (M - R) ⊕ Fin R,
      U r c = (bTop (e r) : Fin M → ℤ) (e c) := by
    intro r c
    rcases r with i | i
    · have he : e (Sum.inl i) = Fin.castLE hdm i := Fin.ext (by simp [e, finSumFinEquiv])
      simp [U, B_K, he]
    · have he : e (Sum.inr i) = ⟨(M - R) + i.1, by omega⟩ := Fin.ext (by simp [e, finSumFinEquiv])
      simp [U, E, he]
  let V : Matrix (Fin (M - R) ⊕ Fin R) (Fin (M - R) ⊕ Fin R) ℤ :=
    Matrix.of (fun r c => bTop.repr ⟨Pi.single (e r) 1, trivial⟩ (e c))
  have hVU : V * U = 1 := by
    ext r c
    rw [Matrix.mul_apply]
    simp_rw [V, Matrix.of_apply, hU_row_eq]
    have hsum : ∑ k : Fin (M - R) ⊕ Fin R,
        bTop.repr ⟨Pi.single (e r) 1, trivial⟩ (e k) * (bTop (e k) : Fin M → ℤ) (e c) =
        ∑ k : Fin M, bTop.repr ⟨Pi.single (e r) 1, trivial⟩ k * (bTop k : Fin M → ℤ) (e c) :=
      Fintype.sum_equiv e _ _ (fun _ => rfl)
    rw [hsum]
    have hrepr := congr_arg (fun v : (⊤ : Submodule ℤ (Fin M → ℤ)) => (v : Fin M → ℤ) (e c))
      (bTop.sum_repr ⟨Pi.single (e r) 1, trivial⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] at hrepr
    rw [hrepr, Pi.single_apply, Matrix.one_apply]
    by_cases hrc : r = c
    · subst hrc; simp
    · have hne : e c ≠ e r := fun h => hrc (e.injective h.symm)
      simp [hrc, hne]
  have hU_det : |U.det| = 1 := by
    have hmul : V.det * U.det = 1 := by
      have := congr_arg Matrix.det hVU
      rwa [Matrix.det_mul, Matrix.det_one] at this
    have hunit : IsUnit U.det := isUnit_iff_exists_inv.mpr ⟨V.det, by linarith⟩
    rcases Int.isUnit_iff.mp hunit with h1 | hm1
    · simp [h1]
    · simp [hm1]
  have hAE_det : (A * Eᵀ).det ≠ 0 := by
    intro h0
    have hnot : ¬ LinearIndependent ℤ (fun i : Fin R => fun r : Fin R => (A * Eᵀ) r i) := by
      -- Since `(A * Eᵀ).det = 0`, its columns are `ℚ`-dependent, hence `ℤ`-dependent!
      have hdetQ : ((A * Eᵀ).map (Int.cast : ℤ → ℚ)).det = 0 := by
        have hmap : (A * Eᵀ).map (Int.cast : ℤ → ℚ) = (Int.castRingHom ℚ).mapMatrix (A * Eᵀ) := rfl
        rw [hmap, ← RingHom.map_det, h0, map_zero]
      rcases Matrix.exists_mulVec_eq_zero_iff.mpr hdetQ with ⟨vQ, hvQ_ne, hvQ_ker⟩
      -- Clear denominators of `vQ` to get a nonzero integer vector `vZ` with `(A * Eᵀ).mulVec vZ = 0`!
      let D : ℕ := ∏ i : Fin R, (vQ i).den
      have hD_pos : 0 < D := Finset.prod_pos (fun i _ => (vQ i).pos)
      let vZ : Fin R → ℤ := fun i => (vQ i).num * ((D / (vQ i).den : ℕ) : ℤ)
      have hvZ_cast : ∀ i, (vZ i : ℚ) = (D : ℚ) * vQ i := by
        intro i
        dsimp [vZ]
        have hdvd : (vQ i).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
        have hden_ne : ((vQ i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (vQ i).pos.ne'
        have hdiv : ((D / (vQ i).den : ℕ) : ℚ) * ((vQ i).den : ℚ) = (D : ℚ) := by
          exact_mod_cast Nat.div_mul_cancel hdvd
        push_cast
        have hnum := (Rat.mul_den_eq_num (vQ i)).symm
        calc
          ((vQ i).num : ℚ) * ((D / (vQ i).den : ℕ) : ℚ)
            = (vQ i * ((vQ i).den : ℚ)) * ((D / (vQ i).den : ℕ) : ℚ) := by rw [← hnum]
          _ = (((D / (vQ i).den : ℕ) : ℚ) * ((vQ i).den : ℚ)) * vQ i := by ring
          _ = (D : ℚ) * vQ i := by rw [hdiv]
      have hvZ_ne : vZ ≠ 0 := by
        intro h0z
        apply hvQ_ne; funext i
        have h1 := hvZ_cast i
        have h0i : vZ i = 0 := congr_fun h0z i
        rw [h0i, Int.cast_zero] at h1
        exact (mul_eq_zero.mp h1.symm).resolve_left (Nat.cast_ne_zero.mpr hD_pos.ne')
      intro hli
      apply hvZ_ne
      funext i
      refine Fintype.linearIndependent_iff.mp hli vZ ?_ i
      funext r
      have hrQ : (((∑ j : Fin R, vZ j • (A * Eᵀ) r j : ℤ) : ℚ)) = 0 := by
        simp only [smul_eq_mul, Int.cast_sum, Int.cast_mul, hvZ_cast]
        have hker_r := congr_fun hvQ_ker r
        simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply] at hker_r
        have hrew : ∑ j : Fin R, (D : ℚ) * vQ j * ((A * Eᵀ) r j : ℚ) =
            (D : ℚ) * ∑ j : Fin R, ((A * Eᵀ) r j : ℚ) * vQ j := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
        rw [hrew, hker_r, mul_zero]
      have : ∑ j : Fin R, vZ j • (A * Eᵀ) r j = 0 := by exact_mod_cast hrQ
      simpa using this
    apply hnot
    have hcols_eq : (fun i : Fin R => fun r : Fin R => (A * Eᵀ) r i) =
        fun i : Fin R => A.mulVec (bTop ⟨(M - R) + i.1, by have := i.2; omega⟩ : Fin M → ℤ) := by
      funext i r
      rfl
    rw [hcols_eq]
    have hImg_li' : LinearIndependent ℤ (fun t : Fin R =>
        A.mulVec (bTop ⟨(M - R) + t.1, by omega⟩ : Fin M → ℤ)) := by
      have hcard : M - (M - R) = R := by omega
      exact hImg_li.comp (finCongr hcard.symm) (finCongr hcard.symm).injective
    exact hImg_li'
  exact ⟨B_K, E, hAB, hU_det, hAE_det⟩

/-! ## Part 3: Bombieri–Vaaler Theorem over `ℤ` -/

/-- **Bombieri–Vaaler Lattice-Height Theorem** (`advances/paper.tex` Section 2.2):
For any full-row-rank `A : Matrix (Fin R) (Fin M) ℤ` (`R < M`) and any positive integer `g`
dividing every `R × R` minor of `A`, there exists a nonzero integer kernel vector `x : Fin M → ℤ`
with `A.mulVec x = 0` and
`|x j| ≤ √(M - R) * (√(det(A Aᵀ)) / g) ^ (1 / (M - R))` for every `j : Fin M`. -/
theorem bombieri_vaaler_int {R M g : ℕ} (hRM : R < M) (hg_pos : 0 < g)
    (A : Matrix (Fin R) (Fin M) ℤ)
    (hRank : ∃ colIdx : Fin R → Fin M, (Matrix.of fun i j => A i (colIdx j)).det ≠ 0)
    (hg_dvd : ∀ colIdx : Fin R → Fin M, (g : ℤ) ∣ (Matrix.of fun i j => A i (colIdx j)).det) :
    ∃ x : Fin M → ℤ, x ≠ 0 ∧ A.mulVec x = 0 ∧
      ∀ j : Fin M, (|x j| : ℝ) ≤
        Real.sqrt ((M - R : ℕ) : ℝ) *
          (Real.sqrt (((A.map (Int.cast : ℤ → ℝ)) * (A.map (Int.cast : ℤ → ℝ))ᵀ).det) / (g : ℝ)) ^
            ((1 : ℝ) / ((M - R : ℕ) : ℝ)) := by
  set d : ℕ := M - R
  have hd_pos : 0 < d := by omega
  have hd_posR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
  rcases exists_primitive_kernel_extension hRM A hRank with ⟨B_K, E, hAB_Z, hU_det_Z, hAE_det_Z⟩
  let A_R : Matrix (Fin R) (Fin M) ℝ := A.map (Int.cast : ℤ → ℝ)
  let B_R : Matrix (Fin d) (Fin M) ℝ := B_K.map (Int.cast : ℤ → ℝ)
  let E_R : Matrix (Fin R) (Fin M) ℝ := E.map (Int.cast : ℤ → ℝ)
  have hAB_R : A_R * B_Rᵀ = 0 := by
    ext i k
    have h := congr_arg (fun z : ℤ => (z : ℝ)) (congr_fun (congr_fun hAB_Z i) k)
    simpa [A_R, B_R, Matrix.mul_apply] using h
  -- Rows of `B_K` are `ℝ`-linearly independent (since `|det U| = 1`), hence `0 < det(B_R * B_Rᵀ)`.
  let e : Fin d ⊕ Fin R ≃ Fin M := finSumFinEquiv.trans (finCongr (by omega))
  let U_Z : Matrix (Fin d ⊕ Fin R) (Fin d ⊕ Fin R) ℤ :=
    Matrix.of (fun r c => Sum.elim (fun i => B_K i (e c)) (fun i => E i (e c)) r)
  let U_R : Matrix (Fin d ⊕ Fin R) (Fin d ⊕ Fin R) ℝ :=
    Matrix.of (fun r c => Sum.elim (fun i => B_R i (e c)) (fun i => E_R i (e c)) r)
  have hUR_eq : U_R = (Int.castRingHom ℝ).mapMatrix U_Z := by
    ext r c; rcases r with i | i <;> simp [U_R, U_Z, B_R, E_R]
  have hUR_det : |U_R.det| = 1 := by
    rw [hUR_eq, ← RingHom.map_det]
    have h1 : |((U_Z.det : ℤ) : ℝ)| = 1 := by exact_mod_cast hU_det_Z
    exact h1
  have hBR_li : ∀ z : Fin d → ℝ, (∀ j : Fin M, ∑ i : Fin d, z i * B_R i j = 0) → z = 0 := by
    intro z hz
    let zExt : Fin d ⊕ Fin R → ℝ := Sum.elim z 0
    have hvec : U_Rᵀ.mulVec zExt = 0 := by
      funext c
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fintype.sum_sum_type,
        U_R, Matrix.of_apply, zExt, Sum.elim_inl, Sum.elim_inr, mul_zero, Finset.sum_const_zero,
        add_zero, Pi.zero_apply]
      simpa [mul_comm] using hz (e c)
    have hdet_ne : U_Rᵀ.det ≠ 0 := by
      rw [Matrix.det_transpose]
      intro h0; rw [h0, abs_zero] at hUR_det; norm_num at hUR_det
    have hzExt0 : zExt = 0 := by
      have h1 := congr_arg U_Rᵀ.adjugate.mulVec hvec
      rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.mulVec_zero, Matrix.smul_mulVec,
          Matrix.one_mulVec] at h1
      funext r
      exact (mul_eq_zero.mp (congr_fun h1 r)).resolve_left hdet_ne
    funext i
    exact congr_fun hzExt0 (Sum.inl i)
  -- Cholesky factor `L` of `B_R`: `L * Lᵀ = B_R * B_Rᵀ`.
  rcases exists_gram_cholesky B_R with ⟨L, _, hL_diag, hL_mul, hL_det, _⟩
  have hL_det_ne : L.det ≠ 0 := by
    intro h0
    have h0T : Lᵀ.det = 0 := by rwa [Matrix.det_transpose]
    rcases Matrix.exists_mulVec_eq_zero_iff.mpr h0T with ⟨z, hz_ne, hz_ker⟩
    have hnorm0 : ∑ j : Fin M, (∑ i : Fin d, z i * B_R i j) ^ 2 = 0 := by
      rw [gram_cholesky_norm_eq hL_mul z]
      refine Finset.sum_eq_zero (fun k _ => ?_)
      have hk := congr_fun hz_ker k
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply] at hk
      have hsum : ∑ i : Fin d, z i * L i k = 0 := by simpa [mul_comm] using hk
      rw [hsum, zero_pow two_ne_zero]
    have hzero : ∀ j : Fin M, ∑ i : Fin d, z i * B_R i j = 0 := by
      intro j
      have hsq0 : (∑ i : Fin d, z i * B_R i j) ^ 2 = 0 := by
        have hle := Finset.single_le_sum (f := fun j' => (∑ i : Fin d, z i * B_R i j') ^ 2)
          (fun j' _ => sq_nonneg _) (Finset.mem_univ j)
        nlinarith [sq_nonneg (∑ i : Fin d, z i * B_R i j)]
      exact sq_eq_zero_iff.mp hsq0
    exact hz_ne (hBR_li z hzero)
  have hBK_det_pos : 0 < (B_R * B_Rᵀ).det := by
    rw [← hL_mul, Matrix.det_mul, Matrix.det_transpose]
    exact mul_self_pos.mpr hL_det_ne
  -- Covolume duality: `det(B_R * B_Rᵀ) * det(A_R * E_Rᵀ)^2 = det(A_R * A_Rᵀ)`.
  have hdual := gram_covolume_duality e B_R E_R A_R hAB_R hUR_det hBK_det_pos.ne'
  have hg_dvd_AE : (g : ℤ) ∣ (A * Eᵀ).det := minor_gcd_dvd_det_mul A E (g : ℤ) hg_dvd
  have hAE_ge_g : (g : ℝ) ≤ |(A_R * E_Rᵀ).det| := by
    have hcast : (A_R * E_Rᵀ).det = ((A * Eᵀ).det : ℝ) := by
      have h1 : A_R * E_Rᵀ = (Int.castRingHom ℝ).mapMatrix (A * Eᵀ) := by
        ext i j; simp [A_R, E_R, Matrix.mul_apply]
      rw [h1, ← RingHom.map_det]; rfl
    rw [hcast]
    have hg_abs : (g : ℤ) ∣ |(A * Eᵀ).det| := by
      rcases hg_dvd_AE with ⟨k, hk⟩
      exact ⟨|k|, by rw [hk, abs_mul, abs_of_nonneg (Nat.cast_nonneg g)]⟩
    have hleZ : (g : ℤ) ≤ |(A * Eᵀ).det| := Int.le_of_dvd (abs_pos.mpr hAE_det_Z) hg_abs
    exact_mod_cast hleZ
  have hL_det_le : |L.det| ≤ Real.sqrt ((A_R * A_Rᵀ).det) / (g : ℝ) := by
    have hLsq : |L.det| ^ 2 = (B_R * B_Rᵀ).det := by
      rw [sq_abs, sq]
      conv_lhs => rhs; rw [← Matrix.det_transpose L]
      rw [← Matrix.det_mul, hL_mul]
    have hAsq : (A_R * A_Rᵀ).det = (|L.det| * |(A_R * E_Rᵀ).det|) ^ 2 := by
      rw [mul_pow, hLsq, sq_abs, hdual]
    have hsqrtA : Real.sqrt ((A_R * A_Rᵀ).det) = |L.det| * |(A_R * E_Rᵀ).det| := by
      rw [hAsq, Real.sqrt_sq (mul_nonneg (abs_nonneg _) (abs_nonneg _))]
    have hgR : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.mpr hg_pos
    rw [le_div_iff₀ hgR, hsqrtA]
    exact mul_le_mul_of_nonneg_left hAE_ge_g (abs_nonneg _)
  -- Set target bound `B_bound` and choose `r` strictly above `|L.det|^(1/d)` yet `√d * r < ⌊B_bound⌋ + 1`!
  set B_bound : ℝ := Real.sqrt (d : ℝ) *
    (Real.sqrt ((A_R * A_Rᵀ).det) / (g : ℝ)) ^ ((1 : ℝ) / (d : ℝ))
  have hB_nonneg : 0 ≤ B_bound := by positivity
  set r_val : ℝ := ((Nat.floor B_bound : ℝ) + 1 + B_bound) / (2 * Real.sqrt (d : ℝ))
  have hsqrt_d_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_posR
  have hB_lt_floor : B_bound < (Nat.floor B_bound : ℝ) + 1 := Nat.lt_floor_add_one B_bound
  have hr_gt_B : B_bound / Real.sqrt (d : ℝ) < r_val := by
    dsimp [r_val]
    rw [div_lt_div_iff₀ hsqrt_d_pos (by positivity)]
    nlinarith
  have hr_pos : 0 < r_val := lt_of_le_of_lt (div_nonneg hB_nonneg hsqrt_d_pos.le) hr_gt_B
  have hsqrt_r_lt : Real.sqrt (d : ℝ) * r_val < (Nat.floor B_bound : ℝ) + 1 := by
    dsimp [r_val]
    have hrew : Real.sqrt (d : ℝ) * (((Nat.floor B_bound : ℝ) + 1 + B_bound) / (2 * Real.sqrt (d : ℝ))) =
        ((Nat.floor B_bound : ℝ) + 1 + B_bound) / 2 := by
      field_simp [hsqrt_d_pos.ne']
    rw [hrew]; linarith
  -- Basis `b : Basis (Fin d) ℝ (Fin d → ℝ)` given by the rows of `L`!
  have hLT_det : IsUnit Lᵀ.det := isUnit_iff_ne_zero.mpr (by rw [Matrix.det_transpose]; exact hL_det_ne)
  let eL : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ) :=
    LinearEquiv.ofLinearMap (Matrix.mulVecLin Lᵀ) (Matrix.mulVecLin (Lᵀ)⁻¹)
      (LinearMap.ext fun v => by
        change Lᵀ.mulVec (Lᵀ⁻¹.mulVec v) = v
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hLT_det, Matrix.one_mulVec])
      (LinearMap.ext fun v => by
        change Lᵀ⁻¹.mulVec (Lᵀ.mulVec v) = v
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hLT_det, Matrix.one_mulVec])
  let b : Module.Basis (Fin d) ℝ (Fin d → ℝ) := (Pi.basisFun ℝ (Fin d)).map eL
  have hb_apply : ∀ i : Fin d, b i = fun k => L i k := by
    intro i; funext k
    simp only [b, Module.Basis.map_apply, Pi.basisFun_apply, eL]
    change (Lᵀ.mulVec (Pi.single i (1 : ℝ))) k = L i k
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  have hMat_b : Matrix.of b = L := by ext i k; exact congr_fun (hb_apply i) k
  -- Apply Minkowski's Convex Body Theorem to the open cube `s = (-r_val, r_val)^d`!
  let s : Set (Fin d → ℝ) := Set.pi Set.univ (fun _ : Fin d => Set.Ioo (-r_val) r_val)
  have hs_symm : ∀ y ∈ s, -y ∈ s := by
    intro y hy k _
    have hk := hy k (Set.mem_univ k)
    simp only [Set.mem_Ioo, Pi.neg_apply] at hk ⊢
    exact ⟨by linarith [hk.2], by linarith [hk.1]⟩
  have hs_conv : Convex ℝ s := convex_pi (fun _ _ => convex_Ioo _ _)
  have hvol_s : volume s = ENNReal.ofReal ((2 * r_val) ^ d) := by
    rw [volume_pi, Measure.pi_pi]
    simp only [Real.volume_Ioo, sub_neg_eq_add, ← two_mul, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, ENNReal.ofReal_pow (by positivity : 0 ≤ 2 * r_val)]
  have hvol_F : volume (ZSpan.fundamentalDomain b) = ENNReal.ofReal |L.det| := by
    rw [ZSpan.volume_fundamentalDomain, hMat_b]
  have hdet_lt_rd : |L.det| < r_val ^ d := by
    have h1 : |L.det| ^ ((1 : ℝ) / (d : ℝ)) < r_val := by
      calc
        |L.det| ^ ((1 : ℝ) / (d : ℝ))
          ≤ (Real.sqrt ((A_R * A_Rᵀ).det) / (g : ℝ)) ^ ((1 : ℝ) / (d : ℝ)) :=
            Real.rpow_le_rpow (abs_nonneg _) hL_det_le (by positivity)
        _ = B_bound / Real.sqrt (d : ℝ) := by
            dsimp [B_bound]; rw [mul_div_cancel_left₀ _ hsqrt_d_pos.ne']
        _ < r_val := hr_gt_B
    have h2 := Real.rpow_lt_rpow (by positivity) h1 hd_posR
    rw [← Real.rpow_mul (abs_nonneg _), one_div_mul_cancel hd_posR.ne', Real.rpow_one,
        Real.rpow_natCast] at h2
    exact h2
  have hvol_lt : volume (ZSpan.fundamentalDomain b) * 2 ^ Module.finrank ℝ (Fin d → ℝ) < volume s := by
    rw [hvol_F, hvol_s, Module.finrank_fin_fun]
    have h2pow : (2 : ENNReal) ^ d = ENNReal.ofReal ((2 : ℝ) ^ d) := by
      rw [ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
    rw [h2pow, ← ENNReal.ofReal_mul (abs_nonneg _)]
    apply ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr
    rw [mul_pow, mul_comm ((2 : ℝ) ^ d)]
    exact mul_lt_mul_of_pos_right hdet_lt_rd (by positivity)
  have hfund : IsAddFundamentalDomain (Submodule.span ℤ (Set.range b)).toAddSubgroup
      (ZSpan.fundamentalDomain b) volume := ZSpan.isAddFundamentalDomain b volume
  have : Countable (Submodule.span ℤ (Set.range b)).toAddSubgroup := by
    let φ : (Fin d → ℤ) → (Submodule.span ℤ (Set.range b)).toAddSubgroup := fun z =>
      ⟨∑ i : Fin d, z i • b i, Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))⟩
    refine Function.Surjective.countable (f := φ) ?_
    rintro ⟨y, hy⟩
    change y ∈ Submodule.span ℤ (Set.range b) at hy
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hy
    rcases hy with ⟨c, rfl⟩
    refine ⟨fun i => c i, Subtype.ext ?_⟩
    dsimp [φ]
    exact (Finsupp.sum_fintype c (fun i a => a • b i) (fun _ => zero_smul _ _)).symm
  rcases MeasureTheory.exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
      hfund hs_symm hs_conv hvol_lt with ⟨ySub, hy_ne, hy_mem⟩
  -- Extract the nonzero integer coordinate vector `z : Fin d → ℤ` with `y = ∑ i, z i • b i`!
  have hy_span : (ySub : Fin d → ℝ) ∈ Submodule.span ℤ (Set.range b) := ySub.2
  rw [Finsupp.mem_span_range_iff_exists_finsupp] at hy_span
  rcases hy_span with ⟨cz, hcz⟩
  let z : Fin d → ℤ := fun i => cz i
  have hz_ne : z ≠ 0 := by
    intro hz0
    apply hy_ne
    apply Subtype.ext
    rw [← hcz]
    simp [Finsupp.sum, z, congr_fun hz0]
  have hy_eq : ∀ k : Fin d, (ySub : Fin d → ℝ) k = ∑ i : Fin d, (z i : ℝ) * L i k := by
    intro k
    rw [← hcz, Finsupp.sum_fintype cz (fun i a => a • b i) (fun _ => zero_smul _ _), Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro i _
    simp [hb_apply, z]
  -- Define `x : Fin M → ℤ := B_Kᵀ.mulVec z` (i.e., `x j = ∑ i, z i * B_K i j`)!
  let x : Fin M → ℤ := fun j => ∑ i : Fin d, z i * B_K i j
  have hx_cast : ∀ j : Fin M, (x j : ℝ) = ∑ i : Fin d, (z i : ℝ) * B_R i j := by
    intro j; dsimp [x, B_R]; push_cast; rfl
  have hx_ne : x ≠ 0 := by
    intro hx0
    have hz0 := hBR_li (fun i => (z i : ℝ)) (fun j => by
      have hx0j : x j = 0 := congr_fun hx0 j
      rw [← hx_cast j, hx0j, Int.cast_zero])
    exact hz_ne (funext (fun i => by
      have hz0i : (z i : ℝ) = 0 := congr_fun hz0 i
      exact_mod_cast hz0i))
  have hx_ker : A.mulVec x = 0 := by
    funext r
    simp only [Matrix.mulVec, dotProduct, x, Pi.zero_apply]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero (fun i _ => ?_)
    have hABri := congr_fun (congr_fun hAB_Z r) i
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply] at hABri
    have hrew : ∑ j : Fin M, A r j * (z i * B_K i j) = z i * ∑ j : Fin M, A r j * B_K i j := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
    rw [hrew, hABri, mul_zero]
  have hx_bd : ∀ j : Fin M, (|x j| : ℝ) ≤ B_bound := by
    intro j
    have hnorm_lt : ∑ k : Fin d, (∑ i : Fin d, (z i : ℝ) * L i k) ^ 2 < (d : ℝ) * r_val ^ 2 := by
      calc
        ∑ k : Fin d, (∑ i : Fin d, (z i : ℝ) * L i k) ^ 2
          < ∑ _k : Fin d, r_val ^ 2 := by
              refine Finset.sum_lt_sum_of_nonempty ⟨⟨0, hd_pos⟩, Finset.mem_univ _⟩ (fun k _ => ?_)
              have hk := hy_mem k (Set.mem_univ k)
              rw [hy_eq k] at hk
              have habs : |∑ i : Fin d, (z i : ℝ) * L i k| < r_val := abs_lt.mpr hk
              nlinarith [sq_abs (∑ i : Fin d, (z i : ℝ) * L i k), abs_nonneg (∑ i : Fin d, (z i : ℝ) * L i k)]
        _ = (d : ℝ) * r_val ^ 2 := by simp
    have hsq_lt : (x j : ℝ) ^ 2 < (Real.sqrt (d : ℝ) * r_val) ^ 2 := by
      have h1 : (x j : ℝ) ^ 2 ≤ ∑ j' : Fin M, (∑ i : Fin d, (z i : ℝ) * B_R i j') ^ 2 := by
        rw [hx_cast j]
        exact Finset.single_le_sum (f := fun j' => (∑ i : Fin d, (z i : ℝ) * B_R i j') ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
      rw [gram_cholesky_norm_eq hL_mul] at h1
      rw [mul_pow, Real.sq_sqrt hd_posR.le]
      exact lt_of_le_of_lt h1 hnorm_lt
    have habs_lt : |(x j : ℝ)| < (Nat.floor B_bound : ℝ) + 1 := by
      have h1 : |(x j : ℝ)| < Real.sqrt (d : ℝ) * r_val := by
        nlinarith [sq_abs (x j : ℝ), abs_nonneg (x j : ℝ), mul_pos hsqrt_d_pos hr_pos]
      exact h1.trans hsqrt_r_lt
    have hnat_lt : (x j).natAbs < Nat.floor B_bound + 1 := by
      have hcast : ((x j).natAbs : ℝ) < ((Nat.floor B_bound + 1 : ℕ) : ℝ) := by
        push_cast; simpa [Int.cast_abs] using habs_lt
      exact_mod_cast hcast
    have hnat_le : (x j).natAbs ≤ Nat.floor B_bound := Nat.lt_succ_iff.mp hnat_lt
    have hR : ((x j).natAbs : ℝ) ≤ (Nat.floor B_bound : ℝ) := by exact_mod_cast hnat_le
    calc
      (|x j| : ℝ) = ((x j).natAbs : ℝ) := by simp [Int.cast_abs]
      _ ≤ (Nat.floor B_bound : ℝ) := hR
      _ ≤ B_bound := Nat.floor_le hB_nonneg
  exact ⟨x, hx_ne, hx_ker, hx_bd⟩

/-- **Bombieri–Vaaler + Hadamard Corollary**: replaces `√det(A Aᵀ)` by the product of row
Euclidean norms `∏_i √(∑_j A_{i,j}^2)`. -/
theorem bombieri_vaaler_hadamard {R M g : ℕ} (hRM : R < M) (hg_pos : 0 < g)
    (A : Matrix (Fin R) (Fin M) ℤ)
    (hRank : ∃ colIdx : Fin R → Fin M, (Matrix.of fun i j => A i (colIdx j)).det ≠ 0)
    (hg_dvd : ∀ colIdx : Fin R → Fin M, (g : ℤ) ∣ (Matrix.of fun i j => A i (colIdx j)).det) :
    ∃ x : Fin M → ℤ, x ≠ 0 ∧ A.mulVec x = 0 ∧
      ∀ j : Fin M, (|x j| : ℝ) ≤
        Real.sqrt ((M - R : ℕ) : ℝ) *
          ((∏ i : Fin R, Real.sqrt (∑ k : Fin M, (A i k : ℝ) ^ 2)) / (g : ℝ)) ^
            ((1 : ℝ) / ((M - R : ℕ) : ℝ)) := by
  rcases bombieri_vaaler_int hRM hg_pos A hRank hg_dvd with ⟨x, hx_ne, hx_ker, hx_bd⟩
  refine ⟨x, hx_ne, hx_ker, fun j => (hx_bd j).trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  apply Real.rpow_le_rpow (by positivity) _ (by positivity)
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg g)
  have hhad := gram_hadamard (A.map (Int.cast : ℤ → ℝ))
  have hsq : Real.sqrt (∏ i : Fin R, ∑ k : Fin M, (A i k : ℝ) ^ 2) =
      ∏ i : Fin R, Real.sqrt (∑ k : Fin M, (A i k : ℝ) ^ 2) := by
    rw [Real.sqrt_eq_iff_mul_self_eq (Finset.prod_nonneg (fun i _ => Finset.sum_nonneg (fun k _ => sq_nonneg _)))
      (Finset.prod_nonneg (fun i _ => Real.sqrt_nonneg _)), ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    exact (Real.mul_self_sqrt (Finset.sum_nonneg (fun k _ => sq_nonneg _))).symm
  rw [← hsq]
  exact Real.sqrt_le_sqrt (by simpa [Matrix.map_apply] using hhad)

/-! ## Part 4: Minor-GCD Divisibility from Mod-`p` Low-Rank Row Blocks -/

/-- If row `i` of a square integer matrix `S` is divisible by `c i` for every `i`, then
`(∏ i, c i) ∣ S.det`. -/
lemma row_scale_dvd_det {R : ℕ} (S : Matrix (Fin R) (Fin R) ℤ) (c : Fin R → ℤ)
    (hc : ∀ i j, c i ∣ S i j) : (∏ i : Fin R, c i) ∣ S.det := by
  choose Q hQ using hc
  have hS : S = Matrix.diagonal c * Matrix.of Q := by
    ext i j; simp [Matrix.diagonal_mul, hQ]
  rw [hS, Matrix.det_mul, Matrix.det_diagonal]
  exact dvd_mul_right _ _

/-- **Mod-`p` Row-Block Rank Minor Divisibility**:
Let `p` be a prime, `S : Matrix (Fin R) (Fin R) ℤ`, and `B ⊆ Finset.univ` a subset of `m` rows
whose reductions mod `p` all lie in a `ZMod p`-subspace `W` of dimension `≤ r` (`r ≤ m`).
Then `(p : ℤ) ^ (m - r) ∣ S.det`. -/
theorem mod_prime_rank_dvd_det {R p r : ℕ} (hp : p.Prime)
    (S : Matrix (Fin R) (Fin R) ℤ) (B : Finset (Fin R))
    (W : Submodule (ZMod p) (Fin R → ZMod p))
    (hW_dim : Module.finrank (ZMod p) W ≤ r)
    (hB_mem : ∀ i ∈ B, (fun j => (S i j : ZMod p)) ∈ W) :
    ((p : ℤ) ^ (B.card - r)) ∣ S.det := by
  have : Fact p.Prime := ⟨hp⟩
  by_cases hmr : B.card ≤ r
  · rw [Nat.sub_eq_zero_of_le hmr, pow_zero]; exact one_dvd _
  -- Consider the `ZMod p`-linear map `f : (B → ZMod p) →ₗ[ZMod p] W` mapping `v ↦ ∑ i ∈ B, v i • row_i (mod p)`.
  let f : (B → ZMod p) →ₗ[ZMod p] W :=
    { toFun := fun v => ⟨∑ i : B, v i • (fun j => (S i.1 j : ZMod p)),
        Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (hB_mem i.1 i.2))⟩
      map_add' := fun v₁ v₂ => by ext j; simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c v => by ext j; simp [mul_smul, Finset.smul_sum] }
  -- By rank-nullity, `finrank (ker f) ≥ B.card - r`!
  have hker_dim : B.card - r ≤ Module.finrank (ZMod p) (LinearMap.ker f) := by
    have hrn := LinearMap.finrank_range_add_finrank_ker f
    have hdom : Module.finrank (ZMod p) (B → ZMod p) = B.card := by
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
    have hrg : Module.finrank (ZMod p) (LinearMap.range f) ≤ r :=
      (Submodule.finrank_le _).trans hW_dim
    omega
  set k : ℕ := B.card - r
  -- Pick a `ZMod p`-basis of `ker f`, extend to a `ZMod p`-basis of `B → ZMod p`!
  let bKer := Module.finBasis (ZMod p) (LinearMap.ker f)
  have hker_le : k ≤ Module.finrank (ZMod p) (LinearMap.ker f) := hker_dim
  -- Build a `B × B` invertible matrix `P_mod` over `ZMod p` whose first `k` rows lie in `ker f`!
  let vKer : Fin k → (B → ZMod p) := fun t => (bKer (Fin.castLE hker_le t) : B → ZMod p)
  have hvKer_li : LinearIndependent (ZMod p) vKer := by
    have h1 : LinearIndependent (ZMod p) (fun t : Fin k => bKer (Fin.castLE hker_le t)) :=
      bKer.linearIndependent.comp (Fin.castLE hker_le) (Fin.castLE_injective hker_le)
    rw [Fintype.linearIndependent_iff] at h1 ⊢
    intro g hg
    exact h1 g (Subtype.ext (by simpa [vKer] using hg))
  -- Extend `vKer` to a basis of `B → ZMod p` via a complementary subspace `Q`!
  let Kspan : Submodule (ZMod p) (B → ZMod p) := Submodule.span (ZMod p) (Set.range vKer)
  rcases Submodule.exists_isCompl Kspan with ⟨Q, hQ⟩
  let bQ := Module.finBasis (ZMod p) Q
  let qDim : ℕ := Module.finrank (ZMod p) Q
  have hKspan_dim : Module.finrank (ZMod p) Kspan = k := by
    rw [finrank_span_eq_card hvKer_li, Fintype.card_fin]
  have hdim_sum : k + qDim = Fintype.card B := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq Kspan Q
    rw [hQ.sup_eq_top, hQ.inf_eq_bot, finrank_top, finrank_bot, add_zero, hKspan_dim,
        Module.finrank_fintype_fun_eq_card] at h1
    exact h1.symm
  let vFull : Fin k ⊕ Fin qDim → (B → ZMod p) :=
    Sum.elim vKer (fun t => (bQ t : B → ZMod p))
  have hvFull_li : LinearIndependent (ZMod p) vFull := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [Fintype.sum_sum_type] at hc
    dsimp only [vFull, Sum.elim_inl, Sum.elim_inr] at hc
    have hK_mem : (∑ t : Fin k, c (Sum.inl t) • vKer t) ∈ Kspan :=
      Submodule.sum_mem _ (fun t _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, rfl⟩))
    have hQ_mem : (∑ t : Fin qDim, c (Sum.inr t) • (bQ t : B → ZMod p)) ∈ Q :=
      Submodule.sum_mem _ (fun t _ => Submodule.smul_mem _ _ (bQ t).2)
    have hK_eq_negQ : ∑ t : Fin k, c (Sum.inl t) • vKer t =
        -(∑ t : Fin qDim, c (Sum.inr t) • (bQ t : B → ZMod p)) := eq_neg_of_add_eq_zero_left hc
    have hboth : (∑ t : Fin k, c (Sum.inl t) • vKer t) ∈ Kspan ⊓ Q :=
      ⟨hK_mem, hK_eq_negQ.symm ▸ Q.neg_mem hQ_mem⟩
    rw [hQ.inf_eq_bot, Submodule.mem_bot] at hboth
    have hQ0 : ∑ t : Fin qDim, c (Sum.inr t) • (bQ t : B → ZMod p) = 0 := by
      rw [hboth, zero_add] at hc; exact hc
    intro x
    rcases x with t | t
    · exact Fintype.linearIndependent_iff.mp hvKer_li (fun t' => c (Sum.inl t')) hboth t
    · exact Fintype.linearIndependent_iff.mp bQ.linearIndependent (fun t' => c (Sum.inr t'))
        (Subtype.ext (by simpa using hQ0)) t
  let eB : B ≃ Fin k ⊕ Fin qDim := Fintype.equivOfCardEq (by simp [hdim_sum])
  let P_mod : Matrix B B (ZMod p) := Matrix.of (fun i j => vFull (eB i) j)
  have hPmod_det : P_mod.det ≠ 0 := by
    have hli : LinearIndependent (ZMod p) (fun i : B => fun j : B => P_mod i j) :=
      hvFull_li.comp eB eB.injective
    intro h0
    have h0T : P_modᵀ.det = 0 := by rwa [Matrix.det_transpose]
    rcases Matrix.exists_mulVec_eq_zero_iff.mpr h0T with ⟨v, hv_ne, hv_ker⟩
    apply hv_ne
    funext i
    refine Fintype.linearIndependent_iff.mp hli v ?_ i
    funext j
    have hj := congr_fun hv_ker j
    simpa [Matrix.mulVec, dotProduct, mul_comm] using hj
  -- Lift `P_mod` to an integer `R × R` matrix `P_Z` (acting as `P_mod.val` on `B × B`, identity outside `B`)!
  let P_Z : Matrix (Fin R) (Fin R) ℤ := fun i j =>
    if hi : i ∈ B then
      if hj : j ∈ B then ((P_mod ⟨i, hi⟩ ⟨j, hj⟩).val : ℤ) else 0
    else
      if i = j then 1 else 0
  have hPZ_det_mod : (P_Z.det : ZMod p) = P_mod.det := by
    let eR : B ⊕ {i : Fin R // i ∉ B} ≃ Fin R := Equiv.sumCompl (· ∈ B)
    let M_mod : Matrix (Fin R) (Fin R) (ZMod p) := P_Z.map (Int.cast : ℤ → ZMod p)
    have h1 : (P_Z.det : ZMod p) = M_mod.det := by
      have hmap : M_mod = (Int.castRingHom (ZMod p)).mapMatrix P_Z := rfl
      rw [hmap, ← RingHom.map_det]; rfl
    rw [h1, ← Matrix.det_reindex_self eR.symm M_mod]
    have hblk : Matrix.reindex eR.symm eR.symm M_mod =
        Matrix.fromBlocks P_mod 0 0 (1 : Matrix {i : Fin R // i ∉ B} {i : Fin R // i ∉ B} (ZMod p)) := by
      ext r₁ r₂
      rcases r₁ with ⟨i, hi⟩ | ⟨i, hi⟩ <;> rcases r₂ with ⟨j, hj⟩ | ⟨j, hj⟩
      · change (P_Z i j : ZMod p) = P_mod ⟨i, hi⟩ ⟨j, hj⟩
        simp [P_Z, hi, hj]
      · change (P_Z i j : ZMod p) = 0
        simp [P_Z, hi, hj]
      · have hne : i ≠ j := fun h => hi (h ▸ hj)
        change (P_Z i j : ZMod p) = 0
        simp [P_Z, hi, hne]
      · change (P_Z i j : ZMod p) = if (⟨i, hi⟩ : {x : Fin R // x ∉ B}) = ⟨j, hj⟩ then 1 else 0
        by_cases hij : i = j
        · subst hij; simp [P_Z, hi]
        · have hne : (⟨i, hi⟩ : {x : Fin R // x ∉ B}) ≠ ⟨j, hj⟩ := fun h => hij (congr_arg Subtype.val h)
          simp [P_Z, hi, hij, hne]
    rw [hblk, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]
  have hp_ndvd_P : ¬ ((p : ℤ) ∣ P_Z.det) := by
    intro hdvd
    have h0 : (P_Z.det : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd
    rw [hPZ_det_mod] at h0
    exact hPmod_det h0
  -- Identify the `k` rows of `P_Z * S` that are divisible by `p`!
  let Krows : Finset (Fin R) := (Finset.univ : Finset (Fin k)).image (fun t => (eB.symm (Sum.inl t)).1)
  have hKrows_card : Krows.card = k := by
    dsimp [Krows]
    rw [Finset.card_image_of_injective _ (fun t₁ t₂ h => by
      have h1 : eB.symm (Sum.inl t₁) = eB.symm (Sum.inl t₂) := Subtype.ext h
      exact Sum.inl.inj (eB.symm.injective h1)), Finset.card_fin]
  have hKrows_dvd : ∀ i ∈ Krows, ∀ j : Fin R, (p : ℤ) ∣ (P_Z * S) i j := by
    intro i hi j
    rcases Finset.mem_image.mp hi with ⟨t, _, rfl⟩
    set bIdx : B := eB.symm (Sum.inl t)
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    rw [Matrix.mul_apply, Int.cast_sum]
    have hsumB : ∑ l : Fin R, ((P_Z bIdx.1 l * S l j : ℤ) : ZMod p) =
        ∑ l : B, P_mod bIdx l * (S l.1 j : ZMod p) := by
      rw [← Finset.sum_subset (Finset.subset_univ B)]
      · rw [← Finset.sum_coe_sort B]
        apply Finset.sum_congr rfl
        intro l _
        simp [P_Z, bIdx.2, l.2]
      · intro l _ hl
        simp [P_Z, bIdx.2, hl]
    rw [hsumB]
    have hrow_eq : ∀ l : B, P_mod bIdx l = vKer t l := by
      intro l
      dsimp [P_mod, bIdx]
      rw [Equiv.apply_symm_apply]
      rfl
    simp_rw [hrow_eq]
    have hker := (bKer (Fin.castLE hker_le t)).2
    have hker_val : (f (vKer t)).1 = 0 := congr_arg Subtype.val hker
    simpa [f] using congr_fun hker_val j
  -- Apply `row_scale_dvd_det` to `P_Z * S` with `c i = if i ∈ Krows then p else 1`!
  have hdvd_prod : (p : ℤ) ^ k ∣ (P_Z * S).det := by
    have hprod_eq : ∏ i : Fin R, (if i ∈ Krows then (p : ℤ) else 1) = (p : ℤ) ^ k := by
      rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one,
          Finset.filter_mem_eq_inter, Finset.univ_inter, hKrows_card]
    rw [← hprod_eq]
    exact row_scale_dvd_det (P_Z * S) (fun i => if i ∈ Krows then (p : ℤ) else 1) (fun i j => by
      by_cases hi : i ∈ Krows
      · simp [hi, hKrows_dvd i hi j]
      · simp [hi])
  rw [Matrix.det_mul] at hdvd_prod
  have hcop : IsCoprime ((p : ℤ) ^ k) P_Z.det := by
    refine IsCoprime.pow_left ?_
    exact (Prime.coprime_iff_not_dvd (Nat.prime_iff_prime_int.mp hp)).mpr hp_ndvd_P
  exact hcop.dvd_of_dvd_mul_left hdvd_prod

/-- Combining pairwise-coprime prime-power divisors across a finite set of primes. -/
lemma coprime_primePow_prod_dvd {ι : Type*} (T : Finset ι) (p : ι → ℕ) (e : ι → ℕ) (z : ℤ)
    (hp : ∀ i ∈ T, (p i).Prime) (hinj : Set.InjOn p T)
    (hdvd : ∀ i ∈ T, ((p i : ℤ) ^ (e i)) ∣ z) :
    ((∏ i ∈ T, (p i) ^ (e i) : ℕ) : ℤ) ∣ z := by
  push_cast
  refine Finset.prod_dvd_of_coprime ?_ hdvd
  intro i hi j hj hij
  have hne : p i ≠ p j := fun h => hij (hinj hi hj h)
  have hcop_nat : Nat.Coprime (p i ^ e i) (p j ^ e j) :=
    ((Nat.coprime_primes (hp i hi) (hp j hj)).mpr hne).pow _ _
  have hcop_int : IsCoprime ((p i ^ e i : ℕ) : ℤ) ((p j ^ e j : ℕ) : ℤ) :=
    Nat.isCoprime_iff_coprime.mpr hcop_nat
  simpa using hcop_int

end OddZetaCount
