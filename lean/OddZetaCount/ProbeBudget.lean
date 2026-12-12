import OddZetaCount.LatticeHeight
import Mathlib.RingTheory.Localization.Module
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Finite determinant estimate for the probe matrix

Complete the integer probe matrix by standard coordinate columns. A
determinant-one change of rows is then paid for only on the added columns.
This is a finite estimate, independent of the analytic input used to bound
the transformed rows.
-/

noncomputable section
set_option autoImplicit false
namespace OddZetaCount

open Matrix Module Real

variable {p m : ℕ}

/-- The integer probe columns and a list of coordinate columns. -/
def probeCompletion (T : Matrix (Fin p) (Fin m) ℤ) (f : Fin (p - m) → Fin p) :
    Matrix (Fin p) (Fin m ⊕ Fin (p - m)) ℤ :=
  fromCols T ((1 : Matrix (Fin p) (Fin p) ℤ).submatrix id f)

private lemma probe_independent_rat (T : Matrix (Fin p) (Fin m) ℤ)
    (hinj : Function.Injective T.mulVec) :
    LinearIndependent ℚ (T.map (Int.castRingHom ℚ)).col := by
  let cast : (Fin p → ℤ) →ₗ[ℤ] (Fin p → ℚ) :=
    { toFun := fun v i => (v i : ℚ)
      map_add' := by intro x y; ext i; simp
      map_smul' := by intro n x; ext i; simp }
  have hc : Function.Injective cast := by
    intro x y h
    ext i
    exact Int.cast_injective (congrFun h i : (x i : ℚ) = (y i : ℚ))
  have hi := (Matrix.mulVec_injective_iff.mp hinj).map' cast (LinearMap.ker_eq_bot.mpr hc)
  exact hi.localization ℚ (nonZeroDivisors ℤ)

private lemma probe_basis_extension {v : Fin m → Fin p → ℚ}
    (hv : LinearIndependent ℚ v) :
    ∃ f : Fin (p - m) → Fin p, m + (p - m) = p ∧
      LinearIndependent ℚ (Sum.elim v
        (fun j => (1 : Matrix (Fin p) (Fin p) ℚ).col (f j))) := by
  classical
  let I := (1 : Matrix (Fin p) (Fin p) ℚ)
  let w : (Fin m ⊕ Fin p) → Fin p → ℚ := Sum.elim v I.col
  have h0 : LinearIndepOn ℚ w (Set.range Sum.inl) :=
    (linearIndepOn_range_iff Sum.inl_injective w).mpr hv
  let hsub := Set.subset_univ (Set.range (Sum.inl : Fin m → Fin m ⊕ Fin p))
  let S := h0.extend hsub
  let D : Set (Fin p) := {j | Sum.inr j ∈ S}
  let g : Fin m ⊕ D → Fin m ⊕ Fin p := Sum.map id Subtype.val
  have hg : Function.Injective g :=
    Sum.map_injective.mpr ⟨Function.injective_id, Subtype.val_injective⟩
  have hrange : Set.range g = S := by
    ext a
    constructor
    · rintro ⟨i | j, rfl⟩
      · exact h0.subset_extend hsub ⟨i, rfl⟩
      · exact j.property
    · intro ha
      cases a with
      | inl i => exact ⟨Sum.inl i, rfl⟩
      | inr j => exact ⟨Sum.inr ⟨j, ha⟩, rfl⟩
  have hlin : LinearIndependent ℚ (w ∘ g) := by
    rw [← linearIndepOn_range_iff hg w, hrange]
    exact h0.linearIndepOn_extend hsub
  have hall : Submodule.span ℚ (Set.range (w ∘ g)) = ⊤ := by
    rw [Set.range_comp, hrange, h0.span_image_extend_eq_span_image hsub, Set.image_univ]
    have hI : Submodule.span ℚ (Set.range I.col) = ⊤ := by
      rw [← Matrix.range_mulVecLin]
      simp [I]
    apply top_unique
    rw [← hI]
    exact Submodule.span_mono
      (show Set.range I.col ⊆ Set.range w by rintro _ ⟨i, rfl⟩; exact ⟨Sum.inr i, rfl⟩)
  have hdim := finrank_eq_card_basis (Basis.mk hlin hall.ge)
  simp only [finrank_pi, Fintype.card_fin, Fintype.card_sum] at hdim
  let e := (Fintype.equivFinOfCardEq (show Fintype.card D = p - m by omega)).symm
  refine ⟨fun j => (e j).val, by omega, ?_⟩
  convert hlin.comp (Equiv.sumCongr (Equiv.refl (Fin m)) e)
    (Equiv.sumCongr (Equiv.refl (Fin m)) e).injective using 1
  funext j
  cases j <;> rfl

/-- Integer injectivity suffices. The auxiliary columns are coordinate
vectors, so their images under a change of rows are individual columns
of the change-of-basis matrix. -/
theorem exists_probe_completion (T : Matrix (Fin p) (Fin m) ℤ)
    (hinj : Function.Injective T.mulVec) :
    ∃ (e : (Fin m ⊕ Fin (p - m)) ≃ Fin p) (f : Fin (p - m) → Fin p),
      ((probeCompletion T f).submatrix e id).det ≠ 0 := by
  obtain ⟨f, hdim, hf⟩ := probe_basis_extension (probe_independent_rat T hinj)
  let e := Fintype.equivFinOfCardEq
    (show Fintype.card (Fin m ⊕ Fin (p - m)) = p by simpa using hdim)
  let N := probeCompletion T f
  let Q := N.map (Int.castRingHom ℚ)
  have hQ : LinearIndependent ℚ Q.col := by
    convert hf using 1
    funext j i
    cases j with
    | inl j => rfl
    | inr j =>
        simp only [Sum.elim_inr]
        simp [Q, N, probeCompletion, Matrix.col, Matrix.one_apply]
  have hsq : Function.Injective (Q.submatrix e id).mulVec := by
    intro v w h
    apply Matrix.mulVec_injective_iff.mpr hQ
    ext i
    simpa [Matrix.mulVec, dotProduct] using congrFun h (e.symm i)
  have hd : (Q.submatrix e id).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.mulVec_injective_iff_isUnit.mp hsq)).ne_zero
  refine ⟨e, f, fun h => hd ?_⟩
  change ((Int.castRingHom ℚ).mapMatrix (N.submatrix e id)).det = 0
  rw [← RingHom.map_det, show (N.submatrix e id).det = 0 from h, map_zero]

/-- Leibniz bound, with a different bound for each row. -/
theorem probe_det_le_rows {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (a : ι → ℝ) (h : ∀ i j, |M i j| ≤ a i) :
    |M.det| ≤ (Nat.factorial (Fintype.card ι) : ℝ) * ∏ i, a i := by
  classical
  rw [Matrix.det_apply']
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ : Equiv.Perm ι, ∏ i, a i := by
      refine Finset.sum_le_sum fun σ _ => ?_
      rw [abs_mul, abs_unit_intCast, one_mul, Finset.abs_prod]
      rw [← Equiv.prod_comp σ a]
      exact Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) (fun i _ => h _ _)
    _ = _ := by simp [Fintype.card_perm]

/-- The added columns come from the change of rows U and get a separate
normalization exp(-2L). This shrinks each of them to at most exp(-L). -/
def normalizedProbe (T : Matrix (Fin p) (Fin m) ℤ)
    (U : Matrix (Fin p) (Fin p) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (L : ℝ) (f : Fin (p - m) → Fin p) :
    Matrix (Fin p) (Fin m ⊕ Fin (p - m)) ℝ :=
  fromCols (U * T.map (Int.castRingHom ℝ) * R⁻¹)
    (exp (-(2 * L)) • U.submatrix id f)

theorem normalizedProbe_row_bound (T : Matrix (Fin p) (Fin m) ℤ)
    (U : Matrix (Fin p) (Fin p) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (L : ℝ) (f : Fin (p - m) → Fin p) (A : Fin p → ℝ)
    (hA : ∀ i, 0 ≤ A i) (hU : ∀ i j, |U i j| ≤ exp L)
    (hRow : ∀ i j, |(U * T.map (Int.castRingHom ℝ) * R⁻¹) i j| ≤ A i)
    (i : Fin p) (j : Fin m ⊕ Fin (p - m)) :
    |normalizedProbe T U R L f i j| ≤ A i + exp (-L) := by
  cases j with
  | inl j => exact (hRow i j).trans (le_add_of_nonneg_right (exp_pos _).le)
  | inr j =>
    change |exp (-(2 * L)) * U i (f j)| ≤ _
    rw [abs_mul, abs_of_pos (exp_pos _)]
    refine (mul_le_mul_of_nonneg_left (hU i (f j)) (exp_pos _).le).trans ?_
    rw [← exp_add, show -(2 * L) + L = -L by ring]
    exact le_add_of_nonneg_left (hA i)

/-- Rescale the normalized blocks. The determinant of this block matrix
contributes |det R| times exp(2L(p-m)). -/
def probeRescaling (p : ℕ) (R : Matrix (Fin m) (Fin m) ℝ) (L : ℝ) :
    Matrix (Fin m ⊕ Fin (p - m)) (Fin m ⊕ Fin (p - m)) ℝ :=
  fromBlocks R 0 0 (exp (2 * L) • (1 : Matrix (Fin (p - m)) (Fin (p - m)) ℝ))

theorem normalizedProbe_rescale (T : Matrix (Fin p) (Fin m) ℤ)
    (U : Matrix (Fin p) (Fin p) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (L : ℝ) (f : Fin (p - m) → Fin p) (hR : R.det ≠ 0) :
    normalizedProbe T U R L f * probeRescaling p R L =
      U * (probeCompletion T f).map (Int.castRingHom ℝ) := by
  have hc : (probeCompletion T f).map (Int.castRingHom ℝ) =
      fromCols (T.map (Int.castRingHom ℝ))
        ((1 : Matrix (Fin p) (Fin p) ℝ).submatrix id f) := by
    ext i j
    cases j with
    | inl j => rfl
    | inr j => simp [probeCompletion, one_apply]
  have hE : U * (1 : Matrix (Fin p) (Fin p) ℝ).submatrix id f = U.submatrix id f :=
    Matrix.mul_submatrix_one (Equiv.refl _) f U
  rw [hc, Matrix.mul_fromCols, hE]
  unfold normalizedProbe probeRescaling
  rw [Matrix.fromCols_mul_fromBlocks, Matrix.mul_zero, Matrix.mul_zero, add_zero, zero_add,
    Matrix.mul_assoc, Matrix.nonsing_inv_mul R (isUnit_iff_ne_zero.mpr hR), Matrix.mul_one,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul,
    ← exp_add, neg_add_cancel, exp_zero, one_smul]

theorem normalizedProbe_det (T : Matrix (Fin p) (Fin m) ℤ)
    (U : Matrix (Fin p) (Fin p) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (L : ℝ) (f : Fin (p - m) → Fin p) (e : (Fin m ⊕ Fin (p - m)) ≃ Fin p)
    (hdetU : |U.det| = 1) (hR : R.det ≠ 0) :
    |(((probeCompletion T f).submatrix e id).det : ℝ)| =
      |((normalizedProbe T U R L f).submatrix e id).det| *
        (|R.det| * exp (2 * L * ((p - m : ℕ) : ℝ))) := by
  let C := probeCompletion T f
  let X := normalizedProbe T U R L f
  let D := probeRescaling p R L
  have hmul : X.submatrix e id * D =
      U.submatrix e e * (C.map (Int.castRingHom ℝ)).submatrix e id := by
    rw [Matrix.submatrix_mul_equiv U _ e e id]
    change _ = (U * (probeCompletion T f).map (Int.castRingHom ℝ)).submatrix e id
    rw [← normalizedProbe_rescale T U R L f hR]
    rfl
  have hdet : |(X.submatrix e id * D).det| =
      |(U.submatrix e e * (C.map (Int.castRingHom ℝ)).submatrix e id).det| :=
    congrArg (fun M => |Matrix.det M|) hmul
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_submatrix_equiv_self,
    abs_mul, abs_mul U.det, hdetU, one_mul] at hdet
  have hD : |D.det| = |R.det| * exp (2 * L * ((p - m : ℕ) : ℝ)) := by
    unfold D probeRescaling
    rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_smul, Matrix.det_one, mul_one,
      Fintype.card_fin, ← exp_nat_mul, abs_mul, abs_of_pos (exp_pos _), mul_comm _ (2 * L)]
  rw [← hD, hdet]
  exact congrArg abs ((Int.castRingHom ℝ).map_det (C.submatrix e id))

/-- The near-square determinant inequality. The cost of the change of
rows outside the row bounds is proportional to the column deficit p-m. -/
theorem probe_budget (T : Matrix (Fin p) (Fin m) ℤ)
    (U : Matrix (Fin p) (Fin p) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (L : ℝ) (A : Fin p → ℝ)
    (hinj : Function.Injective T.mulVec) (hdetU : |U.det| = 1) (hR : R.det ≠ 0)
    (hA : ∀ i, 0 ≤ A i) (hU : ∀ i j, |U i j| ≤ exp L)
    (hRow : ∀ i j, |(U * T.map (Int.castRingHom ℝ) * R⁻¹) i j| ≤ A i) :
    1 ≤ |R.det| * exp (2 * L * ((p - m : ℕ) : ℝ)) *
      (Nat.factorial p : ℝ) * ∏ i, (A i + exp (-L)) := by
  obtain ⟨e, f, hne⟩ := exists_probe_completion T hinj
  have ha := probe_det_le_rows ((normalizedProbe T U R L f).submatrix e id)
    (fun i => A (e i) + exp (-L)) (fun i j =>
      normalizedProbe_row_bound T U R L f A hA hU hRow (e i) j)
  rw [Fintype.card_congr e, Fintype.card_fin, e.prod_comp (fun i => A i + exp (-L))] at ha
  have hlower : (1 : ℝ) ≤ |(((probeCompletion T f).submatrix e id).det : ℝ)| := by
    exact_mod_cast Int.one_le_abs hne
  rw [normalizedProbe_det T U R L f e hdetU hR, mul_comm] at hlower
  rw [mul_assoc _ (Nat.factorial p : ℝ)]
  exact hlower.trans (mul_le_mul_of_nonneg_left ha
    (mul_nonneg (abs_nonneg _) (exp_pos _).le))

/-- Lattice version. The row bound is requested only on unit vectors in
the metric of the basis B. No normalization matrix is an input. -/
theorem probe_budget_gram {d : ℕ} (T : Matrix (Fin p) (Fin m) ℤ)
    (U : Matrix (Fin p) (Fin p) ℝ) (B : Matrix (Fin m) (Fin d) ℝ)
    (L : ℝ) (A : Fin p → ℝ)
    (hinj : Function.Injective T.mulVec) (hdetU : |U.det| = 1) (hB : (B * Bᵀ).det ≠ 0)
    (hA : ∀ i, 0 ≤ A i) (hU : ∀ i j, |U i j| ≤ exp L)
    (hRow : ∀ (i : Fin p) (z : Fin m → ℝ),
      (∑ j, (∑ k, z k * B k j) ^ 2) = 1 →
      |∑ k, (U * T.map (Int.castRingHom ℝ)) i k * z k| ≤ A i) :
    1 ≤ √((B * Bᵀ).det) * exp (2 * L * ((p - m : ℕ) : ℝ)) *
      (Nat.factorial p : ℝ) * ∏ i, (A i + exp (-L)) := by
  obtain ⟨C, _, _, hC, _, _⟩ := exists_gram_cholesky B
  have hv : (B * Bᵀ).det = (Cᵀ.det) ^ 2 := by
    rw [← hC, Matrix.det_mul, Matrix.det_transpose, sq]
  have hr : Cᵀ.det ≠ 0 := by
    intro he
    exact hB (by rw [hv, he]; norm_num)
  rw [hv, Real.sqrt_sq_eq_abs]
  refine probe_budget T U Cᵀ L A hinj hdetU hr hA hU ?_
  intro i j
  rw [Matrix.mul_apply]
  apply hRow i (fun k => (Cᵀ)⁻¹ k j)
  rw [gram_cholesky_norm_eq hC]
  have hc : ∀ k, (∑ l, (Cᵀ)⁻¹ l j * C l k) =
      (1 : Matrix (Fin m) (Fin m) ℝ) k j := by
    intro k
    rw [← Matrix.mul_nonsing_inv Cᵀ (isUnit_iff_ne_zero.mpr hr), Matrix.mul_apply]
    exact Finset.sum_congr rfl (fun l _ => mul_comm _ _)
  simp [hc, Matrix.one_apply]

/-- Exponent form of the determinant obstruction. Any strict negative
upper bound on the right-hand side rules out the integer injection. -/
theorem probe_budget_exp {d : ℕ} (T : Matrix (Fin p) (Fin m) ℤ)
    (U : Matrix (Fin p) (Fin p) ℝ) (B : Matrix (Fin m) (Fin d) ℝ)
    (L H : ℝ) (E : Fin p → ℝ)
    (hinj : Function.Injective T.mulVec) (hdetU : |U.det| = 1) (hB : (B * Bᵀ).det ≠ 0)
    (hVol : √((B * Bᵀ).det) ≤ exp H) (hU : ∀ i j, |U i j| ≤ exp L)
    (hRow : ∀ (i : Fin p) (z : Fin m → ℝ),
      (∑ j, (∑ k, z k * B k j) ^ 2) = 1 →
      |∑ k, (U * T.map (Int.castRingHom ℝ)) i k * z k| ≤ exp (E i)) :
    0 ≤ H + 2 * L * ((p - m : ℕ) : ℝ) + log (Nat.factorial p : ℝ) +
      ∑ i, (log 2 + max (E i) (-L)) := by
  have h := probe_budget_gram T U B L (fun i => exp (E i)) hinj hdetU hB
    (fun _ => (exp_pos _).le) hU hRow
  have hfac : 0 < (Nat.factorial p : ℝ) := by exact_mod_cast Nat.factorial_pos p
  rw [← Real.one_le_exp_iff, exp_add, exp_add, exp_add, exp_log hfac, Real.exp_sum]
  refine h.trans (mul_le_mul ?_ ?_ ?_ ?_)
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hVol (exp_pos _).le) hfac.le
  · refine Finset.prod_le_prod₀ (fun i _ => by positivity) ?_
    intro i _
    rw [exp_add, exp_log (by norm_num : (0 : ℝ) < 2), two_mul]
    exact add_le_add (exp_le_exp.mpr (le_max_left _ _)) (exp_le_exp.mpr (le_max_right _ _))
  · exact Finset.prod_nonneg fun i _ => by positivity
  · positivity

end OddZetaCount
