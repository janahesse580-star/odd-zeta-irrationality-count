import OddZetaCount.KernelHeight
import OddZetaCount.RootExpansions
import OddZetaCount.GridRoots
import OddZetaCount.RootPolynomial

/-!
# Selecting a full-row-rank subsystem of integral equations

The selected rows are distinct original rows. This preserves all
denominator counts, and vanishing on the subsystem implies vanishing on
the entire matrix, including the case of an empty independent family.
-/

noncomputable section
set_option autoImplicit false
namespace OddZetaCount.FixedSpan
open Matrix Finset Module

variable {M : ℕ}

private lemma exists_basis_rows {ι : Type*} [Finite ι] (v : ι → Fin M → ℚ) :
    ∃ (I : ℕ) (a : Fin I ↪ ι), LinearIndependent ℚ (v ∘ a) ∧
      Submodule.span ℚ (Set.range (v ∘ a)) = Submodule.span ℚ (Set.range v) := by
  classical
  obtain ⟨κ,f,hf,hsp,hli⟩ := exists_linearIndependent' ℚ v
  let : Finite κ := Finite.of_injective f hf
  let := Fintype.ofFinite κ
  let e := (Fintype.equivFin κ).symm
  refine ⟨_, ⟨f ∘ e,hf.comp e.injective⟩, hli.comp e e.injective, ?_⟩
  change Submodule.span ℚ (Set.range ((v ∘ f) ∘ e)) = _
  rw [Set.range_comp,e.surjective.range_eq,Set.image_univ,hsp]

private lemma minor_of_independent {I : ℕ} (A : Matrix (Fin I) (Fin M) ℤ)
    (h : LinearIndependent ℚ (A.map (Int.castRingHom ℚ)).row) :
    ∃ c : Fin I → Fin M, (Matrix.of fun i j => A i (c j)).det ≠ 0 := by
  let Q := A.map (Int.castRingHom ℚ)
  obtain ⟨J,a,hli,hsp⟩ := exists_basis_rows Q.col
  have hdim : I = J := by
    have hr : Q.rank = Fintype.card (Fin I) := LinearIndependent.rank_matrix h
    rw [Matrix.rank_eq_finrank_span_cols, ← hsp, finrank_span_eq_card hli,
      Fintype.card_fin,Fintype.card_fin] at hr
    exact hr.symm
  subst J
  have hi : LinearIndependent ℚ (Q.submatrix id a).col := hli
  have hdet : (Q.submatrix id a).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).mp
      (Matrix.mulVec_injective_iff_isUnit.mp (Matrix.mulVec_injective_iff.mpr hi))).ne_zero
  refine ⟨a,fun h0 => hdet ?_⟩
  change ((Int.castRingHom ℚ).mapMatrix (Matrix.of fun i j => A i (a j))).det = 0
  rw [← RingHom.map_det,h0,map_zero]

/-- A rank witness by a nonzero minor, together with the implication on
integer solution sets and an injective selection of original row labels. -/
theorem select_root_equations {ι : Type*} [Finite ι] (A : Matrix ι (Fin M) ℤ) :
    ∃ (I : ℕ) (a : Fin I ↪ ι),
      (∃ c : Fin I → Fin M, (Matrix.of fun i j => A (a i) (c j)).det ≠ 0) ∧
      ∀ x : Fin M → ℤ, (A.submatrix a id).mulVec x = 0 → A.mulVec x = 0 := by
  let Q := A.map (Int.castRingHom ℚ)
  obtain ⟨I,a,hli,hsp⟩ := exists_basis_rows Q.row
  refine ⟨I,a,minor_of_independent (A.submatrix a id) hli,?_⟩
  intro x hx
  let y (j : Fin M) : ℚ := (x j : ℚ)
  let L : (Fin M → ℚ) →ₗ[ℚ] ℚ :=
    { toFun := fun w => w ⬝ᵥ y
      map_add' := fun _ _ => add_dotProduct _ _ _
      map_smul' := by intro c w; simp [smul_dotProduct] }
  have hs : Submodule.span ℚ (Set.range Q.row) ≤ LinearMap.ker L := by
    rw [← hsp]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    apply LinearMap.mem_ker.mpr
    have hxi := congrArg (fun z : ℤ => (z:ℚ)) (congrFun hx i)
    change (∑ j, (A (a i) j:ℚ) * (x j:ℚ)) = 0
    simpa [Matrix.mulVec,dotProduct] using hxi
  funext i
  have hrow : Q.row i ∈ LinearMap.ker L := hs (Submodule.subset_span ⟨i,rfl⟩)
  have hi := LinearMap.mem_ker.mp hrow
  apply Int.cast_injective (α := ℚ)
  simpa [L,Q,Matrix.row,Matrix.mulVec,y,dotProduct] using hi

end OddZetaCount.FixedSpan
end

/-!
# The full-grid root equations in integral coordinates

The rows are indexed by the distinct phases and the nonnegative half
of the root interval. Select an independent subsystem without changing
the solution set. Its denominator counts never exceed the actual
half-window counts, including denominators shared by many scales.
-/

noncomputable section
set_option autoImplicit false
namespace OddZetaCount.FixedSpan
open Matrix Polynomial Finset

variable {n u D L : ℕ} {S : Finset ℕ}

def rootDirection (S : Finset ℕ) (V : ℕ → Fin u → ℤ) (d : ℕ) (k : Fin u) : ℤ :=
  ∑ b ∈ S.filter (fun b => d ∣ b), V b k

abbrev RootIndex (S : Finset ℕ) (n L : ℕ) :=
  (↥(S.biUnion fullOrbit)) × Fin (L+n/2)

def nodeNum (i : RootIndex S n L) : ℤ :=
  (i.2.val:ℤ) * i.1.val.den + i.1.val.num

lemma nodeNum_div (i : RootIndex S n L) :
    (nodeNum i : ℚ) / i.1.val.den = i.2.val + i.1.val := by
  unfold nodeNum
  push_cast
  rw [add_div,Rat.num_div_den,mul_div_cancel_right₀ _ (by exact_mod_cast i.1.val.den_ne_zero)]

lemma node_in_half (i : RootIndex S n L) :
    0 < (nodeNum i : ℚ) / i.1.val.den ∧
    (nodeNum i : ℚ) / i.1.val.den ≤ (L:ℚ) + n/2 := by
  rw [nodeNum_div]
  obtain ⟨b,_,hb⟩ := mem_biUnion.mp i.1.property
  obtain ⟨h0,h1⟩ := fullOrbit_range hb
  have hlt : i.2.val + 1 ≤ L + n/2 := i.2.isLt
  have hle : 2*(i.2.val+1) ≤ 2*L+n := by omega
  have hle' : 2*((i.2.val:ℚ)+1) ≤ 2*L+n := by exact_mod_cast hle
  exact ⟨by positivity, by linarith⟩

lemma rootCount_le_totient {I : ℕ} (a : Fin I ↪ RootIndex S n L) {b : ℕ} (hb : 2 ≤ b) :
    rootCount (fun i => (a i).1.val.den) b ≤ (L+n/2)*b.totient := by
  let F (i : Fin I) := ((a i).2, (a i).1.val)
  have hi : Function.Injective F := by
    intro i j hij
    apply a.injective
    exact Prod.ext (Subtype.ext (congrArg Prod.snd hij)) (congrArg Prod.fst hij)
  conv_rhs => rw [← primitiveOrbit_card hb, ← Fintype.card_fin (L+n/2), ← card_univ, ← card_product]
  refine card_le_card_of_injOn F ?_ hi.injOn
  intro i h
  obtain ⟨d,_,hd⟩ := mem_biUnion.mp (a i).1.property
  obtain ⟨h0,h1⟩ := fullOrbit_range hd
  exact mem_product.mpr ⟨mem_univ _, (primitiveOrbit_iff hb).mpr ⟨h0,h1,(mem_filter.mp h).2⟩⟩

variable (e : Fin (u*(D+1)) ≃ Fin u × Fin (D+1)) (V : ℕ → Fin u → ℤ)

private lemma cleared_entry (hn : Even n) (i : RootIndex S n L)
    (j : Fin (u*(D+1))) : ∃ z : ℤ, (z:ℚ) =
      (rowClearMul i.1.val.den (2*D):ℚ) * (rootDirection S V i.1.val.den (e j).1:ℚ) *
        (basisE n (2*(e j).2.val)).eval ((nodeNum i:ℚ)/i.1.val.den) := by
  have hle : 2*(e j).2.val ≤ 2*D := Nat.mul_le_mul_left _ (Nat.le_of_lt_succ (e j).2.isLt)
  obtain ⟨z,hz⟩ := rowClearMul_clears_basisE hn i.1.val.den_pos hle (nodeNum i)
  refine ⟨z * rootDirection S V i.1.val.den (e j).1,?_⟩
  rw [Int.cast_mul, ← hz]
  ring

lemma rootPolynomial_eval_combined (x : Fin (u*(D+1)) → ℤ) (b : ℕ) (t : ℚ) :
    (combinedPoly S (rootPolynomial n e V x) b).eval t =
      ∑ j, (rootDirection S V b (e j).1:ℚ) * x j *
        (basisE n (2*(e j).2.val)).eval t := by
  unfold combinedPoly rootPolynomial rootDirection
  simp only [Polynomial.eval_finsetSum,eval_mul,eval_C,Int.cast_sum,Finset.sum_mul]
  exact Finset.sum_comm

structure IndependentRoots (S : Finset ℕ) (n L : ℕ)
    (e : Fin (u*(D+1)) ≃ Fin u × Fin (D+1)) (V : ℕ → Fin u → ℤ) where
  I : ℕ
  A : Matrix (Fin I) (Fin (u*(D+1))) ℤ
  rows : RootRows n u D A
  rank : ∃ c : Fin I → Fin (u*(D+1)), (Matrix.of fun i j => A i (c j)).det ≠ 0
  inS : ∀ i, rows.den i ∈ S
  count : ∀ b ∈ S, rootCount rows.den b ≤ (L+n/2)*b.totient
  direction : rows.dir = rootDirection S V
  node : ∀ i, 0 < (rows.num i:ℚ)/rows.den i ∧
    (rows.num i:ℚ)/rows.den i ≤ (L:ℚ) + n/2
  solutions : ∀ x : Fin (u*(D+1)) → ℤ, A.mulVec x = 0 →
    halfRoots S (rootPolynomial n e V x) n L

theorem independentRoots_nonempty (hS : ∀ b ∈ S, 2 ≤ b)
    (hclosed : ∀ b ∈ S, ∀ d, 2 ≤ d → d ∣ b → d ∈ S) (hn : Even n) (L : ℕ) :
    Nonempty (IndependentRoots S n L e V) := by
  choose f hf using cleared_entry (S := S) (L := L) e V hn
  let A := Matrix.of f
  obtain ⟨I,a,hminor,hsol⟩ := select_root_equations A
  let r : RootRows n u D (A.submatrix a id) :=
    ⟨(fun i => (a i).1.val.den), (fun i => nodeNum (a i)), (fun i => (a i).1.val.den_pos),
      rootDirection S V, (fun j => (e j).1), (fun j => (e j).2), (fun i j => hf (a i) j)⟩
  refine ⟨⟨I,A.submatrix a id,r,hminor, (fun i => orbit_den_mem hclosed (a i).1.property),
    (fun b hb => rootCount_le_totient a (hS b hb)),rfl,(fun i => node_in_half (a i)), ?_⟩⟩
  intro x hx θ hθ t ht
  let i : RootIndex S n L := (⟨θ,hθ⟩,⟨t,mem_range.mp ht⟩)
  have he := congrArg (fun z : ℤ => (z:ℚ)) (congrFun (hsol x hx) i)
  have hpos : (rowClearMul θ.den (2*D) : ℚ) ≠ 0 :=
    by exact_mod_cast (rowClearMul_pos θ.den_pos (2*D)).ne'
  apply mul_left_cancel₀ hpos
  rw [mul_zero, rootPolynomial_eval_combined, Finset.mul_sum]
  simp only [A, Matrix.mulVec,dotProduct,Matrix.of_apply,Pi.zero_apply,Int.cast_zero,
    Int.cast_sum,Int.cast_mul,hf,nodeNum_div] at he
  refine Eq.trans (sum_congr rfl fun j _ => ?_) he
  change _ = (rowClearMul θ.den (2*D) : ℚ) * (rootDirection S V θ.den (e j).1:ℚ) *
    (basisE n (2*(e j).2.val)).eval ((t:ℚ)+θ) * x j
  ring

end OddZetaCount.FixedSpan
