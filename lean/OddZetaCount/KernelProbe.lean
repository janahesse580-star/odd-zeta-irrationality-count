import OddZetaCount.EliminationRank
import OddZetaCount.RootPolynomial
import OddZetaCount.EvenBasis
import OddZetaCount.GridProbe
import OddZetaCount.GridTail

/-!
# Integer quotient columns independent of all kernel parameters

Take u independent rational solutions of the r elimination equations
and clear the denominators of each column. B and the exceptional index
list are the only data of the construction.
-/

noncomputable section
set_option autoImplicit false
namespace OddZetaCount.FixedSpan
open Finset

variable {B : Finset ℕ} {r u : ℕ}

structure QuotientColumns (B : Finset ℕ) (idx : Fin r → ℕ) (V : ℕ → Fin u → ℤ) : Prop where
  annihilate : ∀ i p, ∑ b ∈ B, ((b : ℚ)^idx i-1)*(V b p : ℚ) = 0
  independent : ∀ y : Fin u → ℤ, (∀ b ∈ B, ∑ p, V b p*y p = 0) → ∀ p, y p = 0

private def quotientMap (B : Finset ℕ) (idx : Fin r → ℕ) :
    (B → ℚ) →ₗ[ℚ] (Fin r → ℚ) where
  toFun y i := ∑ b : B, ((b.val : ℚ)^idx i - 1) * y b
  map_add' x y := by funext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' t x := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

private lemma clear_column (y : B → ℚ) :
    ∃ (d : ℕ) (v : ℕ → ℤ), 0 < d ∧ ∀ b : B, (v b : ℚ) = d * y b := by
  let d := ∏ b : B, (y b).den
  have hd (b : B) : (y b).den ∣ d := Finset.dvd_prod_of_mem _ (Finset.mem_univ b)
  choose m hm using hd
  let v (b : ℕ) := if hb : b ∈ B then (m ⟨b,hb⟩ : ℤ) * (y ⟨b,hb⟩).num else 0
  refine ⟨d, v, Finset.prod_pos (fun b _ => (y b).pos), ?_⟩
  intro b
  simp only [v, b.property, ↓reduceDIte, Subtype.coe_eta, Int.cast_mul, Int.cast_natCast]
  have h := (div_eq_iff (show ((y b).den : ℚ) ≠ 0 by exact_mod_cast (y b).pos.ne')).mp
    (y b).num_div_den
  rw [hm b, Nat.cast_mul, h]
  ring

theorem exists_quotientColumns (B : Finset ℕ) (idx : Fin r → ℕ) (hu : r+u ≤ B.card) :
    ∃ V : ℕ → Fin u → ℤ, QuotientColumns B idx V := by
  let F := quotientMap B idx
  let K := LinearMap.ker F
  have hk : u ≤ Module.finrank ℚ K := by
    have h := F.finrank_range_add_finrank_ker
    have h' := Submodule.finrank_le (LinearMap.range F)
    rw [Module.finrank_pi, Fintype.card_coe] at h
    rw [Module.finrank_pi, Fintype.card_fin] at h'
    unfold K
    omega
  let J : Fin u → Fin (Module.finrank ℚ K) := Fin.castLE hk
  let y (p : Fin u) : B → ℚ := (Module.finBasis ℚ K (J p) : K)
  have hy : LinearIndependent ℚ y :=
    ((Module.finBasis ℚ K).linearIndependent.comp J
      (fun i j h => Fin.ext (congrArg (@Fin.val (Module.finrank ℚ K)) h))).map' K.subtype (Submodule.ker_subtype K)
  have hsol (p : Fin u) : F (y p) = 0 := (Module.finBasis ℚ K (J p)).property
  choose d v hdv using fun p => clear_column (y p)
  have hd (p : Fin u) := (hdv p).1
  have hv (p : Fin u) := (hdv p).2
  refine ⟨fun b p => v p b, ?_, ?_⟩
  · intro i p
    rw [← Finset.sum_attach B]
    change ∑ b : B, ((b.val : ℚ)^idx i-1)*(v p b : ℚ) = 0
    calc
      _ = (d p : ℚ) * F (y p) i := by
        change _ = _ * ∑ b : B, ((b.val : ℚ)^idx i-1) * y p b
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [hv]
        ring
      _ = 0 := by rw [hsol, Pi.zero_apply, mul_zero]
  · intro x hx p
    have hs : ∑ q, ((d q : ℚ) * x q) • y q = 0 := by
      funext b
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      have hz := congrArg (fun a : ℤ => (a : ℚ)) (hx b b.property)
      push_cast at hz
      refine Eq.trans (Finset.sum_congr rfl fun q _ => ?_) hz
      rw [hv]
      ring
    have hz := Fintype.linearIndependent_iff.mp hy _ hs p
    exact_mod_cast (mul_eq_zero.mp hz).resolve_left (Nat.cast_ne_zero.mpr (hd p).ne')

end OddZetaCount.FixedSpan
end

#print axioms OddZetaCount.FixedSpan.exists_quotientColumns


/-!
# From quotient coordinates to polynomial tuples

The coefficient of each even block is obtained by applying the same
integer elimination matrix to a distinct group of coordinates. The
matrix has zero kernel, so the polynomial tuple does too.
-/

noncomputable section
set_option autoImplicit false
namespace OddZetaCount.FixedSpan
open Polynomial RankAllocation

variable {n D u r m : ℕ} {B : Finset ℕ}
    {e : Fin (u*(D+1)) ≃ Fin u × Fin (D+1)}
    {V : ℕ → Fin u → ℤ} {x : Fin (u*(D+1)) → ℤ}

def blockCoeff (e : Fin (u*(D+1)) ≃ Fin u × Fin (D+1))
    (V : ℕ → Fin u → ℤ) (x : Fin (u*(D+1)) → ℤ) (b : ℕ) (h : Fin (D+1)) : ℤ :=
  ∑ p, V b p * x (e.symm (p,h))

lemma rootPolynomial_blocks (n : ℕ) (e : Fin (u*(D+1)) ≃ Fin u × Fin (D+1))
    (V : ℕ → Fin u → ℤ) (x : Fin (u*(D+1)) → ℤ) (b : ℕ) :
    rootPolynomial n e V x b =
      ∑ h : Fin (D+1), C (blockCoeff e V x b h : ℚ) * basisE n (2*h.val) := by
  unfold rootPolynomial
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type, Finset.sum_comm]
  simp only [Equiv.apply_symm_apply, blockCoeff, Int.cast_sum, Int.cast_mul,
    map_sum, Finset.sum_mul]

lemma rootPolynomial_integral (n : ℕ) (e : Fin (u*(D+1)) ≃ Fin u × Fin (D+1))
    (V : ℕ → Fin u → ℤ) (x : Fin (u*(D+1)) → ℤ) (b : ℕ) :
    ∃ c : ℕ → ℤ, rootPolynomial n e V x b =
      ∑ h ∈ Finset.range (D+1), C (c h : ℚ) * basisE n (2*h) := by
  let c (i : ℕ) := if hi : i < D+1 then blockCoeff e V x b ⟨i,hi⟩ else 0
  refine ⟨c, ?_⟩
  rw [rootPolynomial_blocks, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [c, i.isLt, ↓reduceDIte, Fin.eta]

lemma rootPolynomial_even (n : ℕ) (e : Fin (u*(D+1)) ≃ Fin u × Fin (D+1))
    (V : ℕ → Fin u → ℤ) (x : Fin (u*(D+1)) → ℤ) (b : ℕ) :
    (rootPolynomial n e V x b).comp (-X) = rootPolynomial n e V x b := by
  simp only [rootPolynomial, Polynomial.sum_comp, mul_comp, C_comp, basisE_even]

lemma rootPolynomial_degree (hn : 0 < n) (e : Fin (u*(D+1)) ≃ Fin u × Fin (D+1))
    (V : ℕ → Fin u → ℤ) (x : Fin (u*(D+1)) → ℤ) (b : ℕ) :
    (rootPolynomial n e V x b).natDegree ≤ 2*D := by
  unfold rootPolynomial
  refine natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
  exact (natDegree_C_mul_le _ _).trans ((basisE_degree_le hn _).trans
    (Nat.mul_le_mul_left 2 (Nat.le_of_lt_succ (e j).2.isLt)))

theorem QuotientColumns.nonzero {idx : Fin r → ℕ} (hV : QuotientColumns B idx V)
    (hn : 0 < n) (e : Fin (u*(D+1)) ≃ Fin u × Fin (D+1))
    (hx : x ≠ 0) : ∃ b ∈ B, rootPolynomial n e V x b ≠ 0 := by
  by_contra! he
  have hzero (b : ℕ) (hb : b ∈ B) (h : Fin (D+1)) : blockCoeff e V x b h = 0 := by
    have he' := he b hb
    rw [rootPolynomial_blocks] at he'
    exact_mod_cast basisE_coefficients_zero hn (fun i => (blockCoeff e V x b i : ℚ)) he' h
  apply hx
  funext j
  obtain ⟨⟨p,h⟩, rfl⟩ := e.symm.surjective j
  exact hV.independent (fun p => x (e.symm (p,h))) (fun b hb => hzero b hb h) p

theorem QuotientColumns.eliminates {idx : Fin r → ℕ} (hV : QuotientColumns B idx V)
    (n : ℕ) (e : Fin (u*(D+1)) ≃ Fin u × Fin (D+1))
    (x : Fin (u*(D+1)) → ℤ) : Eliminates B idx (rootPolynomial n e V x) := by
  intro i
  simp only [rootPolynomial, Finset.smul_sum, Polynomial.smul_eq_C_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  simp only [← mul_assoc, ← C_mul, ← Finset.sum_mul, ← map_sum, hV.annihilate,
    zero_mul, map_zero]

lemma rootPolynomial_linear (n : ℕ) (e : Fin (u*(D+1)) ≃ Fin u × Fin (D+1))
    (V : ℕ → Fin u → ℤ) (K : Matrix (Fin m) (Fin (u*(D+1))) ℤ) (v : Fin m → ℤ) (b : ℕ) :
    rootPolynomial n e V (K.transpose.mulVec v) b =
      ∑ i, C (v i : ℚ) * rootPolynomial n e V (K i) b := by
  unfold rootPolynomial
  simp_rw [Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct, Int.cast_sum, Int.cast_mul,
    Finset.mul_sum, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [C_mul]
  ring

end OddZetaCount.FixedSpan
end

#print axioms OddZetaCount.FixedSpan.QuotientColumns.nonzero
#print axioms OddZetaCount.FixedSpan.QuotientColumns.eliminates
#print axioms OddZetaCount.FixedSpan.rootPolynomial_linear


/-!
# Probe matrix built from an integer kernel basis

Inputs are the actual rows of integer quotient coefficients and the
half-band linear equations. The window estimate is required only for
nonzero polynomial tuples that satisfy the elimination equations.
The denominator factor A precedes all choices of kernel parameters.
-/

noncomputable section
set_option autoImplicit false
namespace OddZetaCount.FixedSpan
open Polynomial RankAllocation

variable {B : Finset ℕ} {n D u r m s H L : ℕ}

lemma halfRoots_combination (e : Fin (u*(D+1)) ≃ Fin u × Fin (D+1))
    (V : ℕ → Fin u → ℤ) (K : Matrix (Fin m) (Fin (u*(D+1))) ℤ)
    (hr : ∀ i, halfRoots B (rootPolynomial n e V (K i)) n L)
    (v : Fin m → ℤ) : halfRoots B (rootPolynomial n e V (K.transpose.mulVec v)) n L := by
  intro θ hθ t ht
  have he : combinedPoly B (rootPolynomial n e V (K.transpose.mulVec v)) θ.den =
      ∑ i, C (v i : ℚ) * combinedPoly B (rootPolynomial n e V (K i)) θ.den := by
    unfold combinedPoly
    simp_rw [rootPolynomial_linear]
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum]
  rw [he, eval_finsetSum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [eval_mul, hr i θ hθ t ht, mul_zero]

private lemma kernel_row_ne_zero {M : ℕ} {K : Matrix (Fin m) (Fin M) ℤ}
    (hK : Function.Injective K.transpose.mulVec) (i : Fin m) : K i ≠ 0 := by
  intro hz
  have he : K.transpose.mulVec (Pi.single i 1) = K.transpose.mulVec 0 := by
    ext j
    simp [Matrix.mulVec, dotProduct, Pi.single_apply, hz]
  have h := congrFun (hK he) i
  simp at h

theorem kernel_probe_matrix (s : ℕ) (hs : Odd s) (hs3 : 3 ≤ s) (idx : Fin r → ℕ)
    (hI : ∀ i ∈ oddIndicesUpTo s, Irrational (riemannZeta (i : ℂ)).re →
      i ∈ Finset.univ.image idx) :
    ∃ A : ℕ, 0 < A ∧ ∀ {n H L D u m : ℕ} {B : Finset ℕ},
      (∀ b ∈ B, 2 ≤ b) →
      (∀ b ∈ B, ∀ d, 2 ≤ d → d ∣ b → d ∈ B) →
      Even n → 0 < n → H ≤ L → 2*D + 2 ≤ (n+1)*s →
      (∀ P, Eliminates B idx P → (∃ b ∈ B, P b ≠ 0) → gridWindow B P n s H L (2*D)) →
      ∀ (e : Fin (u*(D+1)) ≃ Fin u × Fin (D+1)) {V : ℕ → Fin u → ℤ},
      QuotientColumns B idx V →
      ∀ K : Matrix (Fin m) (Fin (u*(D+1))) ℤ,
      Function.Injective K.transpose.mulVec →
      (∀ i, halfRoots B (rootPolynomial n e V (K i)) n L) →
      ∃ T : Matrix (Fin (H*s)) (Fin m) ℤ, Function.Injective T.mulVec ∧
        ∀ (j : Fin H) (a : Fin s) (i : Fin m),
          (T (windowRow j a) i : ℝ) = (A : ℝ) * (lcmUpTo (n+1) : ℝ)^s *
            realWindowTail B (rootPolynomial n e V (K i)) n s j a L := by
  obtain ⟨A, hA, hM⟩ := fullGrid_integer_matrix s hs hs3 _ hI
  refine ⟨A, hA, ?_⟩
  intro n H L D u m B hB hclosed hn hn0 hH hD hw e V hV K hK hr
  have hp (x : Fin (u*(D+1)) → ℤ) (hx : x ≠ 0)
      (hrx : halfRoots B (rootPolynomial n e V x) n L) :
      ∃ w : ProbeNumerators n s H, w.B = B ∧ w.Θ = fullOrbit ∧
        w.P = rootPolynomial n e V x ∧ w.bandRoots :=
    exists_gridProbe hB hclosed hn hH hD (hV.nonzero hn0 e hx)
      (fun b _ => rootPolynomial_degree hn0 e V x b)
      (fun b _ => rootPolynomial_even n e V x b) hrx
      (hw _ (hV.eliminates n e x) (hV.nonzero hn0 e hx))
  choose w hw using fun i => hp (K i) (kernel_row_ne_zero hK i) (hr i)
  have hB' (i : Fin m) : (w i).B = B := (hw i).1
  have hΘ (i : Fin m) : (w i).Θ = fullOrbit := (hw i).2.1
  have hP (i : Fin m) : (w i).P = rootPolynomial n e V (K i) := (hw i).2.2.1
  have hbase (i : Fin m) (b : ℕ) (hb : b ∈ (w i).B) : 2 ≤ b :=
    hB b (by rwa [← hB' i])
  have hint (i : Fin m) (b : ℕ) (_ : b ∈ (w i).B) :
      ∃ d : ℕ, ∃ c : ℕ → ℤ, (w i).P b =
        ∑ h ∈ Finset.range d, C (c h : ℚ) * basisE n (2*h) := by
    rw [hP]
    exact ⟨D+1, rootPolynomial_integral n e V (K i) b⟩
  have helim (i : Fin m) (k : ℕ) (hk : k ∈ Finset.univ.image idx) :
      ∑ b ∈ (w i).B, C (fullMultiplier k b : ℚ) * (w i).P b = 0 := by
    obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp hk
    rw [hB', hP]
    simpa only [fullMultiplier, Int.cast_sub, Int.cast_pow, Int.cast_natCast, Int.cast_one,
      Polynomial.smul_eq_C_mul] using hV.eliminates n e (K i) l
  have hcombo (v : Fin m → ℤ) (hv : v ≠ 0) :
      ∃ q : ProbeNumerators n s H, (∀ i, (w i).B = q.B) ∧ (∀ i, (w i).Θ = q.Θ) ∧
        ∀ b ∈ q.B, q.P b = ∑ i, C (v i : ℚ) * (w i).P b := by
    have hx : K.transpose.mulVec v ≠ 0 := fun h => hv (hK (by rwa [Matrix.mulVec_zero]))
    obtain ⟨q, hq, ht, hqp, _⟩ := hp (K.transpose.mulVec v) hx
      (halfRoots_combination e V K hr v)
    refine ⟨q, fun i => (hB' i).trans hq.symm, fun i => (hΘ i).trans ht.symm, ?_⟩
    intro b _
    simp only [hqp, hP, rootPolynomial_linear]
  obtain ⟨T, hT, hval⟩ := hM hn hn0 w (fun i b hb => lt_of_lt_of_le (by decide : 0 < 2)
    (hbase i b hb)) (fun i _ _ => congrFun (hΘ i) _) hint helim
    (fun i => (hw i).2.2.2) hcombo
  refine ⟨T, hT, ?_⟩
  intro j a i
  have h := hval j a i
  have hroot : halfRoots (w i).B (w i).P n L := by rw [hB', hP]; exact hr i
  rw [(w i).rowValue_tail (hΘ i) (hbase i) hn hs hroot j a.isLt, hB', hP] at h
  exact_mod_cast h

end OddZetaCount.FixedSpan
end

#print axioms OddZetaCount.FixedSpan.kernel_probe_matrix
