import OddZetaCount.RankAllocation
import OddZetaCount.HurwitzGrid

/-!
# Minimum support and rank loss for the actual elimination matrix

We work over the rationals on the active columns.  Every square minor on
distinct columns is nonzero by the real Descartes bound.  This removes the
minimum-support assumption of the allocation theorem.  For a polynomial
tuple killed by the elimination rows, the same matrix gives the loss in
terms of the polynomial span dimension.
-/

noncomputable section
set_option autoImplicit false

namespace OddZetaCount.RankAllocation

open Finset Polynomial

variable {r : ℕ}

/-- The row map of the full-grid Hurwitz elimination matrix. -/
def eliminationMap (A : Finset ℕ) (idx : Fin r → ℕ) :
    (Fin r → ℚ) →ₗ[ℚ] (A → ℚ) where
  toFun c m := ∑ i, c i * ((m.val : ℚ) ^ idx i - 1)
  map_add' c d := by
    ext m
    simp [add_mul, sum_add_distrib]
  map_smul' a c := by
    ext m
    simp [mul_sum, mul_assoc]

/-- Restricted row space, on the nonzero columns only. -/
def eliminationSpace (A : Finset ℕ) (idx : Fin r → ℕ) : Submodule ℚ (A → ℚ) :=
  LinearMap.range (eliminationMap A idx)

/-- The nonvanishing square minor over the reals detects every rational
coefficient vector, including when the active set is a proper subset. -/
lemma zero_columns_lt {A : Finset ℕ} (hpos : ∀ m ∈ A, 2 ≤ m)
    {idx : Fin r → ℕ} (hidx : StrictMono idx) (hexp : ∀ i, 0 < idx i)
    {c : Fin r → ℚ} (hc : c ≠ 0) :
    (univ.filter (fun m : A => eliminationMap A idx c m = 0)).card < r := by
  classical
  by_contra! hmany
  obtain ⟨T, hT, hcard⟩ := exists_subset_card_eq hmany
  let e : Fin r ≃ T := (Fintype.equivFinOfCardEq (by simpa using hcard)).symm
  let sc : Fin r → ℝ := fun j => ((e j).val.val : ℝ)
  have hgt : ∀ j, 1 < sc j := by
    intro j
    have hh := hpos (e j).val.val (e j).val.property
    change 1 < ((e j).val.val : ℝ)
    exact_mod_cast (show 1 < (e j).val.val from hh)
  have hinj : Function.Injective sc := by
    intro i j h
    unfold sc at h
    apply e.injective
    apply Subtype.ext
    apply Subtype.ext
    exact_mod_cast h
  let M := Matrix.of (fun i j : Fin r => sc j ^ idx i - 1)
  have hdet : M.det ≠ 0 := fullGrid_elimMatrix_det_ne_zero idx hexp hidx sc hgt hinj
  let cr : Fin r → ℝ := fun i => (c i : ℝ)
  have hcr : cr ≠ 0 := by
    intro heq
    apply hc
    ext i
    have h : (c i : ℝ) = 0 := congrFun heq i
    exact_mod_cast h
  have hz : M.transpose.mulVec cr = 0 := by
    ext j
    have h := (mem_filter.mp (hT (e j).property)).2
    change ∑ i, c i * ((((e j).val.val : ℕ) : ℚ) ^ idx i - 1) = 0 at h
    have hreal := congrArg (fun x : ℚ => (x : ℝ)) h
    push_cast at hreal
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, M, Matrix.of_apply,
      Pi.zero_apply, cr, sc]
    simpa [mul_comm] using hreal
  apply hdet
  rw [← Matrix.det_transpose]
  exact Matrix.exists_mulVec_eq_zero_iff.mp ⟨cr, hcr, hz⟩

/-- The minimum-distance inequality used for the sorted-support estimate. -/
theorem elimination_min_support {S A : Finset ℕ} (hAS : A ⊆ S)
    (hpos : ∀ m ∈ A, 2 ≤ m) {u : ℕ} (hr : r + u = S.card)
    {idx : Fin r → ℕ} (hidx : StrictMono idx) (hexp : ∀ i, 0 < idx i) :
    ∀ v ∈ eliminationSpace A idx, v ≠ 0 → u - (S \ A).card + 1 ≤
      (univ.filter (fun m : A => v m ≠ 0)).card := by
  classical
  rintro v ⟨c, rfl⟩ hne
  have hc : c ≠ 0 := by
    intro hz
    exact hne (by rw [hz, map_zero])
  have hlt := zero_columns_lt hpos hidx hexp hc
  have htotal := card_filter_add_card_filter_not (s := (univ : Finset A))
    (fun m : A => eliminationMap A idx c m = 0)
  rw [card_univ, Fintype.card_coe] at htotal
  change (univ.filter (fun m : A => eliminationMap A idx c m = 0)).card +
    (univ.filter (fun m : A => eliminationMap A idx c m ≠ 0)).card = A.card at htotal
  have hdiff := card_sdiff_add_card_eq_card hAS
  have hnon : 0 < (univ.filter (fun m : A => eliminationMap A idx c m ≠ 0)).card := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
    exact card_pos.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, hj⟩⟩
  omega

/-- Full rank after restriction to any subset of at least r columns. -/
theorem elimination_finrank {A : Finset ℕ} (hpos : ∀ m ∈ A, 2 ≤ m)
    {idx : Fin r → ℕ} (hidx : StrictMono idx) (hexp : ∀ i, 0 < idx i)
    (hr : r ≤ A.card) :
    Module.finrank ℚ (eliminationSpace A idx) = r := by
  classical
  have hinj : Function.Injective (eliminationMap A idx) := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro c hc
    by_contra hne
    have hlt := zero_columns_lt hpos hidx hexp hne
    simp [hc] at hlt
    omega
  rw [eliminationSpace, LinearMap.finrank_range_of_inj hinj, Module.finrank_pi,
    Fintype.card_fin]

/-- The raw tuple satisfies the elimination equations coefficientwise. -/
def Eliminates (S : Finset ℕ) (idx : Fin r → ℕ) (P : ℕ → ℚ[X]) : Prop :=
  ∀ i, ∑ m ∈ S, ((m : ℚ) ^ idx i - 1) • P m = 0

/-- Evaluation of a row on the active polynomials. -/
def polynomialMap (A : Finset ℕ) (P : ℕ → ℚ[X]) :
    (A → ℚ) →ₗ[ℚ] ℚ[X] where
  toFun v := ∑ m : A, v m • P m.val
  map_add' v w := by simp [add_smul, sum_add_distrib]
  map_smul' c v := by simp [smul_sum, mul_smul]

/-- The polynomial span dimension k of the original tuple. -/
def polynomialRank (S : Finset ℕ) (P : ℕ → ℚ[X]) :=
  Module.finrank ℚ (Submodule.span ℚ (P '' (S : Set ℕ)))

/-- Ignoring zero columns does not change the polynomial span. -/
lemma polynomial_range (S : Finset ℕ) (P : ℕ → ℚ[X]) :
    let A := S.filter (fun m => P m ≠ 0)
    LinearMap.range (polynomialMap A P) = Submodule.span ℚ (P '' (S : Set ℕ)) := by
  classical
  intro A
  apply le_antisymm
  · rintro _ ⟨v, rfl⟩
    exact Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨m.val, (mem_filter.mp m.property).1, rfl⟩)
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨m, hm, rfl⟩
    by_cases hz : P m = 0
    · rw [hz]
      exact zero_mem _
    let j : A := ⟨m, mem_filter.mpr ⟨hm, hz⟩⟩
    refine ⟨fun i => if i = j then 1 else 0, ?_⟩
    change ∑ i : A, (if i = j then (1 : ℚ) else 0) • P i.val = P m
    rw [sum_eq_single_of_mem j (mem_univ j)]
    · simp [j]
    · intro i _ hij
      simp [hij]

/-- Any row evaluates on A just as its zero extension does on S. -/
lemma polynomial_sum (S : Finset ℕ) (P : ℕ → ℚ[X]) (v : ℕ → ℚ) :
    let A := S.filter (fun m => P m ≠ 0)
    ∑ m : A, v m.val • P m.val = ∑ m ∈ S, v m • P m := by
  intro A
  calc
    _ = ∑ m ∈ A, v m • P m := sum_attach A (fun m => v m • P m)
    _ = _ := by
      apply sum_subset (filter_subset _ _)
      intro m hm hnot
      have hz : P m = 0 := by
        by_contra h
        exact hnot (mem_filter.mpr ⟨hm,h⟩)
      rw [hz, smul_zero]

lemma elim_le_kernel {S : Finset ℕ} {P : ℕ → ℚ[X]} {idx : Fin r → ℕ}
    (hEP : Eliminates S idx P) :
    let A := S.filter (fun m => P m ≠ 0)
    eliminationSpace A idx ≤ LinearMap.ker (polynomialMap A P) := by
  intro A
  rintro _ ⟨c, rfl⟩
  rw [LinearMap.mem_ker]
  change ∑ m : A, (∑ i, c i * ((m.val : ℚ) ^ idx i - 1)) • P m.val = 0
  simp only [sum_smul, mul_smul]
  rw [sum_comm]
  apply sum_eq_zero
  intro i _
  rw [← smul_sum, polynomial_sum S P (fun m => (m : ℚ) ^ idx i - 1), hEP i, smul_zero]

lemma cancelled_le_kernel (S : Finset ℕ) (P : ℕ → ℚ[X]) :
    let A := S.filter (fun m => P m ≠ 0)
    let J := S.filter (fun m => combinedPoly S P m ≠ 0)
    Submodule.span ℚ (row A '' (cancelled A J : Set A)) ≤
      LinearMap.ker (polynomialMap A P) := by
  intro A J
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨d, hd, rfl⟩
  have hnot : d.val ∉ J := (mem_filter.mp hd).2
  have hzero : combinedPoly S P d.val = 0 := by
    by_contra hne
    exact hnot (mem_filter.mpr ⟨(mem_filter.mp d.property).1, hne⟩)
  change ∑ m : A, (if d.val ∣ m.val then (1 : ℚ) else 0) • P m.val = 0
  rw [polynomial_sum S P (fun m => if d.val ∣ m then (1 : ℚ) else 0)]
  rw [← hzero, combinedPoly, sum_filter]
  refine sum_congr rfl fun m _ => ?_
  split <;> simp

/-- In the kernel of the polynomial map, the cancelled rows modulo E cost
at most the kernel dimension less the elimination dimension. -/
lemma quotient_rank_le {V : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    {E H K : Submodule ℚ V} (hE : E ≤ K) (hH : H ≤ K) :
    Module.finrank ℚ (H.map E.mkQ) + Module.finrank ℚ E ≤ Module.finrank ℚ K := by
  have hle := Submodule.finrank_mono (Submodule.map_mono (f := E.mkQ) hH)
  have h := LinearMap.finrank_range_add_finrank_ker (E.mkQ.domRestrict K)
  rw [LinearMap.range_domRestrict] at h
  have hker : (LinearMap.ker (E.mkQ.domRestrict K)).map K.subtype = E := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      change E.mkQ (K.subtype y) = 0 at hy
      have hz : K.subtype y ∈ LinearMap.ker E.mkQ := LinearMap.mem_ker.mpr hy
      rwa [Submodule.ker_mkQ] at hz
    · intro hx
      refine ⟨⟨x, hE hx⟩, ?_, rfl⟩
      change E.mkQ x = 0
      rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
      exact hx
  rw [← Submodule.finrank_map_subtype_eq K (LinearMap.ker (E.mkQ.domRestrict K)), hker] at h
  omega

/-- A nonzero eliminated tuple needs more than r surviving raw columns.
Truncating the index list also handles a putative active set smaller than r. -/
lemma active_card_gt {S : Finset ℕ} (hpos : ∀ m ∈ S, 2 ≤ m)
    {idx : Fin r → ℕ} (hidx : StrictMono idx) (hexp : ∀ i, 0 < idx i)
    {P : ℕ → ℚ[X]} (hEP : Eliminates S idx P) (hne : ∃ m ∈ S, P m ≠ 0) :
    r < (S.filter (fun m => P m ≠ 0)).card := by
  let A := S.filter (fun m => P m ≠ 0)
  have hposA : ∀ m ∈ A, 2 ≤ m := fun m hm => hpos m (mem_filter.mp hm).1
  let F := polynomialMap A P
  have hF : 0 < Module.finrank ℚ (LinearMap.range F) := by
    obtain ⟨m, hm, hn⟩ := hne
    have hmem : P m ∈ LinearMap.range F := by
      rw [show LinearMap.range F = _ from polynomial_range S P]
      exact Submodule.subset_span ⟨m, hm, rfl⟩
    let _ : Nontrivial (LinearMap.range F) :=
      ⟨⟨⟨P m, hmem⟩, 0, fun h => hn (congrArg Subtype.val h)⟩⟩
    exact Module.finrank_pos
  change r < A.card
  by_contra! hsmall
  let idx' : Fin A.card → ℕ := fun i => idx (Fin.castLE hsmall i)
  have hidx' : StrictMono idx' := hidx.comp (Fin.strictMono_castLE hsmall)
  have hexp' : ∀ i, 0 < idx' i := fun i => hexp (Fin.castLE hsmall i)
  have hEP' : Eliminates S idx' P := fun i => hEP (Fin.castLE hsmall i)
  have hsub : eliminationSpace A idx' ≤ LinearMap.ker F := elim_le_kernel hEP'
  have hle := Submodule.finrank_mono hsub
  rw [elimination_finrank hposA hidx' hexp' le_rfl] at hle
  have hdim := LinearMap.finrank_range_add_finrank_ker F
  rw [Module.finrank_pi, Fintype.card_coe] at hdim
  omega

/-- The exact b+h+k ≤ u rank loss for an actual nonzero polynomial tuple,
not an abstract subspace bound. -/
theorem combined_rank_le {S : Finset ℕ} (hpos : ∀ m ∈ S, 2 ≤ m)
    {idx : Fin r → ℕ} (hidx : StrictMono idx) (hexp : ∀ i, 0 < idx i)
    {P : ℕ → ℚ[X]} (hEP : Eliminates S idx P) (hne : ∃ m ∈ S, P m ≠ 0)
    {u : ℕ} (hr : r + u = S.card) :
    let A := S.filter (fun m => P m ≠ 0)
    let J := S.filter (fun m => combinedPoly S P m ≠ 0)
    (S \ A).card + cancelledRank A J (eliminationSpace A idx) + polynomialRank S P ≤ u := by
  intro A J
  have hposA : ∀ m ∈ A, 2 ≤ m := fun m hm => hpos m (mem_filter.mp hm).1
  have hsub : eliminationSpace A idx ≤ LinearMap.ker (polynomialMap A P) := elim_le_kernel hEP
  have hle := quotient_rank_le hsub (cancelled_le_kernel S P)
  have ha : r < A.card := active_card_gt hpos hidx hexp hEP hne
  rw [elimination_finrank hposA hidx hexp ha.le] at hle
  change cancelledRank A J (eliminationSpace A idx) + r ≤
    Module.finrank ℚ (LinearMap.ker (polynomialMap A P)) at hle
  have hdim := LinearMap.finrank_range_add_finrank_ker (polynomialMap A P)
  have hpr : LinearMap.range (polynomialMap A P) = Submodule.span ℚ (P '' (S : Set ℕ)) :=
    polynomial_range S P
  rw [hpr, Module.finrank_pi, Fintype.card_coe] at hdim
  have hb := card_sdiff_add_card_eq_card (show A ⊆ S from filter_subset _ _)
  unfold polynomialRank
  omega

/-- Full-grid rank inequality in the original weights. All matrix and
polynomial-rank inputs have been discharged. The remaining hypotheses are
the allocation estimates and the arithmetic slope inequality. -/
theorem cap_rank_loss_of_eliminates {primes : List ℕ} {c : ℚ} {B u : ℕ} {ε : ℝ}
    (hprimes : ∀ p ∈ primes, p.Prime) (hB : 0 < B) (hu : 0 < u) (hε : 0 ≤ ε)
    {idx : Fin r → ℕ} (hidx : StrictMono idx) (hexp : ∀ i, 0 < idx i) :
    let S := capScales primes c B
    let w := fun m : ℕ => (Nat.totient m : ℝ) / B
    let Z := ∑ m ∈ S, (Nat.totient m : ℝ)
    let D := Z / (B * (u : ℝ))
    r + u = S.card →
    (c : ℝ) ≤ D →
    (∀ q : ℕ, 2 ≤ q → ∃ a, Allocation S w a D ε q) →
    ∀ P : ℕ → ℚ[X], Eliminates S idx P → (∃ m ∈ S, P m ≠ 0) →
      let J := S.filter (fun m => combinedPoly S P m ≠ 0)
      Z - ∑ d ∈ J, (Nat.totient d : ℝ) ≤
        Z / u * ((u : ℝ) - polynomialRank S P + 1) + B * ε := by
  intro S w Z D hr hc hprice P hEP hne J
  let A := S.filter (fun m => P m ≠ 0)
  let E := eliminationSpace A idx
  have hAS : A ⊆ S := filter_subset _ _
  have hpos : ∀ m ∈ S, 2 ≤ m :=
    fun _ hm => (mem_Icc.mp (mem_filter.mp hm).1).1
  have hmin := elimination_min_support hAS (fun m hm => hpos m (hAS hm)) hr hidx hexp
  have hloss := cap_rank_loss (c := c) hprimes hB hu hε hc hprice P E hmin
  have hrank : (S \ A).card + cancelledRank A J E + polynomialRank S P ≤ u :=
    combined_rank_le hpos hidx hexp hEP hne hr
  have hscalar : ((S \ A).card : ℝ) + cancelledRank A J E + polynomialRank S P ≤ (u : ℝ) := by
    exact_mod_cast hrank
  have hfac : 0 ≤ Z / u := by
    dsimp [Z]
    positivity
  have hle : ((S \ A).card : ℝ) + cancelledRank A J E + 1 ≤
      (u : ℝ) - polynomialRank S P + 1 := by linarith
  exact hloss.trans (add_le_add (mul_le_mul_of_nonneg_left hle hfac) le_rfl)

end OddZetaCount.RankAllocation
