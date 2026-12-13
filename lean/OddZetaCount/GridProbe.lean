import OddZetaCount.GridRoots
import OddZetaCount.EliminationRank

/-!
# Construction of the probe from a polynomial tuple

Use the span rank from the elimination proof itself. Neither a span
basis, a nonzero reduced orbit nor a Casoratian root set is additional
input to this construction.
-/

noncomputable section
set_option autoImplicit false
namespace OddZetaCount.FixedSpan
open Polynomial RankAllocation

variable {B : Finset ℕ} {P : ℕ → ℚ[X]} {n s H L k D r u : ℕ}

lemma windowRow_val (j : Fin H) (a : Fin s) :
    (windowRow j a).val = j.val*s + a.val := by
  simp [windowRow, finProdFinEquiv, Nat.mul_comm, Nat.add_comm]

theorem tuple_rank_le (hB : ∀ b ∈ B, 2 ≤ b)
    {idx : Fin r → ℕ} (hidx : StrictMono idx) (hexp : ∀ i, 0 < idx i)
    (helim : Eliminates B idx P) (hne : ∃ b ∈ B, P b ≠ 0) (hr : r+u = B.card) :
    polynomialRank B P ≤ u := by
  have h := combined_rank_le hB hidx hexp helim hne hr
  exact (Nat.le_add_left _ _).trans h

private lemma tupleBasis (hd : ∀ b ∈ B, (P b).natDegree ≤ D) :
    ∃ S : Fin (polynomialRank B P) → ℚ[X], LinearIndependent ℚ S ∧
      (∀ i, (S i).natDegree ≤ D) ∧
      ∀ b ∈ B, ∃ c : Fin (polynomialRank B P) → ℚ, P b = ∑ i, C (c i) * S i := by
  let V := Submodule.span ℚ (P '' (B : Set ℕ))
  letI : Module.Finite ℚ V := Module.Finite.span_of_finite ℚ (B.finite_toSet.image P)
  let e := Module.finBasis ℚ V
  have hdeg (p : ℚ[X]) (hp : p ∈ V) : p.natDegree ≤ D := by
    induction hp using Submodule.span_induction with
    | mem p hp =>
      obtain ⟨b, hb, rfl⟩ := hp
      exact hd b hb
    | zero => simp
    | add p q _ _ h₁ h₂ => exact (natDegree_add_le _ _).trans (max_le h₁ h₂)
    | smul a p _ h => exact (natDegree_smul_le _ _).trans h
  refine ⟨fun i => (e i : ℚ[X]), e.linearIndependent.map' V.subtype (Submodule.ker_subtype _),
    fun i => hdeg _ (e i).property, ?_⟩
  intro b hb
  let p : V := ⟨P b, Submodule.subset_span ⟨b, hb, rfl⟩⟩
  refine ⟨fun i => e.repr p i, ?_⟩
  have h := congrArg V.subtype (e.sum_repr p)
  rw [map_sum] at h
  simp only [map_smul, Polynomial.smul_eq_C_mul] at h
  exact h.symm

/-- The scalar budget required by the Casoratian step. -/
def gridWindow (B : Finset ℕ) (P : ℕ → ℚ[X]) (n s H L D : ℕ) : Prop :=
  let k := polynomialRank B P
  let Z := ∑ d ∈ B, Nat.totient d
  let W := ∑ d ∈ B.filter (fun d => combinedPoly B P d ≠ 0), Nat.totient d
  k*D - W*(n+2*L-k) + k*(2*s + 2*Z) ≤ 2*s*(H-k)

theorem exists_gridProbe (hB : ∀ b ∈ B, 2 ≤ b)
    (hclosed : ∀ b ∈ B, ∀ d, 2 ≤ d → d ∣ b → d ∈ B)
    (hn : Even n) (hH : H ≤ L) (hD : D + 2 ≤ (n+1)*s)
    (hne : ∃ b ∈ B, P b ≠ 0) (hd : ∀ b ∈ B, (P b).natDegree ≤ D)
    (heven : ∀ b ∈ B, (P b).comp (-X) = P b)
    (hr : halfRoots B P n L) (hw : gridWindow B P n s H L D) :
    ∃ w : ProbeNumerators n s H, w.B = B ∧ w.Θ = fullOrbit ∧ w.P = P ∧ w.bandRoots := by
  obtain ⟨S, hS, hdeg, hspan⟩ := tupleBasis hd
  obtain ⟨θ₀, ht⟩ := activePhases_nonempty hB hclosed hne
  obtain ⟨ht, ha⟩ := Finset.mem_filter.mp ht
  let w : ProbeNumerators n s H := {
    B := B
    Θ := fullOrbit
    P := P
    D := D
    k := polynomialRank B P
    S := S
    R := rootStarts B P n L (polynomialRank B P)
    θ₀ := θ₀
    range := fun _ _ _ ht => fullOrbit_range ht
    sym := fun _ _ _ ht => fullOrbit_symm ht
    degree := hd
    evenP := heven
    lin := hS
    basisDegree := hdeg
    span := hspan
    roots := rootStarts_common hr hB hn heven S hspan
    mem := ht
    active := ha
    summable := hD
    window := by
      rw [rootStarts_card, activePhases_card hB hclosed, fullPhases_card hB hclosed]
      exact hw }
  refine ⟨w, rfl, rfl, rfl, ?_⟩
  intro θ hθ z h₀ h₁
  exact hr.band hB hn heven θ hθ z (by omega) (by omega)

end OddZetaCount.FixedSpan

#print axioms OddZetaCount.FixedSpan.windowRow_val
#print axioms OddZetaCount.FixedSpan.tuple_rank_le
#print axioms OddZetaCount.FixedSpan.exists_gridProbe
