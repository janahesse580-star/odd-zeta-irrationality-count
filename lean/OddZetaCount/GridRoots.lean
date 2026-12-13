import OddZetaCount.GridPhases

/-!
# Shared Casoratian roots from the one-sided integer equations

Only the nonnegative half of the root band is imposed on the combined
polynomials. Reflection supplies the other half. Each surviving phase
then supplies a distinct starting point for each run of k+1 roots.
-/

noncomputable section
set_option autoImplicit false
namespace OddZetaCount.FixedSpan
open Polynomial

variable {B : Finset ℕ} {P : ℕ → ℚ[X]} {n s H L k D : ℕ}

def halfRoots (B : Finset ℕ) (P : ℕ → ℚ[X]) (n L : ℕ) : Prop :=
  ∀ θ ∈ B.biUnion fullOrbit, ∀ t ∈ Finset.range (L+n/2),
    (combinedPoly B P θ.den).eval ((t : ℚ) + θ) = 0

lemma halfRoots.band (hr : halfRoots B P n L) (hB : ∀ b ∈ B, 2 ≤ b)
    (hn : Even n) (heven : ∀ b ∈ B, (P b).comp (-X) = P b)
    (θ : ℚ) (hθ : θ ∈ B.biUnion fullOrbit) (z : ℤ) (hz₀ : -(n : ℤ)-L ≤ z) (hz₁ : z < L) :
    (aggregatePoly B fullOrbit P θ).eval ((z : ℚ) + θ + (n : ℚ)/2) = 0 := by
  obtain ⟨b, hb, ht⟩ := Finset.mem_biUnion.mp hθ
  obtain ⟨h₀, h₁⟩ := fullOrbit_range ht
  rw [aggregatePoly_fullOrbit hB P h₀ h₁]
  obtain ⟨u, hu⟩ := hn
  have hu' : n / 2 = u := by omega
  have huq : (n : ℚ) / 2 = (u : ℚ) := by rw [hu, Nat.cast_add]; ring
  rw [huq]
  by_cases h : 0 ≤ z + (u : ℤ)
  · let t := (z + (u : ℤ)).toNat
    have ht₁ : t ∈ Finset.range (L+n/2) := Finset.mem_range.mpr (by unfold t; omega)
    have ht₂ : (t : ℚ) = (z : ℚ) + u := by exact_mod_cast Int.toNat_of_nonneg h
    rw [show (z : ℚ) + θ + u = (t : ℚ) + θ by rw [ht₂]; ring]
    exact hr θ (Finset.mem_biUnion.mpr ⟨b, hb, ht⟩) t ht₁
  · let t := (-z - (u : ℤ) - 1).toNat
    have ht₁ : t ∈ Finset.range (L+n/2) := Finset.mem_range.mpr (by unfold t; omega)
    have ht₂ : (t : ℚ) = -(z : ℚ) - u - 1 := by
      exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ -z - (u : ℤ) - 1 by omega)
    have hp : (combinedPoly B P θ.den).comp (-X) = combinedPoly B P θ.den := by
      unfold combinedPoly
      rw [Polynomial.sum_comp]
      exact Finset.sum_congr rfl fun b hb => heven b (Finset.mem_filter.mp hb).1
    have hq (x : ℚ) : (combinedPoly B P θ.den).eval (-x) =
        (combinedPoly B P θ.den).eval x := by simpa using congrArg (eval x) hp
    have hden : (1-θ).den = θ.den := by simp
    have he := hr (1-θ) (Finset.mem_biUnion.mpr ⟨b, hb, fullOrbit_symm ht⟩) t ht₁
    rw [hden] at he
    rw [show (z : ℚ) + θ + u = -((t : ℚ) + (1-θ)) by rw [ht₂]; ring, hq, he]

def rootStarts (B : Finset ℕ) (P : ℕ → ℚ[X]) (n L k : ℕ) : Finset ℚ :=
  ((activePhases B P) ×ˢ (Finset.Ico (-(n : ℤ)-L) ((L : ℤ)-k))).image
    (fun v : ℚ × ℤ => (v.2 : ℚ) + v.1 + (n : ℚ)/2)

private lemma active_range {θ : ℚ} (h : θ ∈ activePhases B P) : 0 < θ ∧ θ < 1 := by
  obtain ⟨_, _, ht⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp h).1
  exact fullOrbit_range ht

theorem rootStarts_card (B : Finset ℕ) (P : ℕ → ℚ[X]) (n L k : ℕ) :
    (rootStarts B P n L k).card = (activePhases B P).card * (n+2*L-k) := by
  unfold rootStarts
  rw [Finset.card_image_of_injOn]
  · rw [Finset.card_product, Int.card_Ico]
    congr 1
    omega
  · rintro ⟨θ, z⟩ hx ⟨θ', z'⟩ hy he
    obtain ⟨h₀, h₁⟩ := active_range (Finset.mem_product.mp hx).1
    obtain ⟨h₀', h₁'⟩ := active_range (Finset.mem_product.mp hy).1
    dsimp only at he
    have hz : z = z' := by
      rcases lt_trichotomy z z' with h | h | h
      · have hl : (z : ℚ)+1 ≤ z' := by exact_mod_cast (show z+1 ≤ z' by omega)
        linarith
      · exact h
      · have hl : (z' : ℚ)+1 ≤ z := by exact_mod_cast (show z'+1 ≤ z by omega)
        linarith
    exact Prod.ext (show θ = θ' by rw [hz] at he; linarith) hz

lemma rootStarts_common (hr : halfRoots B P n L) (hB : ∀ b ∈ B, 2 ≤ b)
    (hn : Even n) (heven : ∀ b ∈ B, (P b).comp (-X) = P b)
    (S : Fin k → ℚ[X])
    (hspan : ∀ b ∈ B, ∃ c : Fin k → ℚ, P b = ∑ i, C (c i) * S i) :
    ∀ x ∈ rootStarts B P n L k, ∃ c : Fin k → ℚ, c ≠ 0 ∧ ∀ r : Fin (k+1),
      (∑ i, C (c i) * S i).eval (x + (r.val : ℚ)) = 0 := by
  intro x hx
  obtain ⟨⟨θ, z⟩, hmem, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨ht, hz⟩ := Finset.mem_product.mp hmem
  obtain ⟨ht₀, ht₁⟩ := Finset.mem_filter.mp ht
  obtain ⟨hz₀, hz₁⟩ := Finset.mem_Ico.mp hz
  let T := B.filter (fun b => θ ∈ fullOrbit b)
  have hsp (b : T) : ∃ c : Fin k → ℚ, P b = ∑ i, C (c i) * S i :=
    hspan _ (Finset.mem_filter.mp b.property).1
  choose c hc using hsp
  let v (i : Fin k) := ∑ b : T, c b i
  have hv : aggregatePoly B fullOrbit P θ = ∑ i, C (v i) * S i := by
    change ∑ b ∈ T, P b = _
    rw [← Finset.sum_attach T]
    simp_rw [hc]
    rw [Finset.sum_comm]
    unfold v
    simp only [map_sum, Finset.sum_mul]
    rfl
  refine ⟨v, ?_, ?_⟩
  · intro he
    apply ht₁
    rw [hv, he]
    simp
  · intro r
    rw [← hv]
    have hrk := r.isLt
    have he : (z : ℚ) + θ + (n : ℚ)/2 + (r.val : ℚ) =
        (((z+(r.val : ℤ) : ℤ) : ℚ) + θ + (n : ℚ)/2) := by push_cast; ring
    rw [he]
    exact hr.band hB hn heven θ ht₀ _ (by omega) (by omega)

end OddZetaCount.FixedSpan

#print axioms OddZetaCount.FixedSpan.halfRoots.band
#print axioms OddZetaCount.FixedSpan.rootStarts_card
#print axioms OddZetaCount.FixedSpan.rootStarts_common
