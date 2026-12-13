import OddZetaCount.WindowMatrix
import OddZetaCount.FullGridRank

/-!
# Actual reduced phases of the divisor-closed full grids

A reduced phase occurs once for each multiple of its denominator.
Consequently its aggregate is precisely the combined polynomial from
the rank argument. Counting the surviving phases is a totient sum.
-/

noncomputable section
set_option autoImplicit false
namespace OddZetaCount.FixedSpan
open Polynomial

variable {b d n s H : ℕ} {θ : ℚ} {B : Finset ℕ}

lemma fullOrbit_range (hθ : θ ∈ fullOrbit b) : 0 < θ ∧ θ < 1 := by
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hθ
  obtain ⟨hi, hib⟩ := Finset.mem_Ico.mp hi
  have hb : 0 < b := by omega
  exact ⟨by positivity, (div_lt_one (by positivity : (0 : ℚ) < b)).mpr (by exact_mod_cast hib)⟩

lemma fullOrbit_symm (hθ : θ ∈ fullOrbit b) : 1-θ ∈ fullOrbit b := by
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hθ
  obtain ⟨hi, hib⟩ := Finset.mem_Ico.mp hi
  refine Finset.mem_image.mpr ⟨b-i, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
  have hb : 0 < b := by omega
  rw [Nat.cast_sub hib.le, sub_div, div_self (by positivity : (b : ℚ) ≠ 0)]

private lemma phase_num (h₀ : 0 < θ) (h₁ : θ < 1) :
    0 < θ.num.natAbs ∧ θ.num.natAbs < θ.den ∧
      (θ.num.natAbs : ℚ) / θ.den = θ := by
  have hd : (0 : ℚ) < θ.den := by exact_mod_cast θ.pos
  have hn : (0 : ℚ) < θ.num := by
    rw [← θ.num_div_den, lt_div_iff₀ hd, zero_mul] at h₀
    exact h₀
  have hni : 0 < θ.num := by exact_mod_cast hn
  have hcast : (θ.num.natAbs : ℚ) = θ.num := by rw [← Int.cast_natCast, Int.natAbs_of_nonneg hni.le]
  have hv : (θ.num.natAbs : ℚ) / θ.den = θ := by rw [hcast, θ.num_div_den]
  have hlt : (θ.num.natAbs : ℚ) < θ.den := (div_lt_one hd).mp (hv.trans_lt h₁)
  exact ⟨Int.natAbs_pos.mpr hni.ne', by exact_mod_cast hlt, hv⟩

lemma fullOrbit_iff (hb : 0 < b) :
    θ ∈ fullOrbit b ↔ 0 < θ ∧ θ < 1 ∧ θ.den ∣ b := by
  constructor
  · intro hθ
    refine ⟨(fullOrbit_range hθ).1, (fullOrbit_range hθ).2, ?_⟩
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hθ
    have h := Rat.den_dvd (i : ℤ) (b : ℤ)
    rw [Rat.divInt_eq_div, Int.cast_natCast, Int.cast_natCast] at h
    exact_mod_cast h
  · rintro ⟨h₀, h₁, k, rfl⟩
    obtain ⟨hn, hlt, he⟩ := phase_num h₀ h₁
    have hk : 0 < k := Nat.pos_of_ne_zero (by intro h; simp [h] at hb)
    refine Finset.mem_image.mpr ⟨θ.num.natAbs*k,
      Finset.mem_Ico.mpr ⟨Nat.mul_pos hn hk, Nat.mul_lt_mul_of_pos_right hlt hk⟩, ?_⟩
    rw [Nat.cast_mul, Nat.cast_mul, mul_div_mul_right _ _ (by positivity : (k : ℚ) ≠ 0), he]

lemma aggregatePoly_fullOrbit (hB : ∀ b ∈ B, 2 ≤ b)
    (P : ℕ → ℚ[X]) (h₀ : 0 < θ) (h₁ : θ < 1) :
    aggregatePoly B fullOrbit P θ = combinedPoly B P θ.den := by
  unfold aggregatePoly combinedPoly
  refine Finset.sum_congr (Finset.filter_congr fun b hb => ?_) fun _ _ => rfl
  rw [fullOrbit_iff (show 0 < b by have := hB b hb; omega)]
  simp only [h₀, h₁, true_and]

def primitiveOrbit (d : ℕ) : Finset ℚ :=
  ((Finset.range d).filter (Nat.Coprime d)).image fun i : ℕ => (i : ℚ) / d

lemma primitiveOrbit_card (hd : 2 ≤ d) : (primitiveOrbit d).card = Nat.totient d := by
  unfold primitiveOrbit
  rw [Finset.card_image_of_injective]
  · exact (Nat.totient_eq_card_coprime d).symm
  · intro i j he
    have hd' : (d : ℚ) ≠ 0 := by positivity
    exact Nat.cast_injective (R := ℚ) ((div_left_inj' hd').mp he)

lemma primitiveOrbit_iff (hd : 2 ≤ d) :
    θ ∈ primitiveOrbit d ↔ 0 < θ ∧ θ < 1 ∧ θ.den = d := by
  constructor
  · intro hθ
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hθ
    obtain ⟨hi, hcop⟩ := Finset.mem_filter.mp hi
    have hi₀ : 0 < i := by
      by_contra! hz
      have hz' : i = 0 := by omega
      simp [hz'] at hcop
      omega
    have hg : (i : ℚ)/d ∈ fullOrbit d :=
      Finset.mem_image.mpr ⟨i, Finset.mem_Ico.mpr ⟨hi₀, Finset.mem_range.mp hi⟩, rfl⟩
    refine ⟨(fullOrbit_range hg).1, (fullOrbit_range hg).2, ?_⟩
    have hcp : Nat.Coprime (i : ℤ).natAbs (d : ℤ).natAbs := by simpa using hcop.symm
    simpa using Rat.den_div_eq_of_coprime (show (0 : ℤ) < d by omega) hcp
  · rintro ⟨h₀, h₁, rfl⟩
    obtain ⟨_, hlt, he⟩ := phase_num h₀ h₁
    exact Finset.mem_image.mpr ⟨θ.num.natAbs,
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, θ.reduced.symm⟩, he⟩

lemma orbit_den_mem (hclosed : ∀ b ∈ B, ∀ d, 2 ≤ d → d ∣ b → d ∈ B)
    (hθ : θ ∈ B.biUnion fullOrbit) : θ.den ∈ B := by
  obtain ⟨b, hb, ht⟩ := Finset.mem_biUnion.mp hθ
  obtain ⟨h₀, h₁⟩ := fullOrbit_range ht
  have hb₀ : 0 < b := by
    obtain ⟨i, hi, _⟩ := Finset.mem_image.mp ht
    exact Nat.zero_lt_of_lt (Finset.mem_Ico.mp hi).2
  obtain ⟨hpos, hlt, _⟩ := phase_num h₀ h₁
  exact hclosed b hb θ.den (by omega) ((fullOrbit_iff hb₀).mp ht).2.2

lemma phases_filter_card (hB : ∀ b ∈ B, 2 ≤ b)
    (hclosed : ∀ b ∈ B, ∀ d, 2 ≤ d → d ∣ b → d ∈ B)
    (p : ℕ → Prop) [DecidablePred p] :
    ((B.biUnion fullOrbit).filter (fun θ => p θ.den)).card =
      ∑ d ∈ B.filter p, Nat.totient d := by
  have hset : (B.biUnion fullOrbit).filter (fun θ => p θ.den) =
      (B.filter p).biUnion primitiveOrbit := by
    ext θ
    constructor
    · intro hθ
      obtain ⟨hθ, hp⟩ := Finset.mem_filter.mp hθ
      have hd := orbit_den_mem hclosed hθ
      obtain ⟨b, _, ht⟩ := Finset.mem_biUnion.mp hθ
      exact Finset.mem_biUnion.mpr ⟨θ.den, Finset.mem_filter.mpr ⟨hd, hp⟩,
        (primitiveOrbit_iff (hB _ hd)).mpr ⟨(fullOrbit_range ht).1, (fullOrbit_range ht).2, rfl⟩⟩
    · intro hθ
      obtain ⟨d, hd, ht⟩ := Finset.mem_biUnion.mp hθ
      obtain ⟨hd, hp⟩ := Finset.mem_filter.mp hd
      have hd₂ := hB d hd
      obtain ⟨h₀, h₁, he⟩ := (primitiveOrbit_iff hd₂).mp ht
      refine Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨d, hd, ?_⟩, he.symm ▸ hp⟩
      exact (fullOrbit_iff (by omega : 0 < d)).mpr ⟨h₀, h₁, he.dvd⟩
  rw [hset, Finset.card_biUnion]
  · exact Finset.sum_congr rfl fun d hd => primitiveOrbit_card (hB d (Finset.mem_filter.mp hd).1)
  · intro d hd e he hde
    refine Finset.disjoint_left.mpr fun θ hθ hθ' => hde ?_
    have h₁ := (primitiveOrbit_iff (hB d (Finset.mem_filter.mp hd).1)).mp hθ
    have h₂ := (primitiveOrbit_iff (hB e (Finset.mem_filter.mp he).1)).mp hθ'
    exact h₁.2.2.symm.trans h₂.2.2

theorem fullPhases_card (hB : ∀ b ∈ B, 2 ≤ b)
    (hclosed : ∀ b ∈ B, ∀ d, 2 ≤ d → d ∣ b → d ∈ B) :
    (B.biUnion fullOrbit).card = ∑ d ∈ B, Nat.totient d := by
  simpa using phases_filter_card hB hclosed (fun _ => True)

def activePhases (B : Finset ℕ) (P : ℕ → ℚ[X]) : Finset ℚ :=
  (B.biUnion fullOrbit).filter (fun θ => aggregatePoly B fullOrbit P θ ≠ 0)

theorem activePhases_card (hB : ∀ b ∈ B, 2 ≤ b)
    (hclosed : ∀ b ∈ B, ∀ d, 2 ≤ d → d ∣ b → d ∈ B) (P : ℕ → ℚ[X]) :
    (activePhases B P).card =
      ∑ d ∈ B.filter (fun d => combinedPoly B P d ≠ 0), Nat.totient d := by
  rw [← phases_filter_card hB hclosed (fun d => combinedPoly B P d ≠ 0)]
  unfold activePhases
  congr 1
  refine Finset.filter_congr (fun θ hθ => ?_)
  obtain ⟨_, _, ht⟩ := Finset.mem_biUnion.mp hθ
  rw [aggregatePoly_fullOrbit hB P (fullOrbit_range ht).1 (fullOrbit_range ht).2]

theorem activePhases_nonempty (hB : ∀ b ∈ B, 2 ≤ b)
    (hclosed : ∀ b ∈ B, ∀ d, 2 ≤ d → d ∣ b → d ∈ B)
    {P : ℕ → ℚ[X]} (hne : ∃ b ∈ B, P b ≠ 0) :
    (activePhases B P).Nonempty := by
  obtain ⟨d, hd, hp⟩ := combinedPoly_ne_zero_of_ne_zero
    (fun b hb => lt_of_lt_of_le (by decide : 0 < 2) (hB b hb)) P hne
  rw [← Finset.card_pos, activePhases_card hB hclosed]
  refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨d, Finset.mem_filter.mpr ⟨hd, hp⟩, ?_⟩
  exact Nat.totient_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) (hB d hd))

end OddZetaCount.FixedSpan

#print axioms OddZetaCount.FixedSpan.fullPhases_card
#print axioms OddZetaCount.FixedSpan.activePhases_card
#print axioms OddZetaCount.FixedSpan.activePhases_nonempty
