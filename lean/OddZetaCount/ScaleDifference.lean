import OddZetaCount.Round50

/-!
# A uniform bound for the scales added between two cutoffs

Take W to be the least multiple of the mask period strictly larger than
B - T. Two scales congruent modulo W have the same mask. If both passed
the cap at B, the smaller would already pass at T. Reduction modulo W
therefore injects the difference into an interval of length W.
-/

noncomputable section
set_option autoImplicit false

namespace OddZetaCount.Round50

open Finset

private lemma maskFactor_modEq {ps : List ℕ} {m n W : ℕ}
    (hW : (∏ p ∈ ps.toFinset, p) ∣ W) (he : Nat.ModEq W m n) :
    maskFactor ps m = maskFactor ps n := by
  have h : ps.toFinset.filter (fun p => p ∣ m) = ps.toFinset.filter (fun p => p ∣ n) := by
    ext p
    simp only [mem_filter]
    exact and_congr_right (fun hp => he.dvd_iff ((dvd_prod_of_mem _ hp).trans hW))
  unfold maskFactor
  rw [h]

private lemma earlier_cap {ps : List ℕ} {c : ℚ} (hc : 0 ≤ c)
    {B T m n W : ℕ} (hTB : T ≤ B) (hW : (∏ p ∈ ps.toFinset, p) ∣ W)
    (hgap : B - T < W) (hm : 2 ≤ m) (hn : n ∈ capScales ps c B)
    (he : Nat.ModEq W m n) (hlt : m < n) : m ∈ capScales ps c T := by
  have hstep := he.add_le_of_lt hlt
  simp only [capScales, mem_filter, mem_Icc] at hn ⊢
  have hmT : m ≤ T := by omega
  refine ⟨⟨hm, hmT⟩, ?_⟩
  rw [maskFactor_modEq hW he]
  rcases le_total (maskFactor ps n) c with h | h
  · exact (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg m)).trans
      (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left (by exact_mod_cast hmT) hc)
  · have hd : (m : ℚ) + B ≤ (n : ℚ) + T := by
      exact_mod_cast (show m + B ≤ n + T by omega)
    have hdiff : (0 : ℚ) ≤ (B : ℚ) - T := sub_nonneg.mpr (by exact_mod_cast hTB)
    have h₁ := mul_le_mul_of_nonneg_right hd (hc.trans h)
    have h₂ := mul_le_mul_of_nonneg_right h hdiff
    linarith [hn.2]

/-- A finite cap adds at most B - T scales, up to one mask period. -/
theorem capScales_sdiff_card_le (ps : List ℕ) (c : ℚ) (hc : 0 ≤ c)
    (hp : ∀ p ∈ ps, 0 < p) (B T : ℕ) (hTB : T ≤ B) :
    (capScales ps c B \ capScales ps c T).card ≤ B - T + ∏ p ∈ ps.toFinset, p := by
  let R := ∏ p ∈ ps.toFinset, p
  let W := R * ((B - T) / R + 1)
  have hR : 0 < R := prod_pos (fun p h => hp p (List.mem_toFinset.mp h))
  have hW : R ∣ W := dvd_mul_right _ _
  have hb : B - T < W ∧ W ≤ B - T + R := by
    unfold W
    rw [mul_add, mul_one]
    have := Nat.div_add_mod (B - T) R
    have := Nat.mod_lt (B - T) hR
    omega
  let D := capScales ps c B \ capScales ps c T
  have hsep {m n : ℕ} (hm : m ∈ D) (hn : n ∈ D) (he : Nat.ModEq W m n) : n ≤ m := by
    by_contra! hlt
    obtain ⟨hmB, hmT⟩ := mem_sdiff.mp hm
    exact hmT (earlier_cap hc hTB hW hb.1 (mem_Icc.mp (mem_filter.mp hmB).1).1
      (mem_sdiff.mp hn).1 he hlt)
  have hinj : D.card ≤ (range W).card := by
    refine card_le_card_of_injOn (fun m => m % W) ?_ ?_
    · intro m _
      exact mem_range.mpr (Nat.mod_lt m (by omega))
    · intro m hm n hn he
      exact le_antisymm (hsep hn hm he.symm) (hsep hm hn he)
  rw [card_range] at hinj
  exact hinj.trans hb.2

/-- An absolute additive error for differences of the eight-prime caps. -/
theorem capScales8_sdiff_card_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ B T : ℕ, T ≤ B →
      ((capScales capPrimes8 capVal8 B \ capScales capPrimes8 capVal8 T).card : ℝ) ≤
        (B : ℝ) - T + C := by
  refine ⟨((∏ p ∈ capPrimes8.toFinset, p : ℕ) : ℝ), Nat.cast_nonneg _, ?_⟩
  intro B T hTB
  rw [← Nat.cast_sub hTB, ← Nat.cast_add]
  exact Nat.cast_le.mpr (capScales_sdiff_card_le capPrimes8 capVal8
    (by norm_num [capVal8]) (by decide) B T hTB)

end OddZetaCount.Round50
