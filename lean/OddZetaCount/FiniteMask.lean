import OddZetaCount.FullGridRank
import OddZetaCount.WeightedMask

/-!
# Power moments of finite approximations on a weighted cap

The cap is determined by a list of primes ps. A larger finite set Q
determines the approximation to the totient. Partitioning by the mask
on Q fixes both factors, but only the restriction of that mask to ps
enters the cutoff.
-/

noncomputable section
set_option autoImplicit false

namespace OddZetaCount.Round50

open Filter Finset
open scoped Topology

/-- Deleting 1 changes the unnormalized moment by at most 1. -/
private lemma mask_from_two {Q M : Finset ℕ} (hM : M ⊆ Q)
    (hQ : ∀ p ∈ Q, Nat.Prime p) {t : ℝ} (ht : 0 ≤ t) {k : ℕ} (hk : k ≤ 2) :
    Tendsto (fun B : ℕ =>
      (∑ m ∈ (Icc 2 ⌊t * B⌋₊).filter (fun m => ∀ p ∈ Q, p ∣ m ↔ p ∈ M), (m : ℝ) ^ k) /
        (B : ℝ) ^ (k + 1))
      atTop (𝓝 (t ^ (k + 1) / ((k : ℝ) + 1) * (∏ p ∈ M, 1 / (p : ℝ)) *
        ∏ p ∈ Q \ M, (1 - 1 / (p : ℝ)))) := by
  let S (B : ℕ) := (Icc 1 ⌊t * B⌋₊).filter (fun m => ∀ p ∈ Q, p ∣ m ↔ p ∈ M)
  have herr : Tendsto (fun B : ℕ => (if 1 ∈ S B then (1 : ℝ) else 0) / (B : ℝ) ^ (k + 1))
      atTop (𝓝 0) := by
    have hu : Tendsto (fun B : ℕ => (1 : ℝ) / (B : ℝ) ^ (k + 1)) atTop (𝓝 0) := by
      simpa only [div_pow, one_pow, zero_pow (Nat.succ_ne_zero k)] using
        (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).pow (k + 1)
    refine squeeze_zero (fun B => ?_) (fun B => ?_) hu
    · split_ifs <;> positivity
    · exact div_le_div_of_nonneg_right (by split_ifs <;> norm_num) (by positivity)
  have h := (mask_multiples_pow_div_tendsto hM hQ ht hk).sub herr
  rw [sub_zero] at h
  refine h.congr (fun B => ?_)
  have he : (Icc 2 ⌊t * B⌋₊).filter (fun m => ∀ p ∈ Q, p ∣ m ↔ p ∈ M) = (S B).erase 1 := by
    ext m
    simp only [S, mem_erase, mem_filter, mem_Icc]
    constructor
    · rintro ⟨⟨hm, hB⟩, ha⟩
      exact ⟨by omega, ⟨by omega, hB⟩, ha⟩
    · rintro ⟨hne, ⟨hm, hB⟩, ha⟩
      exact ⟨⟨by omega, hB⟩, ha⟩
  rw [he, ← sub_div]
  apply congrArg (fun x : ℝ => x / (B : ℝ) ^ (k + 1))
  change (∑ m ∈ S B, (m : ℝ) ^ k) - _ = _
  by_cases h1 : 1 ∈ S B
  · rw [ite_eq_left h1, sub_eq_iff_eq_add]
    simpa using (sum_erase_add (S B) (fun m => (m : ℝ) ^ k) h1).symm
  · rw [ite_eq_right h1, sub_zero, erase_eq_of_notMem h1]

private def maskValue (M : Finset ℕ) : ℚ := ∏ p ∈ M, (1 - 1 / (p : ℚ))

private lemma maskValue_pos {M : Finset ℕ} (hM : ∀ p ∈ M, Nat.Prime p) :
    0 < maskValue M := by
  refine prod_pos (fun p hp => ?_)
  have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast (hM p hp).two_le
  have h := one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 2) hp2
  linarith

private def primeMask (Q : Finset ℕ) (m : ℕ) : Finset ℕ := Q.filter (fun p => p ∣ m)

private lemma primeMask_eq_iff {Q M : Finset ℕ} (hM : M ⊆ Q) (m : ℕ) :
    primeMask Q m = M ↔ (∀ p ∈ Q, p ∣ m ↔ p ∈ M) := by
  constructor
  · intro he p hp
    rw [← he]
    simp [primeMask, hp]
  · intro hm
    ext p
    exact mem_filter.trans ⟨fun h => (hm p h.1).mp h.2,
      fun h => ⟨hM h, (hm p (hM h)).mpr h⟩⟩

private lemma mask_restrict {ps : List ℕ} {Q M : Finset ℕ} (h : ps.toFinset ⊆ Q)
    {m : ℕ} (hm : primeMask Q m = M) :
    maskFactor ps m = maskValue (M ∩ ps.toFinset) := by
  have he : ps.toFinset.filter (fun p => p ∣ m) = M ∩ ps.toFinset := by
    rw [← hm]
    ext p
    simp only [primeMask, mem_filter, mem_inter]
    exact ⟨fun h' => ⟨⟨h h'.1, h'.2⟩, h'.1⟩, fun h' => ⟨h'.2, h'.1.2⟩⟩
  unfold maskFactor maskValue
  rw [he]

private lemma cap_fiber {ps : List ℕ} {c : ℚ} {Q M : Finset ℕ}
    (h : ps.toFinset ⊆ Q) (hQ : ∀ p ∈ Q, Nat.Prime p) (hc : 0 < c) (hM : M ⊆ Q)
    (B : ℕ) :
    (capScales ps c B).filter (fun m => primeMask Q m = M) =
      (Icc 2 ⌊((min 1 (c / maskValue (M ∩ ps.toFinset)) : ℚ) : ℝ) * B⌋₊).filter
        (fun m => ∀ p ∈ Q, p ∣ m ↔ p ∈ M) := by
  let u := maskValue (M ∩ ps.toFinset)
  let t := min 1 (c / u)
  have hu : 0 < u := maskValue_pos (fun p hp => hQ p (hM (mem_inter.mp hp).1))
  have ht : 0 < t := lt_min zero_lt_one (div_pos hc hu)
  have htR : (0 : ℝ) < t := by exact_mod_cast ht
  ext m
  simp only [capScales, mem_filter, mem_Icc, ← primeMask_eq_iff hM]
  refine and_congr_left (fun hm => ?_)
  rw [mask_restrict h hm, Nat.le_floor_iff (show (0 : ℝ) ≤ (t : ℝ) * B by positivity)]
  have hcast : (m : ℝ) ≤ (t : ℝ) * B ↔ (m : ℚ) ≤ t * B := by
    simpa only [Rat.cast_mul, Rat.cast_natCast] using
      (Rat.cast_le (K := ℝ) (p := (m : ℚ)) (q := t * B))
  rw [hcast]
  change ((2 ≤ m ∧ m ≤ B) ∧ (m : ℚ) * u ≤ c * B) ↔ 2 ≤ m ∧ (m : ℚ) ≤ t * B
  unfold t
  rw [min_mul_of_nonneg _ _ (Nat.cast_nonneg B), le_min_iff, one_mul, div_mul_eq_mul_div,
    le_div_iff₀ hu, Nat.cast_le, and_assoc]

/-- The finite-prime approximation to a capped totient moment.
Only the primes in ps enter the cap. The full set Q enters the weight. -/
theorem capScales_finiteMask_div_tendsto (ps : List ℕ) (c : ℚ) (Q : Finset ℕ)
    (h : ps.toFinset ⊆ Q) (hQ : ∀ p ∈ Q, Nat.Prime p) (hc : 0 < c)
    (k : ℕ) (hk : k ≤ 2) :
    Tendsto (fun B : ℕ =>
      (∑ m ∈ capScales ps c B, ((m : ℝ) * (maskFactor Q.toList m : ℝ)) ^ k) /
        (B : ℝ) ^ (k + 1))
      atTop (𝓝 ((∑ M ∈ Q.powerset,
        (((∏ p ∈ M, (1 / (p : ℚ))) * (∏ p ∈ Q \ M, (1 - 1 / (p : ℚ))) *
          (∏ p ∈ M, (1 - 1 / (p : ℚ))) ^ k *
          min 1 (c / (∏ p ∈ M ∩ ps.toFinset, (1 - 1 / (p : ℚ)))) ^ (k + 1) : ℚ) : ℝ))
          / ((k : ℝ) + 1))) := by
  let w (m : ℕ) := ((m : ℝ) * (maskFactor Q.toList m : ℝ)) ^ k
  let t (M : Finset ℕ) := min 1 (c / maskValue (M ∩ ps.toFinset))
  have hterm : ∀ M ∈ Q.powerset,
      Tendsto (fun B : ℕ =>
        (∑ m ∈ (capScales ps c B).filter (fun m => primeMask Q m = M), w m) /
          (B : ℝ) ^ (k + 1))
      atTop (𝓝 ((((∏ p ∈ M, 1 / (p : ℚ)) * maskValue (Q \ M) *
        maskValue M ^ k * t M ^ (k + 1) : ℚ) : ℝ) / ((k : ℝ) + 1))) := by
    intro M hM
    have hsub := mem_powerset.mp hM
    have hu : 0 < maskValue (M ∩ ps.toFinset) :=
      maskValue_pos (fun p hp => hQ p (hsub (mem_inter.mp hp).1))
    have ht : 0 < t M := lt_min zero_lt_one (div_pos hc hu)
    have htR : (0 : ℝ) ≤ (t M : ℝ) := by exact_mod_cast ht.le
    have hlim := (mask_from_two hsub hQ htR hk).mul_const ((maskValue M : ℝ) ^ k)
    convert hlim using 2
    · rename_i B
      rw [div_mul_eq_mul_div, ← cap_fiber h hQ hc hsub B, sum_mul]
      congr 1
      refine sum_congr rfl (fun m hm => ?_)
      have he := (mem_filter.mp hm).2
      have hmask : maskFactor Q.toList m = maskValue M := by
        unfold maskFactor maskValue
        rw [Finset.toList_toFinset]
        exact congrArg maskValue he
      unfold w
      rw [hmask, mul_pow]
    · unfold maskValue
      push_cast
      ring
  rw [sum_div]
  refine (tendsto_finsetSum Q.powerset hterm).congr (fun B => ?_)
  rw [← sum_div]
  exact congrArg (fun x : ℝ => x / (B : ℝ) ^ (k + 1))
    (sum_fiberwise_of_maps_to (s := capScales ps c B) (t := Q.powerset)
      (g := primeMask Q) (fun _ _ => mem_powerset.mpr (filter_subset _ _)) w)

end OddZetaCount.Round50
