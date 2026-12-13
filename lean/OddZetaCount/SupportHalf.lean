import OddZetaCount.PriceLimits

/-!
# A half-cap bound from the support size

The truncated Euler weight at mj is at least the weight at m times
the totient of j. If the weight at m exceeds half the cap, the only
possible multipliers are 1 and 2. For even m, only 1 remains.
-/

noncomputable section
set_option autoImplicit false

namespace OddZetaCount.Round50

open Finset RankAllocation

/-- The Euler factors common to m and j are counted only once on the right. -/
lemma maskFactor_supermul {P : List ℕ} (hP : ∀ p ∈ P, Nat.Prime p) (m j : ℕ) :
    maskFactor P m * maskFactor P j ≤ maskFactor P (m * j) := by
  let D (n : ℕ) := P.toFinset.filter (fun p => p ∣ n)
  have he : D (m * j) = D m ∪ D j := by
    ext p
    simp only [D, mem_filter, mem_union]
    by_cases hp : p ∈ P.toFinset
    · simp only [hp, (hP p (List.mem_toFinset.mp hp)).dvd_mul, true_and]
    · simp [hp]
  have hi : ∏ p ∈ D m ∩ D j, (1 - 1 / (p : ℚ)) ≤ 1 := by
    refine prod_le_one₀ (fun p hp => ?_) (fun p _ => sub_le_self _ (by positivity))
    have hp' := hP p (List.mem_toFinset.mp (mem_filter.mp (mem_inter.mp hp).1).1)
    have hp2 : (2 : ℚ) ≤ p := by exact_mod_cast hp'.two_le
    exact sub_nonneg.mpr ((div_le_one (show 0 < (p : ℚ) by linarith)).mpr (by linarith))
  have hpos := maskFactor_pos (fun p hp => (hP p hp).two_le) (m * j)
  change (∏ p ∈ D m, (1 - 1 / (p : ℚ))) * (∏ p ∈ D j, (1 - 1 / (p : ℚ))) ≤ _
  rw [← prod_union_inter, ← he]
  exact mul_le_of_le_one_right hpos.le hi

private lemma maskFactor_double {P : List ℕ} (hP : ∀ p ∈ P, Nat.Prime p)
    {m : ℕ} (he : 2 ∣ m) : maskFactor P (m * 2) = maskFactor P m := by
  have hs : P.toFinset.filter (fun p => p ∣ m * 2) =
      P.toFinset.filter (fun p => p ∣ m) := by
    ext p
    simp only [mem_filter]
    refine and_congr_right (fun hp => ?_)
    rw [(hP p (List.mem_toFinset.mp hp)).dvd_mul]
    exact or_iff_left_of_imp (fun hd => hd.trans he)
  unfold maskFactor
  rw [hs]

private lemma high_weight_multiplier {B m j : ℕ} (hm : m ∈ scales B)
    (hj : m * j ∈ scales B)
    (hbig : (capVal8 : ℝ) / 2 * B < (m : ℝ) * (maskFactor capPrimes8 m : ℝ)) :
    j = 1 ∨ (j = 2 ∧ ¬ 2 ∣ m) := by
  have hP : ∀ p ∈ capPrimes8, Nat.Prime p := by decide
  have hmp : 0 < m := lt_of_lt_of_le (by decide : 0 < 2) (mem_Icc.mp (mem_filter.mp hm).1).1
  have hjp : 0 < j := by
    have h2 := (mem_Icc.mp (mem_filter.mp hj).1).1
    exact Nat.pos_of_ne_zero (by intro he; rw [he, mul_zero] at h2; omega)
  have hcap : (m : ℚ) * j * maskFactor capPrimes8 (m * j) ≤ capVal8 * B := by
    simpa only [Nat.cast_mul] using (mem_filter.mp hj).2
  have hsmall : ¬ 2 * ((m : ℚ) * maskFactor capPrimes8 m) ≤ capVal8 * B := by
    intro h
    have h' := (Rat.cast_le (K := ℝ)).mpr h
    push_cast at h'
    linarith
  have ht : Nat.totient j ≤ 1 := by
    by_contra! h
    apply hsmall
    have hjf : (2 : ℚ) ≤ (j : ℚ) * maskFactor capPrimes8 j :=
      (show (2 : ℚ) ≤ (Nat.totient j : ℚ) by
        exact_mod_cast (show 2 ≤ Nat.totient j by omega)).trans (totient_le_mul_maskFactor hP hjp)
    have hmpos := maskFactor_pos (fun p hp => (hP p hp).two_le) m
    calc
      _ ≤ ((j : ℚ) * maskFactor capPrimes8 j) * ((m : ℚ) * maskFactor capPrimes8 m) :=
        mul_le_mul_of_nonneg_right hjf (by positivity)
      _ = (m : ℚ) * j * (maskFactor capPrimes8 m * maskFactor capPrimes8 j) := by ring
      _ ≤ (m : ℚ) * j * maskFactor capPrimes8 (m * j) :=
        mul_le_mul_of_nonneg_left (maskFactor_supermul hP m j) (by positivity)
      _ ≤ _ := hcap
  rcases Nat.totient_eq_one_iff.mp (le_antisymm ht (Nat.totient_pos.mpr hjp)) with h1 | h2
  · exact Or.inl h1
  · refine Or.inr ⟨h2, fun he => hsmall ?_⟩
    subst j
    rw [maskFactor_double hP he] at hcap
    push_cast at hcap
    linarith

theorem support_half {B m : ℕ} (hm : m ∈ scales B) (ht : 3 ≤ supportSize (scales B) m) :
    (m : ℝ) * (maskFactor capPrimes8 m : ℝ) ≤ (capVal8 : ℝ) / 2 * B := by
  by_contra! hbig
  have hsub : (scales B).filter (fun d => m ∣ d) ⊆ {m, m * 2} := by
    intro d hd
    obtain ⟨hmem, j, rfl⟩ := mem_filter.mp hd
    rcases high_weight_multiplier hm hmem hbig with h | ⟨h, _⟩ <;> simp [h]
  have hcard := (card_le_card hsub).trans (card_insert_le m ({m * 2} : Finset ℕ))
  rw [card_singleton] at hcard
  exact (by decide : ¬ (3 : ℕ) ≤ 1 + 1) (ht.trans hcard)

theorem support_half_of_two_dvd {B m : ℕ} (hm : m ∈ scales B)
    (ht : 2 ≤ supportSize (scales B) m) (heven : 2 ∣ m) :
    (m : ℝ) * (maskFactor capPrimes8 m : ℝ) ≤ (capVal8 : ℝ) / 2 * B := by
  by_contra! hbig
  have hsub : (scales B).filter (fun d => m ∣ d) ⊆ {m} := by
    intro d hd
    obtain ⟨hmem, j, rfl⟩ := mem_filter.mp hd
    rcases high_weight_multiplier hm hmem hbig with h | ⟨_, hn⟩
    · simp [h]
    · exact (hn heven).elim
  have hcard := card_le_card hsub
  rw [card_singleton] at hcard
  exact (by decide : ¬ (2 : ℕ) ≤ 1) (ht.trans hcard)

end OddZetaCount.Round50
