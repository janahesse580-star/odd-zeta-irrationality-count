import OddZetaCount.PriceTypeFacts
import OddZetaCount.PriceEulerLimit

/-!
# Divisibility masks and probabilities for the truncated types

After removing powers of 2 and 3, their exact orders below the cutoff
become exclusions from the remaining factor. At the cutoff the prime is
unrestricted. The six-prime mask and the finite interpolation mask are
unchanged and have independent probabilities.
-/

noncomputable section
set_option autoImplicit false

namespace OddZetaCount.PriceCubic

open RankAllocation Finset

variable {k : ℕ}

def excluded (p : ℕ) (i : Fin (k+1)) : Finset ℕ :=
  if i.val < k then {p} else ∅

lemma mem_excluded {p q : ℕ} {i : Fin (k+1)} :
    q ∈ excluded p i ↔ i.val < k ∧ q = p := by
  unfold excluded
  split <;> simp_all

def typePrimes (z : PriceType k) : Finset ℕ :=
  excluded 2 z.1 ∪ excluded 3 z.2.1 ∪ sixPrimes

lemma six_spec : ∀ p ∈ sixPrimes, p.Prime ∧ 5 ≤ p ∧ p ≤ 19 := by decide

lemma typePrimes_bounds (z : PriceType k) {p : ℕ} (h : p ∈ typePrimes z) :
    p.Prime ∧ p ≤ 19 := by
  rcases mem_union.mp h with h|h
  · rcases mem_union.mp h with h|h
    · rw [(mem_excluded.mp h).2]
      decide
    · rw [(mem_excluded.mp h).2]
      decide
  exact ⟨(six_spec p h).1,(six_spec p h).2.2⟩

lemma typeMask_sub (z : PriceType k) : z.2.2.val ⊆ typePrimes z :=
  (mem_powerset.mp z.2.2.property).trans subset_union_right

lemma type_disjoint (z : PriceType k) : Disjoint (typePrimes z) extraPrimes := by
  refine disjoint_left.mpr fun p h h' => ?_
  exact not_lt_of_ge (typePrimes_bounds z h).2 (mem_filter.mp h').2

lemma combined_sub (z : PriceType k) : typePrimes z ∪ extraPrimes ⊆ through := by
  intro p hp
  rcases mem_union.mp hp with h|h
  · obtain ⟨hpr,hle⟩ := typePrimes_bounds z h
    exact Nat.mem_primesBelow.mpr ⟨by omega,hpr⟩
  exact (mem_filter.mp h).1

lemma exact_two_iff (z : PriceType k) (n : ℕ) :
    ExactOrder 2 z.1 (scaleDiv z * n) ↔ (z.1.val < k → ¬2 ∣ n) := by
  unfold ExactOrder scaleDiv
  rw [prime_strip Nat.prime_two Nat.prime_three (by decide)]
  exact and_iff_right (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)

lemma exact_three_iff (z : PriceType k) (n : ℕ) :
    ExactOrder 3 z.2.1 (scaleDiv z * n) ↔ (z.2.1.val < k → ¬3 ∣ n) := by
  unfold ExactOrder scaleDiv
  rw [mul_comm (2 ^ z.1.val), prime_strip Nat.prime_three Nat.prime_two (by decide)]
  exact and_iff_right (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)

lemma six_unchanged (z : PriceType k) (n : ℕ) :
    sixPrimes.filter (fun p => p ∣ scaleDiv z * n) =
      sixPrimes.filter (fun p => p ∣ n) := by
  ext p
  simp only [mem_filter]
  exact and_congr_right fun h =>
    prime_unchanged (six_spec p h).1 (six_spec p h).2.1 z n

lemma matches_scaled (z : PriceType k) (n : ℕ) :
    Matches z (scaleDiv z * n) ↔ ∀ p ∈ typePrimes z, p ∣ n ↔ p ∈ z.2.2.val := by
  have hM := mem_powerset.mp z.2.2.property
  have h2 : 2 ∉ z.2.2.val := fun h => (by decide : 2 ∉ sixPrimes) (hM h)
  have h3 : 3 ∉ z.2.2.val := fun h => (by decide : 3 ∉ sixPrimes) (hM h)
  rw [Matches, exact_two_iff, exact_three_iff, six_unchanged]
  constructor
  · rintro ⟨h₂,h₃,hs⟩ p hp
    rcases mem_union.mp hp with h|h
    · rcases mem_union.mp h with h|h
      · obtain ⟨hi,rfl⟩ := mem_excluded.mp h
        exact iff_of_false (h₂ hi) h2
      · obtain ⟨hi,rfl⟩ := mem_excluded.mp h
        exact iff_of_false (h₃ hi) h3
    rw [← hs, mem_filter]
    exact (and_iff_right h).symm
  · intro h
    refine ⟨fun hi hd => h2 ((h 2 ?_).mp hd), fun hi hd => h3 ((h 3 ?_).mp hd), ?_⟩
    · exact mem_union_left _ (mem_union_left _ (mem_excluded.mpr ⟨hi,rfl⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_excluded.mpr ⟨hi,rfl⟩))
    · ext p
      rw [mem_filter]
      exact ⟨fun h' => (h p (mem_union_right _ h'.1)).mp h'.2,
        fun hp => ⟨hM hp,(h p (typeMask_sub z hp)).mpr hp⟩⟩

lemma combined_iff (z : PriceType k) {A : Finset ℕ} (hA : A ∈ extraPrimes.powerset)
    (n : ℕ) :
    (∀ p ∈ typePrimes z ∪ extraPrimes, p ∣ n ↔ p ∈ z.2.2.val ∪ A) ↔
      Matches z (scaleDiv z * n) ∧ scaleMask (scaleDiv z * n) = A := by
  rw [matches_scaled, scaleMask_unchanged]
  have hM := typeMask_sub z
  have ha := mem_powerset.mp hA
  have hd := disjoint_left.mp (type_disjoint z)
  constructor
  · intro h
    refine ⟨fun p hp => ?_,?_⟩
    · rw [h p (mem_union_left _ hp), mem_union, or_iff_left (fun hx => hd hp (ha hx))]
    · ext p
      rw [scaleMask,mem_filter]
      constructor
      · rintro ⟨hp,hpn⟩
        exact (mem_union.mp ((h p (mem_union_right _ hp)).mp hpn)).resolve_left
          (fun h' => hd (hM h') hp)
      · intro hp
        exact ⟨ha hp,(h p (mem_union_right _ (ha hp))).mpr (mem_union_right _ hp)⟩
  · rintro ⟨h,hmask⟩ p hp
    rcases mem_union.mp hp with h'|h'
    · rw [h p h', mem_union, or_iff_left (fun hx => hd h' (ha hx))]
    · rw [mem_union, or_iff_right (fun hx => hd (hM hx) h'), ← hmask,
        scaleMask, mem_filter, and_iff_right h']

end OddZetaCount.PriceCubic
