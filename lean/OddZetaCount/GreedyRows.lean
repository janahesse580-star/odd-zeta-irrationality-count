import OddZetaCount.GreedyFold

/-!
# Previously priced scales in a short row

For m > B/6 the available target multipliers are 1, 2, 3 and 5.
At a target jm, the earlier sources are its quotients by the members
of this list strictly below j that divide jm.
-/

noncomputable section
set_option autoImplicit false

namespace OddZetaCount.PriceCubic

open Finset RankAllocation Round50 ArithmeticFunction

private lemma prime_route {m j : ℕ} (hm : 0 < m) (hj : j.Prime) :
    routes m (j*m) := by
  have hbig := Nat.mul_lt_mul_of_pos_right hj.one_lt hm
  rw [one_mul] at hbig
  refine ⟨dvd_mul_left _ _, hbig.ne, ?_⟩
  rw [Nat.mul_div_cancel _ hm]
  exact moebius_ne_zero_iff_squarefree.mpr hj.squarefree

lemma source_iff_short {B m d : ℕ} (hm : 2 ≤ m) (hb : B < 6*m) (hd : d ∈ scales B) :
    m ∈ sources (scales B) d ↔ d = m ∨ d = 2*m ∨ d = 3*m ∨ d = 5*m := by
  have hdb := (mem_Icc.mp (mem_filter.mp hd).1).2
  constructor
  · intro h
    rcases (mem_filter.mp h).2 with he | hr
    · exact Or.inl he.symm
    · exact Or.inr (short_route hdb hb hr)
  · intro h
    have hr : m = d ∨ routes m d := by
      rcases h with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (prime_route (by omega) (by decide))
      · exact Or.inr (prime_route (by omega) (by decide))
      · exact Or.inr (prime_route (by omega) (by decide))
    have hdiv : m ∣ d := hr.elim (fun he => he ▸ dvd_refl _) (fun h' => h'.1)
    exact mem_filter.mpr ⟨capScales_divisor_closed (P := capPrimes8) (by decide) hd hdiv hm, hr⟩

lemma previous_iff_short {B m d i : ℕ} (_hm : 2 ≤ m) (hb : B < 6*m) (hd : d ∈ scales B) :
    i ∈ previousSources (scales B) m d ↔
      (d = i ∨ d = 2*i ∨ d = 3*i ∨ d = 5*i) ∧ m < i := by
  rw [previousSources, mem_filter]
  exact and_congr_left (fun hi => source_iff_short (by omega) (by omega) hd)

lemma previous_sum_self {B m : ℕ} (hm : m ∈ scales B) (hb : B < 6*m) (g : ℕ → ℝ) :
    (∑ i ∈ previousSources (scales B) m m, g i) = 0 := by
  have hm2 := (mem_Icc.mp (mem_filter.mp hm).1).1
  have he : previousSources (scales B) m m = ∅ := by
    ext i
    rw [previous_iff_short hm2 hb hm]
    simp only [notMem_empty, iff_false]
    omega
  rw [he, sum_empty]

lemma previous_sum_two {B m : ℕ} (hm : 2 ≤ m) (hb : B < 6*m) (hd : 2*m ∈ scales B)
    (g : ℕ → ℝ) :
    (∑ i ∈ previousSources (scales B) m (2*m), g i) = g (2*m) := by
  have he : previousSources (scales B) m (2*m) = {2*m} := by
    ext i
    rw [previous_iff_short hm hb hd, mem_singleton]
    omega
  rw [he, sum_singleton]

lemma previous_sum_three {B m : ℕ} (hm : 2 ≤ m) (hb : B < 6*m) (hd : 3*m ∈ scales B)
    (g : ℕ → ℝ) :
    (∑ i ∈ previousSources (scales B) m (3*m), g i) =
      g (3*m) + (if 2 ∣ m then g (3*m/2) else 0) := by
  have he : previousSources (scales B) m (3*m) =
      insert (3*m) (if 2 ∣ m then ({3*m/2} : Finset ℕ) else ∅) := by
    ext i
    rw [previous_iff_short hm hb hd, mem_insert]
    split_ifs <;> simp only [mem_singleton, notMem_empty, or_false] <;> omega
  rw [he]
  split_ifs
  · rw [sum_insert (by rw [mem_singleton]; omega), sum_singleton]
  · simp

lemma previous_sum_five {B m : ℕ} (hm : 2 ≤ m) (hb : B < 6*m) (hd : 5*m ∈ scales B)
    (g : ℕ → ℝ) :
    (∑ i ∈ previousSources (scales B) m (5*m), g i) =
      g (5*m) + (if 2 ∣ m then g (5*m/2) else 0) + (if 3 ∣ m then g (5*m/3) else 0) := by
  have he : previousSources (scales B) m (5*m) =
      insert (5*m) ((if 2 ∣ m then ({5*m/2} : Finset ℕ) else ∅) ∪
        (if 3 ∣ m then ({5*m/3} : Finset ℕ) else ∅)) := by
    ext i
    rw [previous_iff_short hm hb hd, mem_insert, mem_union]
    split_ifs <;> simp only [mem_singleton, notMem_empty, or_false, false_or] <;> omega
  have h₁ : 5*m ≠ 5*m/2 := by omega
  have h₂ : 5*m ≠ 5*m/3 := by omega
  have h₃ : 5*m/2 ≠ 5*m/3 := by omega
  rw [he, add_assoc]
  split_ifs <;> simp [h₁, h₂, h₃]

end OddZetaCount.PriceCubic
