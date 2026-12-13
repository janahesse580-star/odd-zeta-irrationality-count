import OddZetaCount.GreedyRows

/-!
# The exact short recursion at an interpolation node

The recurrence is for the actual prices from the descending greedy fold.
An absent target contributes the threshold, which does not change the
minimum. Every displayed recursive argument is strictly larger than m
whenever the corresponding branch is used.
-/

noncomputable section
set_option autoImplicit false

namespace OddZetaCount.PriceCubic

open Finset RankAllocation Round50

theorem barePrice_recurrence {B m : ℕ} (i : priceNodes) (hm : m ∈ scales B) (hb : B < 6*m) :
    let v := maskedWeight capPrimes8 B
    let g := barePrice B i
    let L := nodePrice capVal8 i
    g m = min (min (v m) L)
      (min (if 2*m ∈ scales B then v (2*m) - g (2*m) else L)
        (min (if 3*m ∈ scales B then v (3*m) -
            (g (3*m) + (if 2 ∣ m then g (3*m/2) else 0)) else L)
          (if 5*m ∈ scales B then v (5*m) -
            (g (5*m) + (if 2 ∣ m then g (5*m/2) else 0) +
              (if 3 ∣ m then g (5*m/3) else 0)) else L))) := by
  intro v g L
  have hm2 : 2 ≤ m := (mem_Icc.mp (mem_filter.mp hm).1).1
  apply eq_of_forall_le_iff
  intro a
  have hiff : a ≤ g m ↔ a ≤ L ∧ ∀ d ∈ scales B, m ∈ sources (scales B) d →
      a ≤ v d - ∑ n ∈ previousSources (scales B) m d, g n :=
    le_greedyPrice_iff v L a hm hb
  rw [hiff, le_min_iff, le_min_iff, le_min_iff, le_min_iff]
  constructor
  · rintro ⟨ha, h⟩
    refine ⟨⟨?_, ha⟩, ?_, ?_, ?_⟩
    · have hh := h m hm ((source_iff_short hm2 hb hm).mpr (Or.inl rfl))
      rwa [previous_sum_self hm hb, sub_zero] at hh
    · split
      · rename_i hd
        have hh := h (2*m) hd ((source_iff_short hm2 hb hd).mpr (by omega))
        rwa [previous_sum_two hm2 hb hd] at hh
      · exact ha
    · split
      · rename_i hd
        have hh := h (3*m) hd ((source_iff_short hm2 hb hd).mpr (by omega))
        rwa [previous_sum_three hm2 hb hd] at hh
      · exact ha
    · split
      · rename_i hd
        have hh := h (5*m) hd ((source_iff_short hm2 hb hd).mpr (by omega))
        rwa [previous_sum_five hm2 hb hd] at hh
      · exact ha
  · rintro ⟨⟨h₁, ha⟩, h₂, h₃, h₅⟩
    refine ⟨ha, ?_⟩
    intro d hd hsrc
    rcases (source_iff_short hm2 hb hd).mp hsrc with h | h | h | h <;> subst d
    · rwa [previous_sum_self hm hb, sub_zero]
    · rw [previous_sum_two hm2 hb hd]
      rwa [ite_eq_left hd] at h₂
    · rw [previous_sum_three hm2 hb hd]
      rwa [ite_eq_left hd] at h₃
    · rw [previous_sum_five hm2 hb hd]
      rwa [ite_eq_left hd] at h₅

end OddZetaCount.PriceCubic
