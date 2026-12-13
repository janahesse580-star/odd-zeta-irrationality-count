import OddZetaCount.GreedyThreeHalf
import OddZetaCount.GreedyFiveThirds
import OddZetaCount.GreedyCells

/-!
# Resolving the unused capacities in the three short rows

The fifth row has no spare capacity for an even source. If it is
present, the term at 5m/3 vanishes also for an even source.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
namespace OddZetaCount.PriceCubic.Cells
open RankAllocation Round50 Direct Layers Finset

private lemma surplus (v L : ℝ) : v - min v L = max (v - L) 0 := by
  rcases le_total v L with h|h
  · rw [min_eq_left h, sub_self, max_eq_right (sub_nonpos.mpr h)]
  · rw [min_eq_right h, max_eq_left (sub_nonneg.mpr h)]

variable {B m : ℕ}

lemma five_half (i : priceNodes) (hm : m ∈ scales B) (hx : B < 6*m)
    (hf : 5*m ∈ scales B) (he : 2 ∣ m) :
    barePrice B i (5*m/2) = max (maskedWeight capPrimes8 B (5*m) - nodePrice capVal8 i) 0 := by
  have hm2 := (mem_Icc.mp (mem_filter.mp hm).1).1
  have hn : 5*m/2 ∈ scales B := capScales_divisor_closed (P:=capPrimes8) (by decide) hf
    (show 5*m/2 ∣ 5*m from ⟨2, by omega⟩) (by omega)
  have ht : 2*(5*m/2) = 5*m := by omega
  rw [barePrice_double i hn (by omega) (by rwa [ht]), ht]

lemma five_thirds (i : priceNodes) (hm : m ∈ scales B) (hx : B < 6*m)
    (hf : 5*m ∈ scales B) (hthree : 3 ∣ m) : barePrice B i (5*m/3) = 0 := by
  by_cases he : 2 ∣ m
  · have hm2 := (mem_Icc.mp (mem_filter.mp hm).1).1
    have hn : 5*m/3 ∈ scales B := capScales_divisor_closed (P:=capPrimes8) (by decide) hf
      (show 5*m/3 ∣ 5*m from ⟨3, by omega⟩) (by omega)
    have ht : 3*(5*m/3) = 5*m := by omega
    refine le_antisymm ?_ (barePrice_nonneg i hn)
    rw [barePrice_recurrence i hn (by omega), ht, ite_eq_left hf,
        ite_eq_left (show 2 ∣ 5*m/3 by omega), barePrice_terminal i hf (by omega),
        five_half i hm hx hf he]
    refine (min_le_right ..).trans ((min_le_right ..).trans ((min_le_left ..).trans ?_))
    linarith only [surplus (maskedWeight capPrimes8 B (5*m)) (nodePrice capVal8 i)]
  · exact barePrice_five_thirds i hm hx hf he hthree

theorem room_two (i : priceNodes) (hx : B < 6*m) (h₂ : 2*m ∈ scales B) :
    maskedWeight capPrimes8 B (2*m) - barePrice B i (2*m) =
      if 4*m ∈ scales B then maskedWeight capPrimes8 B (2*m) -
        max (maskedWeight capPrimes8 B (4*m) - nodePrice capVal8 i) 0
      else max (maskedWeight capPrimes8 B (2*m) - nodePrice capVal8 i) 0 := by
  have he : 2*(2*m) = 4*m := by omega
  split
  · rename_i h
    rw [barePrice_double i h₂ (by omega) (by rwa [he]), he]
  · rename_i h
    rw [barePrice_late i h₂ (by omega) (by rwa [he]), surplus]

theorem room_three (i : priceNodes) (hm : m ∈ scales B) (hx : B < 6*m) (h₃ : 3*m ∈ scales B) :
    maskedWeight capPrimes8 B (3*m) -
        (barePrice B i (3*m) + if 2 ∣ m then barePrice B i (3*m/2) else 0) =
      if 2 ∣ m ∧ ¬(4 ∣ m ∧ 9*m/2 ∈ scales B) then 0
      else max (maskedWeight capPrimes8 B (3*m) - nodePrice capVal8 i) 0 := by
  rw [barePrice_terminal i h₃ (by omega)]
  by_cases he : 2 ∣ m
  · rw [ite_eq_left he, barePrice_three_half i hm hx he h₃]
    by_cases h : 4 ∣ m ∧ 9*m/2 ∈ scales B
    · rw [ite_eq_left h, add_zero, ite_eq_right (fun hh => hh.2 h), surplus]
    · rw [ite_eq_right h, ite_eq_left (And.intro he h)]
      linarith only [surplus (maskedWeight capPrimes8 B (3*m)) (nodePrice capVal8 i)]
  · rw [ite_eq_right he, ite_eq_right (fun h => he h.1), add_zero, surplus]

theorem room_five (i : priceNodes) (hm : m ∈ scales B) (hx : B < 6*m) (h₅ : 5*m ∈ scales B) :
    maskedWeight capPrimes8 B (5*m) -
        (barePrice B i (5*m) + (if 2 ∣ m then barePrice B i (5*m/2) else 0) +
          (if 3 ∣ m then barePrice B i (5*m/3) else 0)) =
      if 2 ∣ m then 0 else max (maskedWeight capPrimes8 B (5*m) - nodePrice capVal8 i) 0 := by
  have h : (if 3 ∣ m then barePrice B i (5*m/3) else 0) = 0 := by
    split
    · exact five_thirds i hm hx h₅ (by assumption)
    · rfl
  rw [h, add_zero, barePrice_terminal i h₅ (by omega)]
  split
  · rename_i he
    rw [five_half i hm hx h₅ he]
    linarith only [surplus (maskedWeight capPrimes8 B (5*m)) (nodePrice capVal8 i)]
  · rw [add_zero, surplus]

end OddZetaCount.PriceCubic.Cells
