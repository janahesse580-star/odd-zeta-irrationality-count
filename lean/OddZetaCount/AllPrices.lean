import OddZetaCount.PriceMass9
import OddZetaCount.CellIdentity
import OddZetaCount.PriceModelTransfer
import OddZetaCount.DirectMass
import OddZetaCount.ClippedProof

/-!
# Closing all price estimates for the eight-prime cap

The three allocations share a single eventual cutoff. The proof of
rank loss now has no arithmetic or limit hypotheses.
-/

noncomputable section
set_option autoImplicit false
namespace OddZetaCount.PriceCubic.Cells
open RankAllocation Round50 Filter

theorem ten_integrals (i : priceNodes) : integralFloor i.val ≤ typeIntegral model i := by
  rw [priceSum_eq]
  obtain ⟨x,hx⟩ := i
  change integralFloor x ≤ priceSum x
  simp only [priceNodes, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · simpa only [zero_div] using integral0
  · exact integral1
  · exact integral2
  · exact integral3
  · exact integral4
  · exact integral5
  · exact integral6
  · exact integral7
  · exact integral8
  · exact integral9

theorem eventual_greedy :
    ∀ᶠ B : ℕ in atTop, totalWeight B / 2 ≤ greedyTotal B := by
  obtain ⟨a, ha, h⟩ := greedy_of_price_model model_faithful ten_integrals
  filter_upwards [(weight_ratio.div_const 2).eventually_lt h ha,
    eventually_gt_atTop (0:ℕ)] with B he hb
  have hb' : (0:ℝ) < B := by exact_mod_cast hb
  apply (div_le_div_iff_of_pos_right hb').mp
  rw [div_right_comm]
  exact he.le

end OddZetaCount.PriceCubic.Cells

namespace OddZetaCount.Round50
open Filter
theorem all_prices : ∀ᶠ B : ℕ in atTop, PriceBounds B 0 := by
  filter_upwards [PriceCubic.Cells.eventual_greedy, Direct.eventual_direct,
    eventual_all_clipped] with B hg hd hq
  refine ⟨le_rfl, ?_, ?_, ?_⟩
  · rw [sub_zero]
    exact hg
  · rw [sub_zero]
    exact hd
  · intro q hh
    rw [add_zero]
    exact hq q hh

theorem loss_unconditional :
    ∀ᶠ B : ℕ in atTop, ∀ idx : Fin (removed B) → ℕ, StrictMono idx →
      (∀ i, 0 < idx i) → LossBound B 0 idx := by
  filter_upwards [all_prices, eventual_loss] with B hp h
  exact h 0 hp

theorem counting_from_probes (hc : RealizesProbes (fun _ => 0)) :
    MainCountingStatement (1730833924012 / 1000000000000 : ℝ) :=
  counting_of_prices_and_probes all_prices hc

end OddZetaCount.Round50
