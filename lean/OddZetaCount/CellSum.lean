import OddZetaCount.GreedyCells
import OddZetaCount.PriceNodeData

/-!
# Splitting the type sum by the two small valuations
-/

set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 13000

namespace OddZetaCount.PriceCubic.Cells
open Finset Round50 Layers RankAllocation

def code (a b : ℕ) (M : Finset ℕ) :=
  (if 0 < a then {2} else ∅) ∪ (if 0 < b then {3} else ∅) ∪ M

def piece (i : ℚ) (a b : ℕ) : ℚ :=
  ∑ M ∈ sixPrimes.powerset, density sixPrimes M *
    (shortTree (code a b M) (decide (2 ≤ a)) (threshold i)).mass 0 1

def entry (i : ℚ) (a b : Fin 3) :=
  orderDensity 2 a * orderDensity 3 b * piece i a.val b.val

theorem sum_formula (i : ℚ) : priceSum i = ∑ a : Fin 3, ∑ b : Fin 3, entry i a b := by
  unfold priceSum
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl (fun a _ => ?_)
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl (fun b _ => ?_)
  rw [entry, piece, mul_sum]
  simp only [typeDensity, mask, code, density, factor, mul_assoc]
  conv_rhs => rw [← Finset.sum_attach]
  rfl

def six (i : ℚ) :=
  (4 * piece i 0 0 + 2 * piece i 0 1 + 2 * piece i 1 0 + piece i 1 1 +
    2 * piece i 2 0 + piece i 2 1) / 12

theorem six_eq (i : ℚ) : priceSum i = six i := by
  have h (a : ℕ) : piece i a 2 = piece i a 1 := by
    unfold piece code
    simp only [show (0:ℕ) < 1 by decide, show (0:ℕ) < 2 by decide, ite_true]
  rw [sum_formula]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, entry, orderDensity,
    Fin.val_zero, Fin.val_succ, six]
  norm_num [h]
  <;> ring

end OddZetaCount.PriceCubic.Cells
