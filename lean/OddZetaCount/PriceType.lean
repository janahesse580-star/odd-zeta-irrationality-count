import OddZetaCount.PriceTransfer
import OddZetaCount.AffineTree

/-!
# Finite types for the greedy node prices

The type contains the truncated valuations at 2 and 3, and the mask on
the other six conditioning primes. The truncation level k is arbitrary.
The arithmetic of the masses and of the type probabilities is rational.
-/

noncomputable section
set_option autoImplicit false

namespace OddZetaCount.PriceCubic

open Filter Round50 RankAllocation Finset

def sixPrimes : Finset ℕ := {5, 7, 11, 13, 17, 19}

abbrev PriceType (k : ℕ) :=
  Fin (k+1) × Fin (k+1) × ↥(sixPrimes.powerset)

abbrev PriceModel (k : ℕ) := PriceType k → priceNodes → AffineTree

def ExactOrder {k : ℕ} (p : ℕ) (i : Fin (k+1)) (m : ℕ) : Prop :=
  p ^ i.val ∣ m ∧ (i.val < k → ¬p ^ (i.val + 1) ∣ m)

def Matches {k : ℕ} (z : PriceType k) (m : ℕ) : Prop :=
  ExactOrder 2 z.1 m ∧ ExactOrder 3 z.2.1 m ∧
    sixPrimes.filter (fun p => p ∣ m) = z.2.2.val

def ModelsPrices {k : ℕ} (T : PriceModel k) : Prop :=
  ∀ᶠ B : ℕ in atTop, ∀ m ∈ Icc 1 B, ∀ z : PriceType k, Matches z m →
    ∀ i : priceNodes, (T z i).eval ((m : ℝ) / B) =
      if m ∈ scales B then barePrice B i m else 0

def orderDensity {k : ℕ} (p : ℕ) (i : Fin (k+1)) : ℚ :=
  (if i.val < k then 1 - 1 / (p : ℚ) else 1) / (p : ℚ)^i.val

def typeDensity {k : ℕ} (z : PriceType k) : ℚ :=
  orderDensity 2 z.1 * orderDensity 3 z.2.1 *
    ((∏ p ∈ z.2.2.val, 1 / (p : ℚ)) *
      ∏ p ∈ sixPrimes \ z.2.2.val, (1 - 1 / (p : ℚ)))

def typeIntegral {k : ℕ} (T : PriceModel k) (i : priceNodes) : ℚ :=
  ∑ z : PriceType k, typeDensity z * (T z i).mass 0 1

end OddZetaCount.PriceCubic
