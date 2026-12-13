import OddZetaCount.DirectTree
import OddZetaCount.RampCap

/-!
# The three-support calculation on the eight-prime cap

The coefficient of m/B in the masked weight of jm uses the union
of the mask of m and that of j. Endpoints are taken before multiplying
by the Euler factors outside the cap.
-/

set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8000
namespace OddZetaCount.Round50.Direct
open AffineTree Finset RankAllocation Layers

def mult (M : Finset ℕ) (j : ℕ) : ℚ := j * factor (M ∪ pattern j)
def tree (M : Finset ℕ) : AffineTree :=
  price (decide (2 ∈ M)) (decide (3 ∈ M))
    (factor M) (mult M 2) (mult M 3) (mult M 4) (mult M 5)

def endpoint (M : Finset ℕ) := min 1 (capVal8 / factor M)
def integral (M : Finset ℕ) := (tree M).mass 0 (endpoint M)
def directBudget : ℚ := ∑ M ∈ primes.powerset, density primes M * integral M

theorem directBudget_lower : 89 / 1000 < directBudget := by decide +kernel

end OddZetaCount.Round50.Direct
