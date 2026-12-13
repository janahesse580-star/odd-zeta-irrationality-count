import OddZetaCount.RampDensity

/-!
# Rational evaluation of the layer sums

The two branches distinguish absence and presence of a prime. The
powerset identity connects this computation to the mask densities.
-/

set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8000
namespace OddZetaCount.Round50.Layers
open Finset

def expectation (g : ℚ → ℚ) : List ℕ → ℚ → ℚ
  | [], f => g f
  | p :: ps, f =>
    let a := 1 - 1 / (p:ℚ)
    a * expectation g ps f + 1 / (p:ℚ) * expectation g ps (f * a)

def billCheck (q : ℕ) : ℚ := expectation (budget q) capPrimes8 1

/-- Monotonicity of the loss lets the last two checks cover intervals. -/
theorem valid4 : billCheck 4 * 4 < 1309 / 10000 := by decide +kernel
theorem valid5 : billCheck 5 * 5 < 1309 / 10000 := by decide +kernel
theorem valid6 : billCheck 6 * 8 < 1309 / 10000 := by decide +kernel
theorem valid9 : billCheck 9 * 18 < 1309 / 10000 := by decide +kernel

end OddZetaCount.Round50.Layers
