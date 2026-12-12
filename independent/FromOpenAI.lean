import Lean
import CountFromOdd
import OAI.NumberTheory.Transcendence.MixedTate.RiemannZetaValues

/-!
# Independent derivation using the external OpenAI theorem

The sole external input is the solution theorem in OpenAI/math,
commit 0a7d702ba75db81ba09de7600adeefcd637588c1, Lean v4.34.1.
The cost estimates and rank bounds for the fixed-span route are not used here.
-/

set_option autoImplicit false

namespace OddZetaCount.FromOpenAI

open Filter
open OAI.NumberTheory.Transcendence.MixedTate.RiemannZetaValues

theorem exactCount (k : ℕ) :
    oddZetaIrrationalCount (2 * k + 3) = k + 1 :=
  oddZetaIrrationalCount_exact_of_irrational_odd irrational_odd k

theorem countRatio_tendsto_atTop :
    Tendsto (fun k : ℕ => normalizedCountRatio (2 * k + 3)) atTop atTop :=
  normalizedCountRatio_tendsto_atTop_of_irrational_odd irrational_odd

theorem allConstants (c : ℝ) : MainCountingStatement c :=
  mainCountingStatement_of_irrational_odd irrational_odd c

theorem round50 : MainCountingStatement (1730833924012 / 1000000000000) :=
  allConstants _

theorem fifteenPrime : MainCountingStatement (172553601 / 100000000) :=
  allConstants _

/-- Combine the closed statements to traverse the shared proof only once. -/
theorem auditedResults :
    (∀ k : ℕ, oddZetaIrrationalCount (2 * k + 3) = k + 1) ∧
    Tendsto (fun k : ℕ => normalizedCountRatio (2 * k + 3)) atTop atTop ∧
    (∀ c : ℝ, MainCountingStatement c) ∧
    MainCountingStatement (1730833924012 / 1000000000000) ∧
    MainCountingStatement (172553601 / 100000000) :=
  ⟨exactCount, countRatio_tendsto_atTop, allConstants, round50, fifteenPrime⟩

end OddZetaCount.FromOpenAI

open Lean in
run_cmd do
  let axs ← collectAxioms ``OddZetaCount.FromOpenAI.auditedResults
  for ax in axs do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "Unexpected transitive axiom {ax}"
  logInfo m!"Closed counting theorems passed the transitive axiom check: {axs}"
