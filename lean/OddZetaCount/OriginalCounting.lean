import OddZetaCount.ProbeAssembly
import OddZetaCount.RationalChoice
import OddZetaCount.FinalTransfer

/-!
# The full-grid counting bound

The two spans have an exact integer ratio. Existence of one such
window with a strict margin is enough for each admissible β. The
proof uses the actual greedy prices, lattice and determinant estimates.
-/

noncomputable section
set_option autoImplicit false
namespace OddZetaCount.Round50
open FixedSpan Filter

theorem finite_bound_of_pi_budget (β : ℝ) (hβ : 0 < β)
    (h : (2 * variance / 3) * β^3 < Real.pi^2 / 8) :
    ∀ᶠ k : ℕ in atTop, FiniteBound scales (gammaVal8 : ℝ) (cutoff β k) k := by
  obtain ⟨a,τ,ha,hat,r,hr,hr',hratio,ht',ε,he,hgap⟩ := integer_span h
  filter_upwards [eventual_cover hβ, actual_probes hr hr' hβ he ha hat ht' hratio]
    with k cover probe
  by_contra hbad
  obtain ⟨idx,hcov⟩ := cover hbad
  obtain ⟨w,hi,hw⟩ := probe idx hcov
  exact w.not_injective hgap hw hi

/-- The unconditional Round 50 bound for the real parts of Mathlib's
Riemann zeta function at the positive odd integers starting at three. -/
theorem original_counting :
    MainCountingStatement (1730833924012 / 1000000000000 : ℝ) :=
  counting_of_pi_budget finite_bound_of_pi_budget

theorem original_counting_le :
    ∀ c ≤ (1730833924012 / 1000000000000 : ℝ), MainCountingStatement c :=
  counting_le_of_pi_budget finite_bound_of_pi_budget

/-- In particular the earlier numerical threshold follows as well. -/
theorem original_counting_172553601 :
    MainCountingStatement (172553601 / 100000000 : ℝ) :=
  original_counting_le _ (by norm_num)

end OddZetaCount.Round50
