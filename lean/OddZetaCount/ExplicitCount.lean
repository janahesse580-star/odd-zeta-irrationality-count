import OddZetaCount.AllProbes

/-!
# The theorem on odd cutoffs with the count written out

This statement uses only Mathlib's zeta function, irrationality,
finite sets, real powers, logarithms and eventual quantification.
-/

noncomputable section
set_option autoImplicit false
namespace OddZetaCount.Round50
open Filter Classical

theorem odd_cutoff_explicit :
    ∃ c : ℝ, (1730833924012 / 1000000000000 : ℝ) < c ∧
      ∀ᶠ s : ℕ in atTop, Odd s →
        c ≤ (((Finset.Icc 3 s).filter
          (fun m : ℕ => Odd m ∧ Irrational ((riemannZeta (m : ℂ)).re))).card : ℝ)
          * (Real.log (s : ℝ)) ^ ((1 : ℝ) / 3) / (s : ℝ) ^ ((2 : ℝ) / 3) := by
  obtain ⟨c, hc, he⟩ := counting_via_full_probes
  obtain ⟨k, hk⟩ := eventually_atTop.1 he
  refine ⟨c, hc, eventually_atTop.2 ⟨2*k+3, ?_⟩⟩
  intro s hs ho
  obtain ⟨j, hj⟩ := ho
  have h := hk (j-1) (by omega)
  rw [show 2*(j-1)+3 = s by omega] at h
  simpa only [normalizedCountRatio, oddZetaIrrationalCount, oddIndicesUpTo,
    Finset.filter_filter] using h

end OddZetaCount.Round50
