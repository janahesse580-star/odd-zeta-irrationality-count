import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Interval

/-!
# Target Statements for Odd Zeta Irrationality Counting

Locks the exact target theorem signatures directly against Mathlib's standard
`riemannZeta` (`Mathlib.NumberTheory.LSeries.RiemannZeta`) and `Irrational`
(`Mathlib.NumberTheory.Real.Irrational`).
-/

noncomputable section
set_option autoImplicit false

namespace OddZetaCount

open Classical in
/-- The finite set of odd integers `{3, 5, ..., s}` for any `s : ℕ`. -/
def oddIndicesUpTo (s : ℕ) : Finset ℕ :=
  (Finset.Icc 3 s).filter Odd

/-- `N_s`: the number of irrational values among `ζ(3), ζ(5), ..., ζ(s)`. -/
def oddZetaIrrationalCount (s : ℕ) : ℕ :=
  open Classical in
  ((oddIndicesUpTo s).filter (fun m : ℕ => Irrational ((riemannZeta (m : ℂ)).re))).card

/-- The normalized counting ratio `N_s * (log s)^(1/3) / s^(2/3)`. -/
def normalizedCountRatio (s : ℕ) : ℝ :=
  (oddZetaIrrationalCount s : ℝ) * (Real.log (s : ℝ)) ^ ((1 : ℝ) / 3) /
    (s : ℝ) ^ ((2 : ℝ) / 3)

/-- The main asymptotic lower bound of `advances/paper.tex` (Theorem 1):
`liminf_{s → ∞, s odd} N_s (log s)^(1/3) / s^(2/3) > c`. -/
def MainCountingStatement (c : ℝ) : Prop :=
  ∃ c' : ℝ, c < c' ∧
    ∀ᶠ k : ℕ in Filter.atTop, c' ≤ normalizedCountRatio (2 * k + 3)

lemma mem_oddIndicesUpTo {s m : ℕ} :
    m ∈ oddIndicesUpTo s ↔ 3 ≤ m ∧ m ≤ s ∧ Odd m := by
  simp [oddIndicesUpTo, and_assoc]

lemma oddIndicesUpTo_card_odd (k : ℕ) :
    (oddIndicesUpTo (2 * k + 3)).card = k + 1 := by
  have h : oddIndicesUpTo (2 * k + 3) = (Finset.range (k + 1)).image (fun j => 2 * j + 3) := by
    ext m
    simp only [mem_oddIndicesUpTo, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨h3, hle, ⟨j, rfl⟩⟩
      refine ⟨j - 1, ?_, ?_⟩ <;> omega
    · rintro ⟨j, hj, rfl⟩
      exact ⟨by omega, by omega, ⟨j + 1, by ring⟩⟩
  rw [h, Finset.card_image_of_injective]
  · simp
  · intro a b hab
    dsimp only at hab
    omega

lemma oddZetaIrrationalCount_mono {s₁ s₂ : ℕ} (h : s₁ ≤ s₂) :
    oddZetaIrrationalCount s₁ ≤ oddZetaIrrationalCount s₂ := by
  classical
  unfold oddZetaIrrationalCount
  apply Finset.card_le_card
  intro m hm
  simp only [Finset.mem_filter, mem_oddIndicesUpTo] at hm ⊢
  exact ⟨⟨hm.1.1, hm.1.2.1.trans h, hm.1.2.2⟩, hm.2⟩

end OddZetaCount
