import OddZetaCount.Statement
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Counting from the irrationality of every positive odd zeta value above 1

This module isolates the exact input supplied by the external
`RiemannZetaValues.irrational_odd` theorem. It imports no external proof
and makes the dependence on that input explicit in every result.
The fixed-span proof of the bound by counting remains a separate argument.
-/

noncomputable section
set_option autoImplicit false

namespace OddZetaCount

open Filter

/-- The input is stated in the same complex-valued form as the external theorem. -/
theorem oddZetaIrrationalCount_eq_card_of_irrational_odd
    (hirr : ∀ n : ℕ, 0 < n → ∃ x : ℝ, Irrational x ∧ riemannZeta (2 * n + 1) = x)
    (s : ℕ) :
    oddZetaIrrationalCount s = (oddIndicesUpTo s).card := by
  classical
  unfold oddZetaIrrationalCount
  apply congrArg Finset.card
  apply Finset.filter_true_of_mem
  intro m hm
  obtain ⟨h3, _, ⟨n, rfl⟩⟩ := mem_oddIndicesUpTo.mp hm
  obtain ⟨x, hx, he⟩ := hirr n (by omega)
  push_cast
  rw [he, Complex.ofReal_re]
  exact hx

theorem oddZetaIrrationalCount_exact_of_irrational_odd
    (hirr : ∀ n : ℕ, 0 < n → ∃ x : ℝ, Irrational x ∧ riemannZeta (2 * n + 1) = x)
    (k : ℕ) :
    oddZetaIrrationalCount (2 * k + 3) = k + 1 := by
  rw [oddZetaIrrationalCount_eq_card_of_irrational_odd hirr, oddIndicesUpTo_card_odd]

/-- For large odd `s`, the exact count is at least `s/3`, so the normalized
ratio dominates `s^(1/3)/3`. -/
theorem normalizedCountRatio_tendsto_atTop_of_irrational_odd
    (hirr : ∀ n : ℕ, 0 < n → ∃ x : ℝ, Irrational x ∧ riemannZeta (2 * n + 1) = x) :
    Tendsto (fun k : ℕ => normalizedCountRatio (2 * k + 3)) atTop atTop := by
  have hnat : Tendsto (fun k : ℕ => 2 * k + 3) atTop atTop :=
    tendsto_atTop_mono (f := fun k : ℕ => k) (fun _ => by omega) tendsto_id
  have hs : Tendsto (fun k : ℕ => ((2 * k + 3 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hnat
  have hlog := Real.tendsto_log_atTop.comp hs
  have hpow := (tendsto_rpow_atTop (show 0 < (1 : ℝ) / 3 by norm_num)).comp hs
  refine tendsto_atTop.2 ?_
  intro b
  filter_upwards [hlog.eventually (eventually_ge_atTop 1),
    hpow.eventually (eventually_ge_atTop (3 * b))] with k hl hp
  let s : ℝ := ((2 * k + 3 : ℕ) : ℝ)
  change 1 ≤ Real.log s at hl
  change 3 * b ≤ s ^ ((1 : ℝ) / 3) at hp
  have hspos : 0 < s := by unfold s; positivity
  have hsle : s / 3 ≤ ((k + 1 : ℕ) : ℝ) := by
    unfold s
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) k]
  unfold normalizedCountRatio
  rw [oddZetaIrrationalCount_exact_of_irrational_odd hirr]
  apply (le_div_iff₀ (Real.rpow_pos_of_pos hspos ((2 : ℝ) / 3))).2
  calc
    b * s ^ ((2 : ℝ) / 3)
        ≤ (s ^ ((1 : ℝ) / 3) / 3) * s ^ ((2 : ℝ) / 3) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = s / 3 := by
      rw [div_mul_eq_mul_div, ← Real.rpow_add hspos]
      norm_num
    _ ≤ ((k + 1 : ℕ) : ℝ) := hsle
    _ ≤ ((k + 1 : ℕ) : ℝ) * Real.log s ^ ((1 : ℝ) / 3) :=
      le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hl (by norm_num))

theorem mainCountingStatement_of_irrational_odd
    (hirr : ∀ n : ℕ, 0 < n → ∃ x : ℝ, Irrational x ∧ riemannZeta (2 * n + 1) = x)
    (c : ℝ) : MainCountingStatement c :=
  ⟨c + 1, by linarith, (normalizedCountRatio_tendsto_atTop_of_irrational_odd hirr).eventually
    (eventually_ge_atTop (c + 1))⟩

theorem round50_mainCountingStatement_of_irrational_odd
    (hirr : ∀ n : ℕ, 0 < n → ∃ x : ℝ, Irrational x ∧ riemannZeta (2 * n + 1) = x) :
    MainCountingStatement (1730833924012 / 1000000000000) :=
  mainCountingStatement_of_irrational_odd hirr _

theorem fifteenPrime_mainCountingStatement_of_irrational_odd
    (hirr : ∀ n : ℕ, 0 < n → ∃ x : ℝ, Irrational x ∧ riemannZeta (2 * n + 1) = x) :
    MainCountingStatement (172553601 / 100000000) :=
  mainCountingStatement_of_irrational_odd hirr _

end OddZetaCount

#print axioms OddZetaCount.oddZetaIrrationalCount_exact_of_irrational_odd
#print axioms OddZetaCount.normalizedCountRatio_tendsto_atTop_of_irrational_odd
#print axioms OddZetaCount.round50_mainCountingStatement_of_irrational_odd
#print axioms OddZetaCount.fifteenPrime_mainCountingStatement_of_irrational_odd
