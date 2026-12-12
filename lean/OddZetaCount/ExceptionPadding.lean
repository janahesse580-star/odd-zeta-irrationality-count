import OddZetaCount.Statement
import Mathlib.Data.Finset.Sort

/-!
# Choosing the elimination indices

The prescribed number r may be larger than the actual number of
irrational values. Extend the exceptional set inside the allowed odd
indices and enumerate the result in increasing order.
-/

noncomputable section
set_option autoImplicit false

namespace OddZetaCount

theorem exists_exception_padding {k r : ℕ}
    (hcount : oddZetaIrrationalCount (2 * k + 3) ≤ r) (hr : r ≤ k + 1) :
    ∃ idx : Fin r → ℕ, StrictMono idx ∧
      (∀ i, idx i ∈ oddIndicesUpTo (2 * k + 3)) ∧
      ∀ m ∈ oddIndicesUpTo (2 * k + 3),
        Irrational (riemannZeta (m : ℂ)).re → ∃ i, idx i = m := by
  classical
  let S := oddIndicesUpTo (2 * k + 3)
  let E := S.filter (fun m : ℕ => Irrational (riemannZeta (m : ℂ)).re)
  have hES : E ⊆ S := Finset.filter_subset _ _
  have hrS : r ≤ S.card := (oddIndicesUpTo_card_odd k).symm ▸ hr
  obtain ⟨D, hED, hDS, hD⟩ := Finset.exists_subsuperset_card_eq hES hcount hrS
  refine ⟨D.orderEmbOfFin hD, (D.orderEmbOfFin hD).strictMono,
    fun i => hDS (D.orderEmbOfFin_mem hD i), ?_⟩
  intro m hm hi
  change m ∈ Set.range (D.orderEmbOfFin hD)
  rw [D.range_orderEmbOfFin hD]
  exact hED (Finset.mem_filter.mpr ⟨hm, hi⟩)

private lemma finite_rational_denominator (T : Finset ℕ) (x : ℕ → ℝ)
    (hx : ∀ m ∈ T, ¬ Irrational (x m)) :
    ∃ D : ℕ, 0 < D ∧ ∀ m ∈ T, ∃ z : ℤ, (D : ℝ) * x m = z := by
  induction T using Finset.induction_on with
  | empty => exact ⟨1, Nat.one_pos, by simp⟩
  | @insert a S _ ih =>
    obtain ⟨D, hD, hclear⟩ := ih (fun m hm => hx m (Finset.mem_insert_of_mem hm))
    obtain ⟨q, hq⟩ := exists_rat_of_not_irrational (hx a (Finset.mem_insert_self _ _))
    have hcast : (q.den : ℝ) * (q : ℝ) = (q.num : ℝ) := by
      exact_mod_cast q.den_mul_eq_num
    refine ⟨D * q.den, Nat.mul_pos hD q.den_pos, ?_⟩
    intro m hm
    rcases Finset.mem_insert.mp hm with rfl | hmem
    · refine ⟨(D : ℤ) * q.num, ?_⟩
      rw [hq, Nat.cast_mul, mul_assoc, hcast, Int.cast_mul, Int.cast_natCast]
    · obtain ⟨z, hz⟩ := hclear m hmem
      refine ⟨(q.den : ℤ) * z, ?_⟩
      rw [Nat.cast_mul, mul_comm (D : ℝ), mul_assoc, hz, Int.cast_mul, Int.cast_natCast]

/-- The same ordered indices admit a common positive denominator for
every remaining odd zeta value. It is chosen before the auxiliary
parameter of the probe family. -/
theorem exists_exception_padding_denominator {k r : ℕ}
    (hcount : oddZetaIrrationalCount (2 * k + 3) ≤ r) (hr : r ≤ k + 1) :
    ∃ (idx : Fin r → ℕ) (D : ℕ), StrictMono idx ∧
      (∀ i, idx i ∈ oddIndicesUpTo (2 * k + 3)) ∧
      (∀ m ∈ oddIndicesUpTo (2 * k + 3),
        Irrational (riemannZeta (m : ℂ)).re → ∃ i, idx i = m) ∧
      0 < D ∧ ∀ m ∈ oddIndicesUpTo (2 * k + 3), m ∉ Set.range idx →
        ∃ z : ℤ, (D : ℝ) * (riemannZeta (m : ℂ)).re = z := by
  classical
  obtain ⟨idx, hmono, hidx, hcov⟩ := exists_exception_padding hcount hr
  let T := (oddIndicesUpTo (2 * k + 3)).filter (fun m => m ∉ Set.range idx)
  have hx : ∀ m ∈ T, ¬ Irrational (riemannZeta (m : ℂ)).re := by
    intro m hm hi
    obtain ⟨hs, hn⟩ := Finset.mem_filter.mp hm
    exact hn (hcov m hs hi)
  obtain ⟨D, hD, hclear⟩ :=
    finite_rational_denominator T (fun m : ℕ => (riemannZeta (m : ℂ)).re) hx
  exact ⟨idx, D, hmono, hidx, hcov, hD, fun m hm hn =>
    hclear m (Finset.mem_filter.mpr ⟨hm, hn⟩)⟩

end OddZetaCount
