import OddZetaCount.AllPrices
import OddZetaCount.RankWindow
import OddZetaCount.GridProbe

/-! # The full-grid Casoratian window from the actual loss inequality -/

noncomputable section
set_option autoImplicit false
namespace OddZetaCount.Round50
open FixedSpan RankAllocation

lemma Covers.image {k B : ℕ} {idx : Fin (removed B) → ℕ} (hcov : Covers k B idx) :
    ∀ i ∈ oddIndicesUpTo (2*k+3), Irrational (riemannZeta (i : ℂ)).re →
      i ∈ Finset.univ.image idx := by
  intro i hi hirr
  obtain ⟨j, hj⟩ := hcov.2.2.1 i hi hirr
  exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩

theorem loss_grid {k B n H L D : ℕ} {idx : Fin (removed B) → ℕ}
    (hcov : Covers k B idx) (hl : LossBound B 0 idx)
    (hu : 0 < dim B) (huc : dim B ≤ (scales B).card) (hB : ∀ b ∈ scales B, 2 ≤ b)
    (hH : B ≤ H) (hn : 4*(2*k+3)+3*(∑ b ∈ scales B, b.totient) ≤ n)
    (hz : (∑ b ∈ scales B, b.totient) ≤ 4*dim B*B)
    (hp : 3*B*(n+2*L) ≤ H*(2*k+3))
    (hd : dim B*D + 2*(3*B*(n+2*L)) ≤
      (∑ b ∈ scales B, b.totient)*(n+2*L) + 2*(H*(2*k+3))) :
    ∀ P, Eliminates (scales B) idx P → (∃ b ∈ scales B, P b ≠ 0) →
      gridWindow (scales B) P n (2*k+3) H L D := by
  intro P he hne
  have hexp (i : Fin (removed B)) : 0 < idx i := by
    have h₃ := (Finset.mem_Icc.mp (Finset.mem_filter.mp (hcov.2.1 i)).1).1
    omega
  have huB : dim B ≤ B := huc.trans (capScales_card_le _ _ _)
  have hk := tuple_rank_le hB hcov.1 hexp he hne (u := dim B) (Nat.sub_add_cancel huc)
  let J := (scales B).filter fun d => combinedPoly (scales B) P d ≠ 0
  have hj : ∑ d ∈ J, d.totient ≤ ∑ d ∈ scales B, d.totient :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
  refine rank_window hu huB hk (hk.trans (huB.trans hH)) hn hz hj ?_ hp hd
  apply active_inequality hu
  simpa only [Nat.cast_sum, mul_zero, add_zero, J] using hl P he hne

end OddZetaCount.Round50

#print axioms OddZetaCount.Round50.loss_grid
