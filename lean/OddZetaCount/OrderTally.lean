import OddZetaCount.LatticeHeight

/-!
# Counting the orders of distinct Taylor terms

Group an injective selection by the direction vector used at each order.
Inside every group the selected Taylor orders must be distinct. The
Cauchy estimate below retains the term -R/2 for the prime sum.
-/

set_option autoImplicit false
namespace OddZetaCount.FixedSpan
open Finset

lemma orders_distinct_lower {ι : Type*} (s : Finset ι) (w : ι → ℕ)
    (hinj : Set.InjOn w s) :
    s.card * (s.card - 1) ≤ 2 * ∑ i ∈ s, w i := by
  classical
  suffices ∀ t : Finset ℕ, t.card * (t.card - 1) ≤ 2 * ∑ i ∈ t, i by
    have h := this (s.image w)
    rwa [card_image_of_injOn hinj, sum_image hinj] at h
  intro t
  induction t using Finset.strongInductionOn with
  | _ t ih =>
    by_cases ht : t.Nonempty
    · let a := t.max' ht
      have ha : a ∈ t := max'_mem t ht
      have hsub : t.erase a ⊆ range a := by
        intro j hj
        obtain ⟨hne, hj⟩ := mem_erase.mp hj
        exact mem_range.mpr (lt_of_le_of_ne (le_max' t j hj) hne)
      have hc := card_le_card hsub
      rw [card_range] at hc
      have h := ih _ (erase_ssubset ha)
      rw [← card_erase_add_one ha, ← sum_erase_add _ _ ha, Nat.add_sub_cancel]
      rw [Nat.mul_sub_left_distrib, mul_one] at h
      rw [add_mul,one_mul]
      omega
    · simp [not_nonempty_iff_eq_empty.mp ht]

lemma orders_distinct_real {ι : Type*} (s : Finset ι) (w : ι → ℕ)
    (hinj : Set.InjOn w s) :
    (s.card : ℝ)^2 ≤ 2 * (∑ i ∈ s, (w i : ℝ)) + s.card := by
  have h := orders_distinct_lower s w hinj
  have h' : s.card^2 ≤ 2 * (∑ i ∈ s, w i) + s.card := by
    rw [Nat.mul_sub_left_distrib, mul_one] at h
    rw [sq]
    omega
  exact_mod_cast h'

/-- At most `slots` distinct terms are available at any given order. -/
lemma orders_uniform_capacity {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a : ι → κ) (w : ι → ℕ) (hinj : Function.Injective fun i => (a i, w i)) :
    (Fintype.card ι : ℝ)^2 ≤
      (Fintype.card κ : ℝ) * (2 * ∑ i, (w i : ℝ) + (Fintype.card ι : ℝ)) := by
  classical
  let s (k : κ) := univ.filter (fun i => a i = k)
  let r (k : κ) := ((s k).card : ℝ)
  have hr : (∑ k, r k) = (Fintype.card ι : ℝ) := by
    simpa [r,s] using
      (Finset.sum_fiberwise (univ : Finset ι) a (fun _ => (1 : ℝ)))
  have hw : (∑ k, ∑ i ∈ s k, (w i : ℝ)) = ∑ i, (w i : ℝ) :=
    Finset.sum_fiberwise univ a _
  have hsum : ∑ k, r k ^ 2 ≤ 2 * ∑ i, (w i : ℝ) + (Fintype.card ι : ℝ) := by
    rw [← hr, ← hw, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply sum_le_sum
    intro k _
    apply orders_distinct_real
    intro i hi j hj hij
    exact hinj (Prod.ext ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm) hij)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset κ) (fun _ => (1 : ℝ)) r
  simp only [one_mul, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one,hr] at hcs
  exact hcs.trans (mul_le_mul_of_nonneg_left hsum (by positivity))

end OddZetaCount.FixedSpan
