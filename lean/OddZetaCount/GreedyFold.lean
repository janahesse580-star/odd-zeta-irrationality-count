import OddZetaCount.PriceTransfer

/-!
# The state of the descending greedy allocation

At the step for m, all strictly larger indices have their final prices.
The other indices have not been touched. This identifies the original
list fold with the residual capacity on each row at that step.
-/

noncomputable section
set_option autoImplicit false

namespace OddZetaCount.PriceCubic

open Finset RankAllocation Round50

private lemma fold_outside (S : Finset ℕ) (B : ℕ) (v : ℕ → ℝ) (L : ℝ)
    (l : List ℕ) (g : ℕ → ℝ) {i : ℕ} (hi : i ∉ l) :
    l.foldl (greedyStep S B v L) g i = g i := by
  induction l generalizing g with
  | nil => rfl
  | cons j l ih =>
    simp only [List.mem_cons, not_or] at hi
    rw [List.foldl_cons, ih _ hi.2, greedyStep, ite_eq_right hi.1]

theorem greedyPrice_step {S : Finset ℕ} {B m : ℕ} (v : ℕ → ℝ) (L : ℝ) (hm : m ∈ S) :
    greedyPrice S B v L m =
      greedyAt S B v (fun i => if m < i then greedyPrice S B v L i else 0) L m := by
  have hmem : m ∈ S.sort (· ≥ ·) := by simpa using hm
  obtain ⟨before, after, hl⟩ := List.append_of_mem hmem
  have hsort := S.sortedGT_sort.pairwise
  rw [hl, List.pairwise_append, List.pairwise_cons] at hsort
  have hbefore : ∀ i ∈ before, m < i :=
    fun i hi => hsort.2.2 i hi m List.mem_cons_self
  have hafter : ∀ i ∈ after, i < m := hsort.2.1.1
  let g := before.foldl (greedyStep S B v L) 0
  have hfull : greedyPrice S B v L = (m :: after).foldl (greedyStep S B v L) g := by
    rw [greedyPrice, hl, List.foldl_append]
  have hg : g = fun i => if m < i then greedyPrice S B v L i else 0 := by
    funext i
    by_cases hi : m < i
    · rw [ite_eq_left hi, hfull]
      exact (fold_outside S B v L _ _ (show i ∉ m :: after by
        rw [List.mem_cons]
        exact not_or.mpr ⟨hi.ne', fun h => not_lt_of_ge hi.le (hafter i h)⟩)).symm
    · rw [ite_eq_right hi]
      exact fold_outside S B v L before 0 (fun h => hi (hbefore i h))
  have hn : m ∉ after := fun h => (lt_irrefl m) (hafter m h)
  calc
    _ = greedyAt S B v g L m := by
      rw [hfull, List.foldl_cons, fold_outside S B v L after _ hn, greedyStep, ite_eq_left rfl]
    _ = _ := by rw [hg]

/-- A row is charged only by the sources already visited. -/
def previousSources (S : Finset ℕ) (m d : ℕ) :=
  (sources S d).filter (fun i => m < i)

lemma previous_room (S : Finset ℕ) (m d : ℕ) (v g : ℕ → ℝ) :
    room S v (fun i => if m < i then g i else 0) m d =
      v d - ∑ i ∈ previousSources S m d, g i := by
  have he : ((sources S d).erase m).filter (fun i => m < i) = previousSources S m d := by
    ext i
    simp only [previousSources, mem_filter, mem_erase]
    exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨h.2.ne', h.1⟩, h.2⟩⟩
  rw [room, ← sum_filter, he]

lemma le_greedyPrice_iff {S : Finset ℕ} {B m : ℕ} (v : ℕ → ℝ) (L a : ℝ)
    (hm : m ∈ S) (hb : B < 6*m) :
    a ≤ greedyPrice S B v L m ↔ a ≤ L ∧ ∀ d ∈ S, m ∈ sources S d →
      a ≤ v d - ∑ i ∈ previousSources S m d, greedyPrice S B v L i := by
  rw [greedyPrice_step v L hm, greedyAt, ite_eq_left hb]
  constructor
  · intro ha
    refine ⟨ha.trans (min'_le _ _ (mem_insert_self _ _)), ?_⟩
    intro d hd hsrc
    rw [← previous_room]
    exact ha.trans (min'_le _ _ (mem_insert_of_mem (mem_image_of_mem _
      (mem_filter.mpr ⟨hd, hsrc⟩))))
  · rintro ⟨ha, hd⟩
    apply le_min'
    intro b hb'
    rcases mem_insert.mp hb' with h | h
    · exact h.symm ▸ ha
    · obtain ⟨d, h', rfl⟩ := mem_image.mp h
      rw [previous_room]
      exact hd d (mem_filter.mp h').1 (mem_filter.mp h').2

theorem barePrice_small {B m : ℕ} (i : priceNodes) (hm : m ∈ scales B)
    (hb : 6*m ≤ B) : barePrice B i m = 0 := by
  rw [barePrice, greedyPrice_step _ _ hm, greedyAt, ite_eq_right (not_lt.mpr hb)]

end OddZetaCount.PriceCubic
