import OddZetaCount.PriceCombined

/-!
# Exact type probabilities

The ordinary Bernoulli probability on the stripped factor and the
Jacobian of the power-of-two and power-of-three scaling recover the
rational probability of each truncated type.
-/

noncomputable section
set_option autoImplicit false

namespace OddZetaCount.PriceCubic

open Finset

lemma prob_pair {P Q M A : Finset ℕ} (hM : M ⊆ P) (hA : A ⊆ Q) (hd : Disjoint P Q) :
    prob (P ∪ Q) (M ∪ A) = prob P M * prob Q A := by
  have hdiff : (P ∪ Q) \ (M ∪ A) = (P \ M) ∪ (Q \ A) := by
    ext p
    rw [mem_sdiff, mem_union, mem_union, mem_union, mem_sdiff, mem_sdiff]
    have h1 : p ∈ P → p ∉ A := fun h h' => disjoint_left.mp hd h (hA h')
    have h2 : p ∈ Q → p ∉ M := fun h h' => disjoint_left.mp hd (hM h') h
    tauto
  have hres : Disjoint (P \ M) (Q \ A) := hd.mono sdiff_subset sdiff_subset
  unfold prob
  rw [hdiff, prod_union (hd.mono hM hA), prod_union hres]
  ring

variable {k : ℕ}

lemma prob_excluded (p : ℕ) (i : Fin (k+1)) :
    prob (excluded p i) ∅ = if i.val < k then 1 - 1 / (p : ℝ) else 1 := by
  unfold excluded
  split <;> simp [prob]

lemma prob_type (z : PriceType k) :
    prob (typePrimes z) z.2.2.val / (scaleDiv z : ℝ) = (typeDensity z : ℝ) := by
  have h23 : Disjoint (excluded 2 z.1) (excluded 3 z.2.1) := by
    refine disjoint_left.mpr fun p hp hq => ?_
    exact (by decide : (2 : ℕ) ≠ 3) ((mem_excluded.mp hp).2.symm.trans (mem_excluded.mp hq).2)
  have hd : Disjoint (excluded 2 z.1 ∪ excluded 3 z.2.1) sixPrimes := by
    refine disjoint_left.mpr fun p hp hs => ?_
    have h5 := (six_spec p hs).2.1
    rcases mem_union.mp hp with h|h
    · have := (mem_excluded.mp h).2
      omega
    · have := (mem_excluded.mp h).2
      omega
  have he := prob_pair (empty_subset _) (mem_powerset.mp z.2.2.property) hd
  have hf := prob_pair (empty_subset _) (empty_subset _) h23
  rw [empty_union] at he hf
  rw [typePrimes,he,hf,prob_excluded,prob_excluded]
  unfold typeDensity orderDensity scaleDiv prob
  by_cases h2 : z.1.val < k <;> by_cases h3 : z.2.1.val < k <;>
    simp only [h2, h3, ↓reduceIte] <;> push_cast <;> ring

lemma prob_combined (z : PriceType k) {A : Finset ℕ} (hA : A ∈ extraPrimes.powerset) :
    prob (typePrimes z ∪ extraPrimes) (z.2.2.val ∪ A) / (scaleDiv z : ℝ) =
      prob extraPrimes A * (typeDensity z : ℝ) := by
  rw [prob_pair (typeMask_sub z) (mem_powerset.mp hA) (type_disjoint z), ← prob_type]
  ring

end OddZetaCount.PriceCubic
