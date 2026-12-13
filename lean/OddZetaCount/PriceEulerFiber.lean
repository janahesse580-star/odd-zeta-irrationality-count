import OddZetaCount.PriceExpectation
import OddZetaCount.WeightedMask

/-!
# Finite Euler weights on divisibility masks

For a fixed mask M on P and a finite set of further primes R disjoint
from P, multiplication by the omitted Euler product changes the
power-weighted density by the factor ∏(1-1/p²) over R.
-/

noncomputable section
set_option autoImplicit false

namespace OddZetaCount.PriceCubic

open Finset Round50 Filter

def maskFiber (P M : Finset ℕ) (t : ℝ) (B : ℕ) :=
  (Icc 1 ⌊t * B⌋₊).filter (fun m => ∀ p ∈ P, p ∣ m ↔ p ∈ M)

def primeWeight (R : Finset ℕ) (m : ℕ) : ℝ :=
  ∏ p ∈ R, (1 - if p ∣ m then 1 / (p : ℝ) else 0)

def primeAverage (R : Finset ℕ) : ℝ := ∏ p ∈ R, (1 - 1 / (p : ℝ)^2)

def fiberTerm (P M : Finset ℕ) (t : ℝ) (k : ℕ) : ℝ :=
  t ^ (k + 1) / ((k : ℝ) + 1) * prob P M

lemma fiber_insert {P M : Finset ℕ} {p : ℕ} (hp : p ∉ P) (t : ℝ) (B : ℕ) :
    (maskFiber P M t B).filter (fun m => p ∣ m) =
      maskFiber (insert p P) (insert p M) t B := by
  ext m
  simp only [maskFiber, mem_filter]
  constructor
  · rintro ⟨⟨hb, h⟩, hd⟩
    refine ⟨hb, ?_⟩
    intro i hi
    rcases mem_insert.mp hi with rfl|hi
    · exact iff_of_true hd (mem_insert_self _ _)
    · have hne : i ≠ p := fun he => hp (he ▸ hi)
      simpa only [mem_insert, hne, false_or] using h i hi
  · rintro ⟨hb,h⟩
    refine ⟨⟨hb, ?_⟩, (h p (mem_insert_self _ _)).mpr (mem_insert_self _ _)⟩
    intro i hi
    have hne : i ≠ p := fun he => hp (he ▸ hi)
    simpa only [mem_insert, hne, false_or] using h i (mem_insert_of_mem hi)

lemma fiberTerm_insert {P M : Finset ℕ} {p : ℕ} (hp : p ∉ P) (hMP : M ⊆ P)
    (t : ℝ) (k : ℕ) :
    fiberTerm (insert p P) (insert p M) t k = (1 / (p : ℝ)) * fiberTerm P M t k := by
  have hn : p ∉ M := fun h => hp (hMP h)
  have he : insert p P \ insert p M = P \ M := by
    ext i
    rw [Finset.mem_sdiff, Finset.mem_sdiff, mem_insert, mem_insert]
    by_cases h : i = p
    · subst i
      simp [hp]
    · simp [h]
  unfold fiberTerm prob
  rw [he, prod_insert hn]
  ring

lemma primeWeight_split {P M R : Finset ℕ} {p : ℕ} (hp : p ∉ P) (hR : p ∉ R)
    (t : ℝ) (k B : ℕ) :
    (∑ m ∈ maskFiber P M t B, primeWeight (insert p R) m * (m : ℝ)^k) =
      (∑ m ∈ maskFiber P M t B, primeWeight R m * (m : ℝ)^k) -
      (1 / (p : ℝ)) * ∑ m ∈ maskFiber (insert p P) (insert p M) t B,
        primeWeight R m * (m : ℝ)^k := by
  rw [← fiber_insert hp, sum_filter, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun m _ => ?_
  unfold primeWeight
  rw [prod_insert hR]
  split <;> ring

theorem finite_prime_limit {R P M : Finset ℕ} (hR : ∀ p ∈ R, p.Prime)
    (hP : ∀ p ∈ P, p.Prime) (hMP : M ⊆ P) (hdis : Disjoint R P)
    {t : ℝ} (ht : 0 ≤ t) {k : ℕ} (hk : k ≤ 2) :
    Tendsto (fun B : ℕ =>
      (∑ m ∈ maskFiber P M t B, primeWeight R m * (m : ℝ)^k) / (B : ℝ)^(k+1))
      atTop (nhds (primeAverage R * fiberTerm P M t k)) := by
  induction R using Finset.induction_on generalizing P M with
  | empty =>
    simpa only [primeAverage, primeWeight, prod_empty, one_mul, fiberTerm, prob,
      maskFiber, mul_assoc] using mask_multiples_pow_div_tendsto hMP hP ht hk
  | @insert p R hpR ih =>
    obtain ⟨hp, hrest⟩ := disjoint_insert_left.mp hdis
    have hR' : ∀ q ∈ R, q.Prime := fun q hq => hR _ (mem_insert_of_mem hq)
    have hP' : ∀ q ∈ insert p P, q.Prime := by
      intro q hq
      rcases mem_insert.mp hq with rfl|h
      · exact hR _ (mem_insert_self _ _)
      · exact hP q h
    have hd : Disjoint R (insert p P) := disjoint_insert_right.mpr ⟨hpR,hrest⟩
    have h1 := ih hR' hP hMP hrest
    have h2 := ih hR' hP' (insert_subset_insert p hMP) hd
    have h := h1.sub (h2.const_mul (1 / (p : ℝ)))
    rw [fiberTerm_insert hp hMP] at h
    have hid : primeAverage (insert p R) * fiberTerm P M t k =
        primeAverage R * fiberTerm P M t k - 1 / (p : ℝ) *
          (primeAverage R * (1 / (p : ℝ) * fiberTerm P M t k)) := by
      unfold primeAverage
      rw [prod_insert hpR]
      ring
    rw [hid]
    exact h.congr fun B => by rw [primeWeight_split hp hpR, sub_div, mul_div_assoc]

end OddZetaCount.PriceCubic
