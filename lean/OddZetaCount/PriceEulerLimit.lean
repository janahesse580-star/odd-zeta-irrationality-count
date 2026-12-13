import OddZetaCount.PriceTransfer
import OddZetaCount.PriceEulerTail
import OddZetaCount.FirstMomentTail

/-!
# Untruncated Euler-weighted densities

Removing the finite cutoff in the independent Euler weights gives the
precise residual constant used by the greedy interpolation. This works
for every divisibility mask on a subset of the first 100000 integers.
-/

noncomputable section
set_option autoImplicit false

namespace OddZetaCount.PriceCubic

open Filter Round50 Finset

lemma through_prime : ∀ p ∈ through, p.Prime :=
  fun _ hp => (Nat.mem_primesBelow.mp hp).2

lemma full_split {N : ℕ} (hN : 100001 ≤ N) :
    (Nat.primesBelow N).filter (fun p => p ∉ capPrimes8.toFinset) =
      beyond N ∪ extraPrimes := by
  have hsmall : ∀ p ∈ capPrimes8, p ≤ 19 := by decide
  have hall : ∀ p : Fin 20, p.val.Prime → p.val ∈ capPrimes8 := by decide
  ext p
  simp only [beyond, extraPrimes, through, mem_filter, Finset.mem_sdiff, mem_union,
    List.mem_toFinset, Nat.mem_primesBelow]
  constructor
  · rintro ⟨⟨hpN,hp⟩,hn⟩
    have hp19 : 19 < p := by
      by_contra! h
      exact hn (hall ⟨p,by omega⟩ hp)
    by_cases h : p < 100001
    · exact .inr ⟨⟨h,hp⟩,hp19⟩
    · exact .inl ⟨⟨hpN,hp⟩, fun hm => h hm.1⟩
  · rintro (⟨⟨hpN,hp⟩,hn⟩|⟨⟨hpN,hp⟩,h19⟩)
    · exact ⟨⟨hpN,hp⟩, fun hm => hn ⟨lt_of_le_of_lt (hsmall p hm) (by norm_num),hp⟩⟩
    · exact ⟨⟨hpN.trans_le hN,hp⟩, fun hm => not_le_of_gt h19 (hsmall p hm)⟩

lemma residual_limit :
    Tendsto (fun N => primeAverage (beyond N)) atTop (nhds residual) := by
  have he : primeAverage extraPrimes = eulerMoment extraPrimes 1 := by
    refine prod_congr rfl fun p _ => ?_
    rw [zpow_one]
    ring
  have ht := tailZ8_eulerProduct.div_const (eulerMoment extraPrimes 1)
  refine ht.congr' ?_
  filter_upwards [eventually_ge_atTop 100001] with N hN
  have hd : Disjoint (beyond N) extraPrimes := by
    refine disjoint_left.mpr fun p hp hp' => ?_
    exact (Finset.mem_sdiff.mp hp).2 (mem_filter.mp hp').1
  rw [full_split hN, prod_union hd]
  change primeAverage (beyond N) * primeAverage extraPrimes /
    eulerMoment extraPrimes 1 = primeAverage (beyond N)
  rw [he, mul_div_cancel_right₀ _ (eulerMoment_pos prime_lower).ne']

lemma fiber_subset {P M : Finset ℕ} {t : ℝ} (ht : t ≤ 1) (B : ℕ) :
    maskFiber P M t B ⊆ Icc 1 B := by
  have hb : ⌊t * (B : ℝ)⌋₊ ≤ B := by
    have hl := Nat.floor_mono (mul_le_of_le_one_left (Nat.cast_nonneg B) ht)
    simpa using hl
  intro m hm
  obtain ⟨hl,hu⟩ := mem_Icc.mp (mem_filter.mp hm).1
  exact mem_Icc.mpr ⟨hl,hu.trans hb⟩

/-- Residual Euler-weighted moments over the masked interval (0,t]. -/
theorem omitted_fiber_limit {P M : Finset ℕ} (hP : P ⊆ through) (hM : M ⊆ P)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) {k : ℕ} (hk : k ≤ 2) :
    Tendsto (fun B : ℕ =>
      (∑ m ∈ maskFiber P M t B, omitted m * (m : ℝ)^k) / (B : ℝ)^(k+1))
      atTop (nhds (residual * fiberTerm P M t k)) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  have hthird : 0 < ε / 3 := by positivity
  obtain ⟨n,hn⟩ := exists_nat_gt (1 / (ε / 3) + 1)
  have hL := residual_limit.mul_const (fiberTerm P M t k)
  obtain ⟨N,hNL,hN,hnN⟩ := ((Metric.tendsto_nhds.mp hL _ hthird).and
    ((eventually_ge_atTop 100001).and (eventually_ge_atTop n))).exists
  have hNp : ∀ p ∈ beyond N, p.Prime :=
    fun _ hp => (Nat.mem_primesBelow.mp (Finset.mem_sdiff.mp hp).1).2
  have hd : Disjoint (beyond N) P :=
    disjoint_left.mpr fun _ hp h => (Finset.mem_sdiff.mp hp).2 (hP h)
  have hNm := finite_prime_limit hNp (fun p hp => through_prime p (hP hp)) hM hd ht hk
  have hN' : (100001 : ℝ) ≤ N := by exact_mod_cast hN
  have hnN' : (n : ℝ) ≤ N := by exact_mod_cast hnN
  have htail : 1 / ((N : ℝ) - 1) < ε / 3 := by
    have hq : 1 / (ε / 3) < (N : ℝ) - 1 := by linarith
    rw [div_lt_iff₀ (by linarith : 0 < (N : ℝ) - 1), mul_comm]
    exact (div_lt_iff₀ hthird).mp hq
  filter_upwards [eventually_gt_atTop (0 : ℕ), Metric.tendsto_nhds.mp hNm _ hthird]
    with B hB hnear
  obtain ⟨hlo,hhi⟩ := omitted_sum_error hB (fiber_subset (P := P) (M := M) ht1 B) hN k
  rw [Real.dist_eq, abs_lt] at hNL hnear ⊢
  constructor <;> linarith only [hlo,hhi,htail,hNL.1,hNL.2,hnear.1,hnear.2,hε]

end OddZetaCount.PriceCubic
