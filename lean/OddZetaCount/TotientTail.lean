import OddZetaCount.FullGridRank
import Mathlib.Data.Nat.Factorization.Basic

/-!
# Removing the truncation in totient moments

For every set of scales in [2,B] the normalized k-th moment changes by
at most k/(N-1) when all prime factors at least N are omitted. The proof
uses finite sums throughout and is uniform in B and in the choice of scales.
-/

noncomputable section
set_option autoImplicit false
namespace OddZetaCount

open Finset

private lemma tail_factor_bounds (D : Finset ℕ) (hD : ∀ p ∈ D, 2 ≤ p) :
    0 ≤ (∏ p ∈ D, (1 - 1 / (p : ℝ))) ∧
    (∏ p ∈ D, (1 - 1 / (p : ℝ))) ≤ 1 ∧
    1 - (∏ p ∈ D, (1 - 1 / (p : ℝ))) ≤ ∑ p ∈ D, 1 / (p : ℝ) := by
  induction D using Finset.induction_on with
  | empty => simp
  | @insert p S hps ih =>
    obtain ⟨h0, h1, h2⟩ := ih (fun q hq => hD q (mem_insert_of_mem hq))
    have hp : (2 : ℝ) ≤ p := by exact_mod_cast hD p (mem_insert_self _ _)
    have hi : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp
    have hn : 0 ≤ 1 / (p : ℝ) := by positivity
    rw [prod_insert hps, sum_insert hps]
    refine ⟨mul_nonneg (by linarith) h0, ?_, ?_⟩
    · exact (mul_le_of_le_one_left h0 (by linarith : 1 - 1 / (p : ℝ) ≤ 1)).trans h1
    · linarith only [h2, mul_le_mul_of_nonneg_left h1 hn]

/-- A single masked weight differs from the full totient by contributions
from omitted prime divisors. Here the majorant includes composite divisors
as well, to make the subsequent summation elementary. -/
theorem totient_pow_tail {m B N : ℕ} (hm : 0 < m) (hmB : m ≤ B) (k : ℕ) :
    0 ≤ ((m : ℝ) * (maskFactor (Nat.primesBelow N).toList m : ℝ)) ^ k -
        (Nat.totient m : ℝ) ^ k ∧
    ((m : ℝ) * (maskFactor (Nat.primesBelow N).toList m : ℝ)) ^ k -
        (Nat.totient m : ℝ) ^ k ≤
      ((B : ℝ) ^ k * k) * ∑ p ∈ Icc N B, if p ∣ m then 1 / (p : ℝ) else 0 := by
  let M := (Nat.primesBelow N).filter (fun p => p ∣ m)
  let D := m.primeFactors \ M
  let w := (m : ℝ) * (maskFactor (Nat.primesBelow N).toList m : ℝ)
  let t := ∏ p ∈ D, (1 - 1 / (p : ℝ))
  have hM : M ⊆ m.primeFactors := by
    intro p hp
    obtain ⟨hpN, hpm⟩ := mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨(Nat.mem_primesBelow.mp hpN).2, hpm, hm.ne'⟩
  have hfac : (maskFactor (Nat.primesBelow N).toList m : ℝ) =
      ∏ p ∈ M, (1 - 1 / (p : ℝ)) := by
    simp [maskFactor, M]
  have hsplit : (Nat.totient m : ℝ) = w * t := by
    have h : ((Nat.totient m : ℚ) : ℝ) =
        (((m : ℚ) * ∏ p ∈ m.primeFactors, (1 - (p : ℚ)⁻¹) : ℚ) : ℝ) := by
      rw [Nat.totient_eq_mul_prod_factors]
    push_cast at h
    unfold w t D
    rw [hfac, mul_assoc, mul_comm (∏ p ∈ M, (1 - 1 / (p : ℝ))), prod_sdiff hM]
    simpa only [one_div] using h
  have hmf := tail_factor_bounds M (fun p hp =>
    (Nat.mem_primeFactors.mp (hM hp)).1.two_le)
  have hw0 : 0 ≤ w := by
    unfold w
    rw [hfac]
    exact mul_nonneg (Nat.cast_nonneg _) hmf.1
  have hwB : w ≤ B := by
    unfold w
    rw [hfac]
    exact (mul_le_of_le_one_right (Nat.cast_nonneg _) hmf.2.1).trans (by exact_mod_cast hmB)
  have ht := tail_factor_bounds D (fun p hp =>
    (Nat.mem_primeFactors.mp (mem_sdiff.mp hp).1).1.two_le)
  have htail : 1 - t ≤ ∑ p ∈ Icc N B, if p ∣ m then 1 / (p : ℝ) else 0 := by
    rw [← sum_filter]
    refine ht.2.2.trans (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity))
    intro p hp
    obtain ⟨hpF, hnot⟩ := mem_sdiff.mp hp
    obtain ⟨hpP, hdvd, _⟩ := Nat.mem_primeFactors.mp hpF
    have hNp : N ≤ p := le_of_not_gt (fun h =>
      hnot (mem_filter.mpr ⟨Nat.mem_primesBelow.mpr ⟨h, hpP⟩, hdvd⟩))
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hNp, (Nat.le_of_dvd hm hdvd).trans hmB⟩, hdvd⟩
  have hk : 1 - t ^ k ≤ (k : ℝ) * ∑ p ∈ Icc N B, if p ∣ m then 1 / (p : ℝ) else 0 := by
    have ht0 : 0 ≤ t := ht.1
    linarith only [one_add_mul_sub_le_pow (show -1 ≤ t by linarith only [ht0]) k,
      mul_le_mul_of_nonneg_left htail (Nat.cast_nonneg k)]
  change 0 ≤ w ^ k - (Nat.totient m : ℝ) ^ k ∧ w ^ k - (Nat.totient m : ℝ) ^ k ≤ _
  rw [hsplit, mul_pow w t, ← mul_one_sub, mul_assoc ((B : ℝ) ^ k) (k : ℝ)]
  have ht1 : 0 ≤ 1 - t ^ k := sub_nonneg.mpr (pow_le_one₀ ht.1 ht.2.1)
  exact ⟨mul_nonneg (pow_nonneg hw0 k) ht1,
    mul_le_mul (pow_le_pow_left₀ hw0 hwB k) hk ht1 (by positivity)⟩

private lemma tail_reciprocal_sq {B N : ℕ} (hN : 2 ≤ N) :
    (∑ p ∈ Icc N B, 1 / (p : ℝ) ^ 2) ≤ 1 / ((N : ℝ) - 1) := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  by_cases h : N - 1 ≤ B
  · suffices hsum : (∑ p ∈ Icc N B, 1 / (p : ℝ) ^ 2) ≤
        1 / ((N : ℝ) - 1) - 1 / (B : ℝ) by
      exact hsum.trans (sub_le_self _ (by positivity))
    induction B, h using Nat.le_induction with
    | base =>
      rw [Icc_eq_empty_of_lt (by omega : N - 1 < N), sum_empty,
        Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one, sub_self]
    | succ b hb ih =>
      have e : Icc N (b + 1) = insert (b + 1) (Icc N b) := by
        ext a
        simp only [mem_Icc, mem_insert]
        omega
      rw [e, sum_insert (by simp)]
      have hb0 : 0 < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
      have hstep : 1 / ((b + 1 : ℕ) : ℝ) ^ 2 ≤
          1 / (b : ℝ) - 1 / ((b + 1 : ℕ) : ℝ) := by
        push_cast
        field_simp
        linarith
      linarith only [hstep, ih]
  · rw [Icc_eq_empty_of_lt (by omega : B < N), sum_empty]
    exact div_nonneg zero_le_one (by linarith)

private lemma tail_divisor_sum {S : Finset ℕ} {B N : ℕ}
    (hS : S ⊆ Icc 2 B) (hN : 2 ≤ N) :
    (∑ m ∈ S, ∑ p ∈ Icc N B, if p ∣ m then 1 / (p : ℝ) else 0) ≤
      (B : ℝ) / ((N : ℝ) - 1) := by
  rw [sum_comm]
  calc
    _ ≤ ∑ p ∈ Icc N B, (B : ℝ) * (1 / (p : ℝ) ^ 2) := by
      refine sum_le_sum fun p hp => ?_
      have hp0 : 0 < (p : ℝ) := by
        exact_mod_cast (show 0 < p from lt_of_lt_of_le (by omega : 0 < N) (mem_Icc.mp hp).1)
      let M := S.filter (fun m => p ∣ m)
      have hcard : M.card ≤ B / p := by
        rw [← Nat.card_multiples']
        refine card_le_card ?_
        intro m hm
        obtain ⟨hmem, hdvd⟩ := mem_filter.mp hm
        obtain ⟨hm2, hmB⟩ := mem_Icc.mp (hS hmem)
        exact mem_filter.mpr ⟨mem_range.mpr (by omega), by omega, hdvd⟩
      have hcast : (M.card : ℝ) * p ≤ B := by
        exact_mod_cast (Nat.mul_le_mul_right p hcard).trans (Nat.div_mul_le_self B p)
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      change (M.card : ℝ) * (1 / p) ≤ _
      field_simp
      exact hcast
    _ ≤ _ := by
      rw [← mul_sum, ← mul_one_div (B : ℝ)]
      exact mul_le_mul_of_nonneg_left (tail_reciprocal_sq hN) (Nat.cast_nonneg _)

/-- Uniform finite error for arbitrary positive-power moments of the
totient. The bound also includes k=0, when both sums agree. -/
theorem totient_moment_tail {S : Finset ℕ} {B N : ℕ}
    (hS : S ⊆ Icc 2 B) (hN : 2 ≤ N) (k : ℕ) :
    0 ≤ (∑ m ∈ S, ((m : ℝ) * (maskFactor (Nat.primesBelow N).toList m : ℝ)) ^ k) -
        ∑ m ∈ S, (Nat.totient m : ℝ) ^ k ∧
    (∑ m ∈ S, ((m : ℝ) * (maskFactor (Nat.primesBelow N).toList m : ℝ)) ^ k) -
        (∑ m ∈ S, (Nat.totient m : ℝ) ^ k) ≤
      (k : ℝ) * (B : ℝ) ^ (k + 1) / ((N : ℝ) - 1) := by
  rw [← sum_sub_distrib]
  have hm (m : ℕ) (h : m ∈ S) := totient_pow_tail (N := N)
    (lt_of_lt_of_le (by norm_num : 0 < 2) (mem_Icc.mp (hS h)).1) (mem_Icc.mp (hS h)).2 k
  refine ⟨sum_nonneg fun m h => (hm m h).1, ?_⟩
  refine (sum_le_sum fun m h => (hm m h).2).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (tail_divisor_sum hS hN) (by positivity :
    0 ≤ (B : ℝ) ^ k * k)).trans ?_
  rw [pow_succ]
  exact le_of_eq (by ring)

/-- The normalized k-th moment error is bounded independently of B. -/
theorem totient_moment_tail_normalized {S : Finset ℕ} {B N : ℕ}
    (hS : S ⊆ Icc 2 B) (hN : 2 ≤ N) (k : ℕ) (hB : 0 < B) :
    0 ≤ (∑ m ∈ S, ((m : ℝ) * (maskFactor (Nat.primesBelow N).toList m : ℝ)) ^ k) /
          (B : ℝ) ^ (k + 1) -
        (∑ m ∈ S, (Nat.totient m : ℝ) ^ k) / (B : ℝ) ^ (k + 1) ∧
    (∑ m ∈ S, ((m : ℝ) * (maskFactor (Nat.primesBelow N).toList m : ℝ)) ^ k) /
          (B : ℝ) ^ (k + 1) -
        (∑ m ∈ S, (Nat.totient m : ℝ) ^ k) / (B : ℝ) ^ (k + 1) ≤
      (k : ℝ) / ((N : ℝ) - 1) := by
  obtain ⟨hl, hu⟩ := totient_moment_tail hS hN k
  rw [← sub_div]
  refine ⟨div_nonneg hl (by positivity), (div_le_iff₀ (by positivity)).mpr ?_⟩
  exact hu.trans (le_of_eq (by ring))

open Filter
open scoped Topology

/-- Uniform tail control permits a two-stage limit. First take B to infinity
for a fixed finite mask, then remove the mask by letting N grow. -/
theorem totient_moment_tendsto_of_mask {S : ℕ → Finset ℕ} {k : ℕ}
    {H : ℕ → ℝ} {L : ℝ}
    (hS : ∀ B, S B ⊆ Icc 2 B)
    (hmask : ∀ᶠ N : ℕ in atTop, Tendsto (fun B : ℕ =>
      (∑ m ∈ S B, ((m : ℝ) * (maskFactor (Nat.primesBelow N).toList m : ℝ)) ^ k) /
        (B : ℝ) ^ (k + 1)) atTop (𝓝 (H N)))
    (hL : Tendsto H atTop (𝓝 L)) :
    Tendsto (fun B : ℕ => (∑ m ∈ S B, (Nat.totient m : ℝ) ^ k) /
      (B : ℝ) ^ (k + 1)) atTop (𝓝 L) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  have hthird : 0 < ε / 3 := by positivity
  obtain ⟨n, hn⟩ := exists_nat_gt ((k : ℝ) / (ε / 3) + 1)
  obtain ⟨N, hNm, hNL, hN, hnN⟩ := (hmask.and
    ((Metric.tendsto_nhds.mp hL _ hthird).and
      ((eventually_ge_atTop (2 : ℕ)).and (eventually_ge_atTop n)))).exists
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hnN' : (n : ℝ) ≤ N := by exact_mod_cast hnN
  have htail : (k : ℝ) / ((N : ℝ) - 1) < ε / 3 := by
    have hq : (k : ℝ) / (ε / 3) < (N : ℝ) - 1 := by linarith
    rw [div_lt_iff₀ (by linarith : 0 < (N : ℝ) - 1), mul_comm]
    exact (div_lt_iff₀ hthird).mp hq
  filter_upwards [eventually_gt_atTop (0 : ℕ), Metric.tendsto_nhds.mp hNm _ hthird]
    with B hB hnear
  obtain ⟨hlo, hhi⟩ := totient_moment_tail_normalized (hS B) hN k hB
  rw [Real.dist_eq, abs_lt] at hNL hnear ⊢
  constructor <;> linarith only [hlo, hhi, htail, hNL.1, hNL.2, hnear.1, hnear.2, hε]

end OddZetaCount
