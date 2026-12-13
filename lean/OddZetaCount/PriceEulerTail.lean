import OddZetaCount.PriceEulerFiber

/-!
# Uniform error of the omitted Euler factor

The divisor-sum estimates are adapted from TotientTail. Here m = 1
is allowed, and the power m^k is outside the Euler product, so this
controls the constant and linear parts of affine prices uniformly.
-/

noncomputable section
set_option autoImplicit false

namespace OddZetaCount.PriceCubic

open RankAllocation Finset

def through : Finset ℕ := Nat.primesBelow 100001

def beyond (N : ℕ) : Finset ℕ := Nat.primesBelow N \ through

def omitted (m : ℕ) : ℝ := (outsideMask interpolationPrimes m : ℝ)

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
    (hS : S ⊆ Icc 1 B) (hN : 2 ≤ N) :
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

lemma beyond_split {m N : ℕ} (hm : 0 < m) (hN : 100001 ≤ N) :
    omitted m = primeWeight (beyond N) m *
      ∏ p ∈ m.primeFactors \ Nat.primesBelow N, (1 - 1 / (p : ℝ)) := by
  have hin : through ⊆ Nat.primesBelow N := by
    intro p hp
    obtain ⟨hlt, hpr⟩ := Nat.mem_primesBelow.mp hp
    exact Nat.mem_primesBelow.mpr ⟨hlt.trans_le hN, hpr⟩
  have hf : (m.primeFactors \ through).filter (fun p => p ∈ Nat.primesBelow N) =
      (beyond N).filter (fun p => p ∣ m) := by
    ext p
    simp only [beyond, mem_filter, mem_sdiff, Nat.mem_primeFactors, Nat.mem_primesBelow]
    have hn := hm.ne'
    tauto
  have hg : (m.primeFactors \ through).filter (fun p => p ∉ Nat.primesBelow N) =
      m.primeFactors \ Nat.primesBelow N := by
    ext p
    simp only [mem_filter, mem_sdiff]
    exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1, fun hh => h.2 (hin hh)⟩,h.2⟩⟩
  have he : primeWeight (beyond N) m =
      ∏ p ∈ (beyond N).filter (fun p => p ∣ m), (1 - 1 / (p : ℝ)) := by
    rw [primeWeight, prod_filter]
    refine prod_congr rfl fun p _ => ?_
    split <;> simp
  have hom : omitted m = ∏ p ∈ m.primeFactors \ through, (1 - 1 / (p : ℝ)) := by
    simp [omitted, outsideMask, through, interpolationPrimes]
  rw [hom, he, ← hf, ← hg, prod_filter_mul_prod_filter_not]

lemma omitted_error {B N m : ℕ} (hm : 0 < m) (hmb : m ≤ B) (hN : 100001 ≤ N) :
    0 ≤ primeWeight (beyond N) m - omitted m ∧
    primeWeight (beyond N) m - omitted m ≤
      ∑ p ∈ Icc N B, if p ∣ m then 1 / (p : ℝ) else 0 := by
  let T := m.primeFactors \ Nat.primesBelow N
  have hb := tail_factor_bounds T (fun p hp =>
    (Nat.mem_primeFactors.mp (mem_sdiff.mp hp).1).1.two_le)
  have hw : 0 ≤ primeWeight (beyond N) m ∧ primeWeight (beyond N) m ≤ 1 := by
    have he : primeWeight (beyond N) m =
        ∏ p ∈ (beyond N).filter (fun p => p ∣ m), (1 - 1 / (p : ℝ)) := by
      rw [primeWeight, prod_filter]
      refine prod_congr rfl fun p _ => ?_
      split <;> simp
    rw [he]
    have ht := tail_factor_bounds ((beyond N).filter (fun p => p ∣ m)) (fun p hp =>
      (Nat.mem_primesBelow.mp (mem_sdiff.mp (mem_filter.mp hp).1).1).2.two_le)
    exact ⟨ht.1, ht.2.1⟩
  rw [beyond_split hm hN, ← mul_one_sub, ← sum_filter]
  have h0 := sub_nonneg.mpr hb.2.1
  refine ⟨mul_nonneg hw.1 h0, (mul_le_of_le_one_left h0 hw.2).trans (hb.2.2.trans ?_)⟩
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
  intro p hp
  obtain ⟨hp', hn⟩ := mem_sdiff.mp hp
  obtain ⟨hpr, hd, _⟩ := Nat.mem_primeFactors.mp hp'
  have hlow : N ≤ p := le_of_not_gt fun h => hn (Nat.mem_primesBelow.mpr ⟨h,hpr⟩)
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hlow,(Nat.le_of_dvd hm hd).trans hmb⟩,hd⟩

lemma omitted_sum_error {B N : ℕ} {S : Finset ℕ} (hB : 0 < B)
    (hS : S ⊆ Icc 1 B) (hN : 100001 ≤ N) (k : ℕ) :
    let F := (∑ m ∈ S, primeWeight (beyond N) m * (m : ℝ)^k) / (B : ℝ)^(k+1)
    let G := (∑ m ∈ S, omitted m * (m : ℝ)^k) / (B : ℝ)^(k+1)
    0 ≤ F - G ∧ F - G ≤ 1 / ((N : ℝ) - 1) := by
  intro F G
  have hnear (m : ℕ) (hm : m ∈ S) := omitted_error
    (show 0 < m from (mem_Icc.mp (hS hm)).1) (mem_Icc.mp (hS hm)).2 hN
  unfold F G
  rw [← sub_div, ← sum_sub_distrib]
  simp_rw [← sub_mul]
  refine ⟨div_nonneg (sum_nonneg fun m hm =>
    mul_nonneg (hnear m hm).1 (by positivity)) (by positivity), ?_⟩
  rw [div_le_iff₀ (by positivity)]
  refine le_trans (sum_le_sum (fun m hm => mul_le_mul (hnear m hm).2
    (pow_le_pow_left₀ (Nat.cast_nonneg m) (Nat.cast_le.mpr (mem_Icc.mp (hS hm)).2) k)
    (by positivity) (sum_nonneg fun _ _ => ite_nonneg (by positivity) le_rfl))) ?_
  rw [← sum_mul]
  refine (mul_le_mul_of_nonneg_right (tail_divisor_sum hS (show 2 ≤ N by omega))
    (by positivity : (0 : ℝ) ≤ B^k)).trans_eq ?_
  rw [pow_succ]
  ring

end OddZetaCount.PriceCubic
