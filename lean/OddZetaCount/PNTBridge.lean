import MainlineWeightedPrimes
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Tactic

/-!
# Prime Number Theorem Bridge for `OddZetaCount`

Connects the vendored `OddZetaPNT` (`PNTDependency`) results to the asymptotic
prime estimates required by the odd-zeta counting proof:
1. `log_lcmUpTo_div_tendsto_one`: `log (lcm(1, ..., n)) / n → 1` as `n → ∞`.
2. `auxPrime_log_div_p_add_one_tendsto`: for fixed `B ≥ 1`, `∑_{n < p ≤ Bn} log p / (p + 1) → log B`.
3. `auxPrime_log_sum_div_tendsto`: for fixed `B ≥ 1`, `(∑_{n < p ≤ Bn} log p) / n → B - 1`.
-/

noncomputable section
set_option autoImplicit false

namespace OddZetaCount

open Filter Finset Real ArithmeticFunction OddZetaPNT
open scoped BigOperators Chebyshev

/-- `d_n = lcm(1, ..., n)` as a natural number (`Finset.lcm` over `Icc 1 n`). -/
def lcmUpTo (n : ℕ) : ℕ :=
  (Finset.Icc 1 n).lcm id

lemma lcmUpTo_pos (n : ℕ) : 0 < lcmUpTo n := by
  unfold lcmUpTo
  apply Nat.pos_of_ne_zero
  rw [Finset.lcm_ne_zero_iff]
  intro k hk
  simp only [Finset.mem_Icc] at hk
  exact ne_of_gt hk.1

lemma dvd_lcmUpTo {k n : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) : k ∣ lcmUpTo n := by
  unfold lcmUpTo
  exact Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨hk1, hkn⟩)

/-- A prime power dividing `Finset.lcm` divides at least one member of the finset. -/
private lemma primePow_dvd_finset_lcm {p k : ℕ} (hp : p.Prime) (hk : 0 < k)
    (s : Finset ℕ) (hnz : ∀ m ∈ s, m ≠ 0) (hd : p ^ k ∣ s.lcm id) :
    ∃ m ∈ s, p ^ k ∣ m := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.lcm_empty, Nat.dvd_one] at hd
    have h1 : 1 < p ^ k := one_lt_pow₀ hp.one_lt hk.ne'
    omega
  | @insert a s _ ih =>
    rw [Finset.lcm_insert] at hd
    change p ^ k ∣ Nat.lcm a (s.lcm id) at hd
    have ha0 : a ≠ 0 := hnz a (Finset.mem_insert_self a s)
    have hs0 : s.lcm id ≠ 0 := by
      rw [Finset.lcm_ne_zero_iff]
      intro m hm
      exact hnz m (Finset.mem_insert_of_mem hm)
    rw [hp.pow_dvd_iff_le_factorization (Nat.lcm_ne_zero ha0 hs0),
        Nat.factorization_lcm ha0 hs0, Finsupp.sup_apply, le_sup_iff] at hd
    rcases hd with h1 | h2
    · exact ⟨a, Finset.mem_insert_self a s,
        (hp.pow_dvd_iff_le_factorization ha0).mpr h1⟩
    · obtain ⟨m, hms, hm⟩ := ih (fun x hx => hnz x (Finset.mem_insert_of_mem hx))
        ((hp.pow_dvd_iff_le_factorization hs0).mpr h2)
      exact ⟨m, Finset.mem_insert_of_mem hms, hm⟩

/-- For every prime `p ≤ n`, `v_p(lcmUpTo n) = Nat.log p n`. -/
lemma factorization_lcmUpTo_prime {p n : ℕ} (hp : p.Prime) (hpn : p ≤ n) :
    (lcmUpTo n).factorization p = Nat.log p n := by
  have hn0 : n ≠ 0 := by have := hp.pos; omega
  apply le_antisymm
  · by_contra h
    have hgt : Nat.log p n < (lcmUpTo n).factorization p := by omega
    have hdvd : p ^ (Nat.log p n + 1) ∣ lcmUpTo n :=
      (hp.pow_dvd_iff_le_factorization (lcmUpTo_pos n).ne').mpr (Nat.succ_le_of_lt hgt)
    obtain ⟨m, hm, hpm⟩ := primePow_dvd_finset_lcm hp (Nat.succ_pos _) (Finset.Icc 1 n)
      (fun x hx => by simp at hx; omega) hdvd
    simp only [Finset.mem_Icc] at hm
    have hle : p ^ (Nat.log p n + 1) ≤ m := Nat.le_of_dvd (by omega) hpm
    have hlt : n < p ^ (Nat.log p n + 1) := Nat.lt_pow_succ_log_self hp.one_lt n
    omega
  · rw [← hp.pow_dvd_iff_le_factorization (lcmUpTo_pos n).ne']
    exact dvd_lcmUpTo (Nat.one_le_pow _ _ hp.pos) (Nat.pow_log_le_self p hn0)

/-- Exact prime-factor set of `lcmUpTo n`: all primes `p ≤ n`. -/
lemma primeFactors_lcmUpTo (n : ℕ) :
    (lcmUpTo n).primeFactors = (Finset.Iic n).filter Nat.Prime := by
  ext p
  simp only [Nat.mem_primeFactors, Finset.mem_filter, Finset.mem_Iic]
  constructor
  · rintro ⟨hp, hdvd, _⟩
    refine ⟨?_, hp⟩
    have hd1 : p ^ 1 ∣ lcmUpTo n := by simpa using hdvd
    obtain ⟨m, hm, hpm⟩ := primePow_dvd_finset_lcm hp one_pos (Finset.Icc 1 n)
      (fun x hx => by simp at hx; omega) hd1
    simp only [Finset.mem_Icc] at hm
    exact (Nat.le_of_dvd (by omega) (by simpa using hpm)).trans hm.2
  · rintro ⟨hpn, hp⟩
    exact ⟨hp, dvd_lcmUpTo hp.one_lt.le hpn, (lcmUpTo_pos n).ne'⟩

/-- Exact identity `log (lcm(1, ..., n)) = ∑_{m ≤ n} Λ(m)`. -/
lemma log_lcmUpTo_eq_sum_vonMangoldt (n : ℕ) :
    Real.log (lcmUpTo n : ℝ) = ∑ m ∈ Finset.Iic n, Λ m := by
  have hpos : lcmUpTo n ≠ 0 := (lcmUpTo_pos n).ne'
  have hprod : (lcmUpTo n : ℝ) =
      ∏ p ∈ (lcmUpTo n).primeFactors, ((p : ℝ) ^ ((lcmUpTo n).factorization p)) := by
    have h := Nat.prod_factorization_pow_eq_self hpos
    have hR : ((∏ p ∈ (lcmUpTo n).primeFactors, p ^ (lcmUpTo n).factorization p : ℕ) : ℝ) =
        (lcmUpTo n : ℝ) := by
      exact_mod_cast h
    rw [← hR]
    simp
  rw [hprod, Real.log_prod]
  · simp_rw [Real.log_pow]
    rw [primeFactors_lcmUpTo]
    have hcongr : ∑ p ∈ (Finset.Iic n).filter Nat.Prime,
          ((lcmUpTo n).factorization p : ℝ) * Real.log (p : ℝ) =
        ∑ p ∈ (Finset.Iic n).filter Nat.Prime,
          (Nat.log p n : ℝ) * Real.log (p : ℝ) := by
      apply Finset.sum_congr rfl
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_Iic] at hp
      rw [factorization_lcmUpTo_prime hp.2 hp.1]
    rw [hcongr]
    let P := (Finset.Iic n).filter Nat.Prime
    let S : ℕ → Finset ℕ := fun p => (Finset.Icc 1 (Nat.log p n)).image (fun k => p ^ k)
    have hdisj : (P : Set ℕ).PairwiseDisjoint S := by
      intro p hp q hq hpq
      rw [Function.onFun, Finset.disjoint_left]
      intro m hmp hmq
      simp only [S, Finset.mem_image, Finset.mem_Icc] at hmp hmq
      rcases hmp with ⟨k₁, ⟨hk₁, _⟩, rfl⟩
      rcases hmq with ⟨k₂, ⟨hk₂, _⟩, heq⟩
      simp only [P, Finset.mem_coe, Finset.mem_filter, Finset.mem_Iic] at hp hq
      have hpk : p ∣ q ^ k₂ := heq ▸ dvd_pow_self p (by omega)
      exact hpq ((Nat.prime_dvd_prime_iff_eq hp.2 hq.2).mp (hp.2.dvd_of_dvd_pow hpk))
    have hsub : P.biUnion S ⊆ Finset.Iic n := by
      intro m hm
      simp only [Finset.mem_biUnion, P, S, Finset.mem_filter, Finset.mem_Iic,
        Finset.mem_image, Finset.mem_Icc] at hm ⊢
      rcases hm with ⟨p, ⟨hpn, hp⟩, k, ⟨_, hk⟩, rfl⟩
      have hn0 : n ≠ 0 := by have := hp.pos; omega
      exact (Nat.pow_le_pow_right hp.pos hk).trans (Nat.pow_log_le_self p hn0)
    have hzero : ∀ m ∈ Finset.Iic n, m ∉ P.biUnion S → Λ m = 0 := by
      intro m hm hnot
      by_contra hnz
      have hpp : IsPrimePow m := by
        rw [vonMangoldt_apply] at hnz
        split_ifs at hnz with h
        · exact h
        · exact absurd rfl hnz
      rcases hpp with ⟨p, k, hp_nat, hk, rfl⟩
      have hp : p.Prime := Nat.prime_iff.mpr hp_nat
      simp only [Finset.mem_Iic] at hm
      have hpn : p ≤ n := (Nat.le_self_pow hk.ne' p).trans hm
      have hk_le : k ≤ Nat.log p n := Nat.le_log_of_pow_le hp.one_lt hm
      apply hnot
      simp only [Finset.mem_biUnion, P, S, Finset.mem_filter, Finset.mem_Iic,
        Finset.mem_image, Finset.mem_Icc]
      exact ⟨p, ⟨hpn, hp⟩, k, ⟨hk, hk_le⟩, rfl⟩
    rw [← Finset.sum_subset hsub hzero, Finset.sum_biUnion hdisj]
    apply Finset.sum_congr rfl
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Iic] at hp
    rw [Finset.sum_image]
    · have hterm : ∀ k ∈ Finset.Icc 1 (Nat.log p n), Λ (p ^ k) = Real.log (p : ℝ) := by
        intro k hk
        simp only [Finset.mem_Icc] at hk
        rw [vonMangoldt_apply_pow (by omega), vonMangoldt_apply_prime hp.2]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Icc]
      simp
    · intro k₁ _ k₂ _ heq
      exact Nat.pow_right_injective hp.2.two_le heq
  · intro p hp
    exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero)

/-- `log (lcm(1, ..., n)) / n → 1` as `n → ∞`. -/
theorem log_lcmUpTo_div_tendsto_one :
    Tendsto (fun n : ℕ => Real.log (lcmUpTo n : ℝ) / (n : ℝ)) atTop (nhds 1) := by
  simp_rw [log_lcmUpTo_eq_sum_vonMangoldt]
  exact WeakPNT'

/-- Auxiliary prime sum `(∑_{n < p ≤ B*n} log p) / n → B - 1` for fixed `B ≥ 1`. -/
theorem auxPrime_log_sum_div_tendsto (B : ℕ) (hB : 1 ≤ B) :
    Tendsto (fun n : ℕ => primeIntervalMass n 1 (B : ℝ) / (n : ℝ))
      atTop (nhds ((B : ℝ) - 1)) :=
  primeIntervalMass_limit 1 (B : ℝ) one_pos (by exact_mod_cast hB)

/-- Auxiliary prime sum `∑_{n < p ≤ B*n} log p / p → log B` for fixed `B ≥ 1`. -/
theorem auxPrime_log_div_p_tendsto (B : ℕ) (hB : 1 ≤ B) :
    Tendsto (fun n : ℕ =>
        ∑ p ∈ (Nat.primesLE (B * n)).filter (fun p : ℕ => n < p),
          Real.log (p : ℝ) / (p : ℝ))
      atTop (nhds (Real.log (B : ℝ))) := by
  have hB_ge : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
  have hcont : ContinuousOn (fun x : ℝ => (1 : ℝ) / x) (Set.Icc 1 (B : ℝ)) := by
    intro x hx
    exact (continuousAt_const.div continuousAt_id (by dsimp; linarith [hx.1])).continuousWithinAt
  have hlim := primeWeightedInterval_continuous_limit (fun x : ℝ => (1 : ℝ) / x)
    1 (B : ℝ) one_pos hB_ge hcont
  have hint : ∫ x in (1 : ℝ)..(B : ℝ), (1 : ℝ) / x = Real.log (B : ℝ) := by
    rw [integral_one_div_of_pos one_pos (by linarith), div_one]
  rw [hint] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  unfold primeWeightedInterval primeWeightedSum
  have hfloor : ⌊(B : ℝ) * (n : ℝ)⌋₊ = B * n := by
    rw [← Nat.cast_mul, Nat.floor_natCast]
  rw [hfloor, Finset.sum_div]
  have hfilt : (Nat.primesLE (B * n)).filter (fun p : ℕ => (1 : ℝ) * (n : ℝ) < (p : ℝ)) =
      (Nat.primesLE (B * n)).filter (fun p : ℕ => n < p) := by
    ext p
    simp [Nat.cast_lt]
  rw [hfilt]
  apply Finset.sum_congr rfl
  intro p hp
  have hp_pos : (0 : ℝ) < p := by
    simp only [Finset.mem_filter] at hp
    exact_mod_cast (lt_trans hn hp.2)
  field_simp

/-- Auxiliary prime sum `∑_{n < p ≤ B*n} log p / (p + 1) → log B` for fixed `B ≥ 1`. -/
theorem auxPrime_log_div_p_add_one_tendsto (B : ℕ) (hB : 1 ≤ B) :
    Tendsto (fun n : ℕ =>
        ∑ p ∈ (Nat.primesLE (B * n)).filter (fun p : ℕ => n < p),
          Real.log (p : ℝ) / ((p : ℝ) + 1))
      atTop (nhds (Real.log (B : ℝ))) := by
  have hmain := auxPrime_log_div_p_tendsto B hB
  have hdiff : Tendsto (fun n : ℕ =>
      (∑ p ∈ (Nat.primesLE (B * n)).filter (fun p : ℕ => n < p),
          Real.log (p : ℝ) / (p : ℝ)) -
      (∑ p ∈ (Nat.primesLE (B * n)).filter (fun p : ℕ => n < p),
          Real.log (p : ℝ) / ((p : ℝ) + 1)))
      atTop (nhds 0) := by
    have hupper : Tendsto (fun n : ℕ =>
        (primeIntervalMass n 1 (B : ℝ) / (n : ℝ)) * (1 / (n : ℝ))) atTop (nhds (((B : ℝ) - 1) * 0)) := by
      exact (auxPrime_log_sum_div_tendsto B hB).mul
        (tendsto_const_div_atTop_nhds_zero_nat 1)
    rw [mul_zero] at hupper
    refine squeeze_zero' ?_ ?_ hupper
    · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_nonneg
      intro p hp
      simp only [Finset.mem_filter, Nat.mem_primesLE] at hp
      have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.1.2.one_lt.le
      have hlog : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg hp1
      have hpp : (0 : ℝ) < p := by positivity
      exact sub_nonneg.mpr (div_le_div_of_nonneg_left hlog hpp (by linarith))
    · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
      have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      rw [← Finset.sum_sub_distrib]
      unfold primeIntervalMass
      have hfloor : ⌊(B : ℝ) * (n : ℝ)⌋₊ = B * n := by
        rw [← Nat.cast_mul, Nat.floor_natCast]
      rw [hfloor]
      have hfilt : (Nat.primesLE (B * n)).filter (fun p : ℕ => (1 : ℝ) * (n : ℝ) < (p : ℝ)) =
          (Nat.primesLE (B * n)).filter (fun p : ℕ => n < p) := by
        ext p
        simp [Nat.cast_lt]
      rw [hfilt, mul_one_div, div_div, Finset.sum_div]
      apply Finset.sum_le_sum
      intro p hp
      simp only [Finset.mem_filter, Nat.mem_primesLE] at hp
      have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.1.2.one_lt.le
      have hlog : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg hp1
      have hnp : (n : ℝ) < p := by exact_mod_cast hp.2
      have hpp : (0 : ℝ) < p := lt_trans hnpos hnp
      have heq : Real.log (p : ℝ) / (p : ℝ) - Real.log (p : ℝ) / ((p : ℝ) + 1) =
          Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) + 1)) := by
        field_simp
        ring
      rw [heq]
      apply div_le_div_of_nonneg_left hlog (mul_pos hnpos hnpos)
      nlinarith
  have hsub := hmain.sub hdiff
  simpa using hsub

end OddZetaCount
