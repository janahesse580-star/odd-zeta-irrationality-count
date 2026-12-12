import OddZetaCount.DirectedEuler

/-!
# Directed product correction for the eight-prime cap

The quotient of the second-moment Euler factor by the elementary
zeta-product factor is exactly 1 + (2p+1)/((p^4-1)(p+1)^2).
A list of 203 distinct primes contributes a lower bound computed by
iterated integer division. All remaining quotients are at least one.
-/

noncomputable section
set_option autoImplicit false

namespace OddZetaCount.Round50

open Finset

/-- Conditioning primes for the round 50 full-grid construction. -/
def capPrimes8 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19]

private def correctionDen (p : ℕ) : ℕ := (p ^ 4 - 1) * (p + 1) ^ 2

private def correctionFactor (p : ℕ) : ℝ :=
  1 + (2 * (p : ℝ) + 1) / (correctionDen p : ℝ)

private lemma correctionFactor_ge_one (p : ℕ) : 1 ≤ correctionFactor p := by
  unfold correctionFactor
  exact le_add_of_nonneg_right (by positivity)

private lemma zeta_factor_pos (p : ℕ) (hp : 2 ≤ p) (k : ℕ) (hk : k ≠ 0) :
    (0 : ℝ) < 1 - 1 / (p : ℝ) ^ k := by
  have hp' : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (show 1 < p by omega)
  exact sub_pos.mpr ((div_lt_one (by positivity)).2 (one_lt_pow₀ hp' hk))

private lemma correctionDen_pos (p : ℕ) (hp : 2 ≤ p) : 0 < correctionDen p := by
  exact Nat.mul_pos (Nat.sub_pos_of_lt (one_lt_pow₀ (by omega : 1 < p) (by norm_num)))
    (by positivity)

set_option maxHeartbeats 800000 in
private lemma corrected_factor (p : ℕ) (hp : 2 ≤ p) :
    correctionFactor p *
      ((1 - 1 / (p : ℝ) ^ 2) ^ 2 * (1 - 1 / (p : ℝ) ^ 4) / (1 - 1 / (p : ℝ) ^ 3)) =
      1 - 2 / (p : ℝ) ^ 2 + 1 / (p : ℝ) ^ 3 := by
  have hp' : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (show 1 < p by omega)
  have hp0 : 0 < (p : ℝ) := by linarith
  have h3 := zeta_factor_pos p hp 3 (by norm_num)
  have h3' : 0 < (p : ℝ) ^ 3 - 1 := sub_pos.mpr (one_lt_pow₀ hp' (by norm_num))
  have h4 : 0 < (p : ℝ) ^ 4 - 1 := sub_pos.mpr (one_lt_pow₀ hp' (by norm_num))
  have hsub : 1 ≤ p ^ 4 := (one_lt_pow₀ (by omega : 1 < p) (by norm_num : (4 : ℕ) ≠ 0)).le
  unfold correctionFactor correctionDen
  rw [Nat.cast_mul, Nat.cast_sub hsub]
  push_cast
  field_simp
  ring

/-- Descending order makes the recursion process the smallest prime first. -/
private def correctionPrimes : List ℕ :=
  [1297, 1291, 1289, 1283, 1279, 1277, 1259, 1249, 1237, 1231, 1229, 1223, 1217, 1213,
   1201, 1193, 1187, 1181, 1171, 1163, 1153, 1151, 1129, 1123, 1117, 1109, 1103, 1097,
   1093, 1091, 1087, 1069, 1063, 1061, 1051, 1049, 1039, 1033, 1031, 1021, 1019, 1013,
   1009, 997, 991, 983, 977, 971, 967, 953, 947, 941, 937, 929, 919, 911,
   907, 887, 883, 881, 877, 863, 859, 857, 853, 839, 829, 827, 823, 821,
   811, 809, 797, 787, 773, 769, 761, 757, 751, 743, 739, 733, 727, 719,
   709, 701, 691, 683, 677, 673, 661, 659, 653, 647, 643, 641, 631, 619,
   617, 613, 607, 601, 599, 593, 587, 577, 571, 569, 563, 557, 547, 541,
   523, 521, 509, 503, 499, 491, 487, 479, 467, 463, 461, 457, 449, 443,
   439, 433, 431, 421, 419, 409, 401, 397, 389, 383, 379, 373, 367, 359,
   353, 349, 347, 337, 331, 317, 313, 311, 307, 293, 283, 281, 277, 271,
   269, 263, 257, 251, 241, 239, 233, 229, 227, 223, 211, 199, 197, 193,
   191, 181, 179, 173, 167, 163, 157, 151, 149, 139, 137, 131, 127, 113,
   109, 107, 103, 101, 97, 89, 83, 79, 73, 71, 67, 61, 59, 53,
   47, 43, 41, 37, 31, 29, 23]

private def correctionFloor : List ℕ → ℕ
  | [] => 1000000000000000000000
  | p :: ps =>
    correctionFloor ps * (correctionDen p + (2 * p + 1)) / correctionDen p

private lemma correction_step (p r : ℕ) (hp : 2 ≤ p) :
    ((r * (correctionDen p + (2 * p + 1)) / correctionDen p : ℕ) : ℝ) ≤
      (r : ℝ) * correctionFactor p := by
  have hpos : (0 : ℝ) < (correctionDen p : ℝ) := Nat.cast_pos.mpr (correctionDen_pos p hp)
  have hle : ((r * (correctionDen p + (2 * p + 1)) / correctionDen p : ℕ) : ℝ) ≤
      ((r * (correctionDen p + (2 * p + 1)) : ℕ) : ℝ) / (correctionDen p : ℝ) := by
    rw [le_div_iff₀ hpos]
    exact_mod_cast Nat.div_mul_le_self (r * (correctionDen p + (2 * p + 1))) (correctionDen p)
  refine hle.trans_eq ?_
  unfold correctionFactor
  push_cast
  field_simp

private lemma correctionFloor_le (ps : List ℕ) (hnd : ps.Nodup)
    (hpr : ∀ p ∈ ps, 2 ≤ p) :
    (correctionFloor ps : ℝ) ≤
      1000000000000000000000 * ∏ p ∈ ps.toFinset, correctionFactor p := by
  induction ps with
  | nil => simp [correctionFloor]
  | cons p ps ih =>
    obtain ⟨hp, hps⟩ := List.nodup_cons.mp hnd
    have hp2 := hpr p (by simp)
    have hrest := ih hps (fun q hq => hpr q (List.mem_cons_of_mem p hq))
    rw [List.toFinset_cons, prod_insert (by simpa using hp), mul_left_comm]
    exact (correction_step p (correctionFloor ps) hp2).trans (by
      rw [mul_comm (correctionFloor ps : ℝ)]
      exact mul_le_mul_of_nonneg_left hrest (zero_le_one.trans (correctionFactor_ge_one p)))

/-- Membership checks suffice. The list need not contain all primes below 1300. -/
private def checkList : List ℕ → ℕ → Bool
  | [], _ => true
  | p :: ps, N =>
    decide (23 ≤ p ∧ p < N) &&
      (List.range 35).all (fun i => decide ((i + 2) ^ 2 ≤ p → p % (i + 2) ≠ 0)) && checkList ps p

private lemma checkList_sound (ps : List ℕ) (N : ℕ) (hN : N ≤ 1300)
    (h : checkList ps N = true) :
    ps.Nodup ∧ ∀ p ∈ ps, p.Prime ∧ p < N ∧ 23 ≤ p := by
  induction ps generalizing N with
  | nil => simp
  | cons p ps ih =>
    simp only [checkList, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hlo, hlt⟩, hdiv⟩, htl⟩ := h
    have hprime : p.Prime := by
      by_contra hcomp
      have h2 : 2 ≤ p.minFac := (Nat.minFac_prime (by omega : p ≠ 1)).two_le
      have hs := Nat.minFac_sq_le_self (by omega : 0 < p) hcomp
      have h37 : p.minFac < 37 := by
        by_contra! hbig
        have := Nat.pow_le_pow_left hbig 2
        omega
      have hd := hdiv (p.minFac - 2) (List.mem_range.mpr (by omega))
      rw [Nat.sub_add_cancel h2] at hd
      exact hd hs (Nat.dvd_iff_mod_eq_zero.mp (Nat.minFac_dvd p))
    obtain ⟨hnd, hall⟩ := ih p (by omega) htl
    have hnmem : p ∉ ps := fun hp => (lt_irrefl p) (hall p hp).2.1
    refine ⟨List.nodup_cons.mpr ⟨hnmem, hnd⟩, ?_⟩
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact ⟨hprime, hlt, hlo⟩
    · obtain ⟨hqprime, hqle, hqlo⟩ := hall q hq
      exact ⟨hqprime, hqle.trans hlt, hqlo⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private lemma correctionPrimes_ok :
    correctionPrimes.Nodup ∧ ∀ p ∈ correctionPrimes, p.Prime ∧ p < 1300 ∧ 23 ≤ p :=
  checkList_sound correctionPrimes 1300 le_rfl (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private lemma correctionFloor_eval :
    correctionFloor correctionPrimes = 1000000532872520988585 := by
  decide

private lemma correctionPrimes_lower :
    (1000000532872520988585 / 1000000000000000000000 : ℝ) ≤
      ∏ p ∈ correctionPrimes.toFinset, correctionFactor p := by
  have h := correctionFloor_le correctionPrimes correctionPrimes_ok.1
    (fun p hp => (correctionPrimes_ok.2 p hp).1.two_le)
  rw [correctionFloor_eval] at h
  rw [div_le_iff₀ (by norm_num), mul_comm]
  exact_mod_cast h

/-- A uniform finite Euler product correction, including every cutoff from 1300 on. -/
theorem eightPrime_correction_bound (N : ℕ) (hN : 1300 ≤ N) :
    (1000000532872520988585 / 1000000000000000000000 : ℝ) *
      (∏ p ∈ (Nat.primesBelow N).filter (fun p => p ∉ capPrimes8.toFinset),
        ((1 - 1 / (p : ℝ) ^ 2) ^ 2 * (1 - 1 / (p : ℝ) ^ 4) / (1 - 1 / (p : ℝ) ^ 3))) ≤
      ∏ p ∈ (Nat.primesBelow N).filter (fun p => p ∉ capPrimes8.toFinset),
        (1 - 2 / (p : ℝ) ^ 2 + 1 / (p : ℝ) ^ 3) := by
  let t := (Nat.primesBelow N).filter (fun p => p ∉ capPrimes8.toFinset)
  let f (p : ℕ) := (1 - 1 / (p : ℝ) ^ 2) ^ 2 * (1 - 1 / (p : ℝ) ^ 4) /
    (1 - 1 / (p : ℝ) ^ 3)
  have hsub : correctionPrimes.toFinset ⊆ t := by
    intro p hp
    obtain ⟨hprime, hlt, hlo⟩ := correctionPrimes_ok.2 p (List.mem_toFinset.mp hp)
    have hsmall : ∀ q ∈ capPrimes8, q < 23 := by decide
    exact mem_filter.mpr ⟨Nat.mem_primesBelow.mpr ⟨hlt.trans_le hN, hprime⟩,
      fun hm => Nat.not_lt_of_ge hlo (hsmall p (List.mem_toFinset.mp hm))⟩
  have hall : ∀ p ∈ t, 2 ≤ p := fun p hp =>
    (Nat.mem_primesBelow.mp (mem_filter.mp hp).1).2.two_le
  have hge : (1000000532872520988585 / 1000000000000000000000 : ℝ) ≤
      ∏ p ∈ t, correctionFactor p :=
    correctionPrimes_lower.trans (Finset.prod_mono_set_of_one_le₀ correctionFactor_ge_one hsub)
  have hpos : 0 ≤ ∏ p ∈ t, f p := by
    refine prod_nonneg (fun p hp => ?_)
    exact div_nonneg (mul_nonneg (sq_nonneg _) (zeta_factor_pos p (hall p hp) 4 (by norm_num)).le)
      (zeta_factor_pos p (hall p hp) 3 (by norm_num)).le
  refine (mul_le_mul_of_nonneg_right hge hpos).trans_eq ?_
  rw [← prod_mul_distrib]
  exact prod_congr rfl (fun p hp => corrected_factor p (hall p hp))

end OddZetaCount.Round50
