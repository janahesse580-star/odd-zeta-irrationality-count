import OddZetaCount.FiniteCutoffs
import OddZetaCount.FullGridRank
import OddZetaCount.ClosedIntegral
import OddZetaCount.DirectedEuler
import OddZetaCount.RationalChebyshev
import OddZetaCount.ArithmeticEnvelope
import OddZetaCount.LatticeHeight
import OddZetaCount.Smith.IsolatedBandUnitMinor
import OddZetaCount.Smith.FiveScaleFamily
import OddZetaCount.Smith.FixedPrimeLayers

/-!
# Main Counting Theorems for Irrational Odd Zeta Values

Assembles the formal results of `OddZetaCount` directly against Mathlib's
`riemannZeta` (`Mathlib.NumberTheory.LSeries.RiemannZeta`):

1. `oddZetaIrrationalCount_all_five_cutoffs`:
   Unconditional finite cutoffs `N_1001 ≥ 4`, `N_10001 ≥ 12`, `N_100001 ≥ 43`,
   `N_1000001 ≥ 166`, and `N_10000001 ≥ 654`.
2. `oddZetaIrrationalCount_prime_two_thirds_over_log`:
   Unconditional asymptotic polynomial lower bound directly on Mathlib's `riemannZeta`:
   `∃ c > 0, ∀ᶠ k in atTop, c * ((2k+3)^(2/3) / log(2k+3)) ≤ oddZetaIrrationalCount (2k+3)`.
3. `fifteenPrime_counting_constant_gt_172553601`:
   Unconditional certified lower bound `> 1.72553601` for the 15-prime counting constant
   `(K₁₅ - γ₁₅) * (3 π² / (16 (Z₁₅² / γ₁₅ - W)))^(1/3)` for all `W₁₅Lower ≤ W < Z₁₅²/γ₁₅`.
4. `fifteenPrime_within_point_seven_percent_of_ceiling`:
   The constant `1.72553601` exceeds `99.3%` of the exact limiting arithmetic ceiling
   `(9 π² G² / 64)^(1/3) ∈ (1.73723, 1.73725)`.
5. `fixedSpan_budget_implies_MainCountingStatement` and
   `fifteenPrime_MainCountingStatement_of_fixedSpan`:
   Conditional bridge from the fixed-span budget `F(1) = π² / 8` and the
   15-prime constant to the counting statement, assuming the eventual estimate `hstep`.
-/

noncomputable section
set_option autoImplicit false

namespace OddZetaCount

open Filter Finset Real OddZetaPNT
open scoped BigOperators

/-! ## Part 1: Bundled unconditional finite cutoffs on `riemannZeta` -/

/-- All five unconditional finite cutoffs directly on Mathlib's `riemannZeta`. -/
theorem oddZetaIrrationalCount_all_five_cutoffs :
    4 ≤ oddZetaIrrationalCount 1001 ∧
    12 ≤ oddZetaIrrationalCount 10001 ∧
    43 ≤ oddZetaIrrationalCount 100001 ∧
    166 ≤ oddZetaIrrationalCount 1000001 ∧
    654 ≤ oddZetaIrrationalCount 10000001 :=
  ⟨oddZetaIrrationalCount_1001_ge_4,
   oddZetaIrrationalCount_10001_ge_12,
   oddZetaIrrationalCount_100001_ge_43,
   oddZetaIrrationalCount_1000001_ge_166,
   oddZetaIrrationalCount_10000001_ge_654⟩

/-! ## Part 2: Unconditional `s^(2/3) / log s` lower bound directly on `riemannZeta` -/

/-- Elementary fourth-root bound on `Real.log x`: for `x ≥ 1`, `log x ≤ 4 * x^(1/4)`. -/
private lemma log_le_four_rpow_quarter {x : ℝ} (hx : 1 ≤ x) :
    Real.log x ≤ 4 * x ^ ((1 : ℝ) / 4) := by
  have hxpos : 0 < x := by linarith
  have h1 : Real.log (x ^ ((1 : ℝ) / 4)) ≤ x ^ ((1 : ℝ) / 4) - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hxpos _)
  rw [Real.log_rpow hxpos] at h1
  linarith

/-- For `m ≥ 2`, `log (2 * m) ≤ 2 * log m`. -/
private lemma log_two_mul_le_two_log {m : ℕ} (hm : 2 ≤ m) :
    Real.log (2 * (m : ℝ)) ≤ 2 * Real.log (m : ℝ) := by
  have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hle : (2 : ℝ) * (m : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
  have h1 : Real.log (2 * (m : ℝ)) ≤ Real.log ((m : ℝ) ^ 2) :=
    Real.log_le_log (by positivity) hle
  rw [Real.log_pow] at h1
  simpa using h1

/-- Dyadic prime set `Bset(m) = {p prime : m < p ≤ 2 * m}`. -/
private def dyadicPrimes (m : ℕ) : Finset ℕ :=
  (Nat.primesLE (2 * m)).filter (fun p => m < p)

private lemma primeIntervalMass_two_eq (m : ℕ) :
    primeIntervalMass m 1 (2 : ℝ) = ∑ p ∈ dyadicPrimes m, Real.log (p : ℝ) := by
  unfold primeIntervalMass dyadicPrimes
  have hfloor : ⌊(2 : ℝ) * (m : ℝ)⌋₊ = 2 * m := by
    rw [← Nat.cast_two, ← Nat.cast_mul, Nat.floor_natCast]
  rw [hfloor]
  congr 1
  ext p
  simp [Nat.cast_lt]

/-- Single-scale dyadic prime cutoff step: with opaque `s, m, Bset, K, Z, r, u, q_den, L_num`,
applies `finite_cutoff_criterion` (`τ = 7/4`) to conclude
`(1 / 16000) * s^(2/3) / log s ≤ oddZetaIrrationalCount s`. -/
private lemma dyadic_prime_cutoff_step {s m : ℕ} (hs_odd : Odd s) (hs3 : 3 ≤ s)
    (hm_ge_400k : 400000 ≤ m)
    (hm_le_real : (m : ℝ) ≤ (1 / 1000 : ℝ) * (s : ℝ) ^ ((2 : ℝ) / 3))
    (hm_ge_half : (1 / 2000 : ℝ) * (s : ℝ) ^ ((2 : ℝ) / 3) ≤ (m : ℝ))
    (Bset : Finset ℕ) (hBprime : ∀ p ∈ Bset, p.Prime ∧ p ≤ 2 * m) (hBgt : ∀ p ∈ Bset, m < p)
    (hsum_lo : (1 / 2 : ℝ) * (m : ℝ) ≤ ∑ p ∈ Bset, Real.log (p : ℝ))
    (hsum_hi : ∑ p ∈ Bset, Real.log (p : ℝ) ≤ (3 / 2 : ℝ) * (m : ℝ)) :
    (1 / 16000 : ℝ) * ((s : ℝ) ^ ((2 : ℝ) / 3) / Real.log (s : ℝ)) ≤
      (oddZetaIrrationalCount s : ℝ) := by
  have hmR_ge : (400000 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge_400k
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (show 0 < s by omega)
  have hs_ge1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (show 1 ≤ s by omega)
  have hs23_le_s : (s : ℝ) ^ ((2 : ℝ) / 3) ≤ (s : ℝ) := by
    calc
      (s : ℝ) ^ ((2 : ℝ) / 3) ≤ (s : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hs_ge1 (by norm_num)
      _ = (s : ℝ) := Real.rpow_one _
  have hm_le_s_div : (m : ℝ) ≤ (s : ℝ) / 1000 := by linarith only [hm_le_real, hs23_le_s]
  have hs_ge_big : (400000000 : ℝ) ≤ (s : ℝ) := by linarith only [hmR_ge, hm_le_s_div]
  have hlogm_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by linarith only [hmR_ge])
  have hlogm_ge1 : (1 : ℝ) ≤ Real.log (m : ℝ) := by
    have : Real.exp 1 ≤ (m : ℝ) := (Real.exp_one_lt_d9.le).trans (by linarith only [hmR_ge])
    exact (Real.le_log_iff_exp_le (by linarith only [hmR_ge])).mpr this
  have hlog2m_le : Real.log (2 * (m : ℝ)) ≤ 2 * Real.log (m : ℝ) :=
    log_two_mul_le_two_log (by omega)
  -- Abstract `K = Bset.card` and `Z = ∑ p ∈ Bset, (p - 1)` as opaque `ℕ`s:
  obtain ⟨K, hK_eq⟩ : ∃ K : ℕ, K = Bset.card := ⟨Bset.card, rfl⟩
  obtain ⟨Z, hZ_eq⟩ : ∃ Z : ℕ, Z = ∑ p ∈ Bset, (p - 1) := ⟨∑ p ∈ Bset, (p - 1), rfl⟩
  have hK_le : (K : ℝ) ≤ (3 / 2 : ℝ) * (m : ℝ) / Real.log (m : ℝ) := by
    rw [le_div_iff₀ hlogm_pos]
    have h1 : (K : ℝ) * Real.log (m : ℝ) ≤ ∑ p ∈ Bset, Real.log (p : ℝ) := by
      have hconst : (K : ℝ) * Real.log (m : ℝ) = ∑ _p ∈ Bset, Real.log (m : ℝ) := by
        simp [hK_eq]
      rw [hconst]
      refine Finset.sum_le_sum (fun p hp => Real.log_le_log (by linarith [hmR_ge]) ?_)
      exact_mod_cast (hBgt p hp).le
    exact h1.trans hsum_hi
  have hK_ge : (1 / 4 : ℝ) * (m : ℝ) / Real.log (m : ℝ) ≤ (K : ℝ) := by
    rw [div_le_iff₀ hlogm_pos]
    have h1 : ∑ p ∈ Bset, Real.log (p : ℝ) ≤ (K : ℝ) * (2 * Real.log (m : ℝ)) := by
      have hconst : (K : ℝ) * (2 * Real.log (m : ℝ)) = ∑ _p ∈ Bset, (2 * Real.log (m : ℝ)) := by
        simp [hK_eq]
      rw [hconst]
      refine Finset.sum_le_sum (fun p hp => (Real.log_le_log (Nat.cast_pos.mpr (hBprime p hp).1.pos)
        (by exact_mod_cast (hBprime p hp).2)).trans hlog2m_le)
    linarith [hsum_lo, h1]
  -- Lower bound `K ≥ 20` via `log m ≤ 4 * m^(1/4)`:
  have hm14_ge : (24 : ℝ) ≤ (m : ℝ) ^ ((1 : ℝ) / 4) := by
    have hpow : ((24 : ℝ) ^ (4 : ℕ)) ≤ (m : ℝ) := by norm_num; linarith [hmR_ge]
    have h1 := Real.rpow_le_rpow (by norm_num) hpow (show (0 : ℝ) ≤ 1 / 4 by norm_num)
    rw [← Real.rpow_natCast (24 : ℝ) 4, ← Real.rpow_mul (by norm_num),
        show ((4 : ℕ) : ℝ) * (1 / 4) = 1 by norm_num, Real.rpow_one] at h1
    exact h1
  have hlogm_le_4 : Real.log (m : ℝ) ≤ 4 * (m : ℝ) ^ ((1 : ℝ) / 4) :=
    log_le_four_rpow_quarter (by linarith [hmR_ge])
  have hsqrt_eq : Real.sqrt (m : ℝ) = ((m : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (by linarith [hmR_ge])]
    norm_num
  have hlogm_le_div : Real.log (m : ℝ) ≤ Real.sqrt (m : ℝ) / 6 := by
    nlinarith only [hm14_ge, hlogm_le_4, hsqrt_eq]
  have hsqrtm_ge : (600 : ℝ) ≤ Real.sqrt (m : ℝ) := by
    have : (600 : ℝ) ^ 2 ≤ (m : ℝ) := by linarith only [hmR_ge]
    exact (Real.le_sqrt (by norm_num) (Nat.cast_nonneg m)).mpr this
  have hK_ge_20 : 20 ≤ K := by
    have h1 : (20 : ℝ) ≤ (K : ℝ) := by
      have hm_eq : (m : ℝ) = Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) := (Real.mul_self_sqrt (Nat.cast_nonneg m)).symm
      have h2 : (20 : ℝ) * Real.log (m : ℝ) ≤ (1 / 4 : ℝ) * (m : ℝ) := by
        nlinarith only [hm_eq, hlogm_le_div, hsqrtm_ge]
      have h3 : (20 : ℝ) ≤ (1 / 4 : ℝ) * (m : ℝ) / Real.log (m : ℝ) := (le_div_iff₀ hlogm_pos).mpr h2
      linarith only [h3, hK_ge]
    exact_mod_cast h1
  -- Totient sum bounds `m * K ≤ Z ≤ 2 * m * K`:
  have hZ_ge : m * K ≤ Z := by
    rw [hZ_eq]
    have hconst : m * K = ∑ _p ∈ Bset, m := by simp [hK_eq, mul_comm]
    rw [hconst]
    refine Finset.sum_le_sum (fun p hp => ?_)
    have := hBgt p hp; omega
  have hZ_le : Z ≤ 2 * m * K := by
    rw [hZ_eq]
    have hconst : 2 * m * K = ∑ _p ∈ Bset, (2 * m) := by simp [hK_eq, mul_comm]
    rw [hconst]
    refine Finset.sum_le_sum (fun p hp => ?_)
    have := (hBprime p hp).2; omega
  -- Abstract `r, u, q_den, L_num`:
  obtain ⟨r, hr_eq⟩ : ∃ r : ℕ, r = 3 * K / 4 := ⟨3 * K / 4, rfl⟩
  obtain ⟨u, hu_eq⟩ : ∃ u : ℕ, u = K - r := ⟨K - r, rfl⟩
  have hrK : r < K := by omega
  have h3u_le_K : 3 * u ≤ K := by omega
  have hK_le_4u : K ≤ 4 * u := by omega
  have hu_pos : 0 < u := by omega
  have h2r_le : 2 * r ≤ s - 1 := by
    have h1 : (2 * r : ℝ) ≤ (s : ℝ) - 1 := by
      have hrK' : (r : ℝ) ≤ (K : ℝ) := by exact_mod_cast hrK.le
      have hK_le_m : (K : ℝ) ≤ (3 / 2 : ℝ) * (m : ℝ) := by
        have hdiv : (3 / 2 : ℝ) * (m : ℝ) / Real.log (m : ℝ) ≤ (3 / 2 : ℝ) * (m : ℝ) :=
          div_le_self (by positivity) hlogm_ge1
        linarith [hK_le, hdiv]
      linarith [hrK', hK_le_m, hm_le_s_div, hs_ge_big]
    have h2 : 2 * r + 1 ≤ s := by
      have hcast : ((2 * r + 1 : ℕ) : ℝ) ≤ (s : ℝ) := by push_cast; linarith [h1]
      exact_mod_cast hcast
    omega
  obtain ⟨q_den, hq_eq⟩ : ∃ q : ℕ, q = Nat.sqrt m := ⟨Nat.sqrt m, rfl⟩
  have hq_sq_le : q_den ^ 2 ≤ m := by
    rw [hq_eq]; simpa [sq] using Nat.sqrt_le m
  have hq_le_sqrt : (q_den : ℝ) ≤ Real.sqrt (m : ℝ) :=
    (Real.le_sqrt (Nat.cast_nonneg q_den) (Nat.cast_nonneg m)).mpr (by exact_mod_cast hq_sq_le)
  have hq_ge_half : Real.sqrt (m : ℝ) / 2 ≤ (q_den : ℝ) := by
    have hlt : m < (q_den + 1) ^ 2 := by rw [hq_eq]; simpa [sq] using Nat.lt_succ_sqrt m
    have hltR : (m : ℝ) < ((q_den : ℝ) + 1) ^ 2 := by exact_mod_cast hlt
    have hsqrt_lt : Real.sqrt (m : ℝ) < (q_den : ℝ) + 1 := by
      have := Real.sqrt_lt_sqrt (Nat.cast_nonneg m) hltR
      rwa [Real.sqrt_sq (by positivity)] at this
    linarith [hsqrt_lt, hsqrtm_ge]
  have hq_pos : 0 < q_den := by
    have : (0 : ℝ) < (q_den : ℝ) := by linarith [hq_ge_half, hsqrtm_ge]
    exact_mod_cast this
  obtain ⟨L_num, hL_eq⟩ : ∃ L : ℕ, L = Nat.ceil (Real.log (2 * (m : ℝ))) := ⟨_, rfl⟩
  have hL_ge : Real.log (2 * (m : ℝ)) ≤ (L_num : ℝ) := by rw [hL_eq]; exact Nat.le_ceil _
  have hL_le : (L_num : ℝ) ≤ 3 * Real.log (m : ℝ) := by
    have hlt := (Nat.ceil_lt_add_one (Real.log_nonneg (by linarith [hmR_ge] : (1 : ℝ) ≤ 2 * (m : ℝ)))).le
    rw [← hL_eq] at hlt
    linarith [hlt, hlog2m_le, hlogm_ge1]
  have hL_pos : 0 < L_num := by
    have hlog2_gt : (1 : ℝ) ≤ Real.log (2 * (m : ℝ)) :=
      hlogm_ge1.trans (Real.log_le_log (by linarith [hmR_ge]) (by linarith [hmR_ge]))
    have : (0 : ℝ) < (L_num : ℝ) := by linarith [hL_ge, hlog2_gt]
    exact_mod_cast this
  let η : ℚ := (L_num : ℚ) / (q_den : ℚ)
  have hη0 : 0 < η := div_pos (Nat.cast_pos.mpr hL_pos) (Nat.cast_pos.mpr hq_pos)
  have hη_eq : (η : ℝ) = (L_num : ℝ) / (q_den : ℝ) := by dsimp [η]; push_cast; rfl
  have hη_le_one : (η : ℝ) ≤ 1 := by
    rw [hη_eq, div_le_one (Nat.cast_pos.mpr hq_pos)]
    linarith [hL_le, hlogm_le_div, hq_ge_half]
  -- Key cubic bound: `m * √m ≤ s / 30000`!
  have hmsqrt_le : (m : ℝ) * Real.sqrt (m : ℝ) ≤ (s : ℝ) / 30000 := by
    have hsq : ((m : ℝ) * Real.sqrt (m : ℝ)) ^ 2 ≤ ((s : ℝ) / 30000) ^ 2 := by
      have h1 : ((m : ℝ) * Real.sqrt (m : ℝ)) ^ 2 = (m : ℝ) ^ 3 := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]; ring
      have h2 : (m : ℝ) ^ 3 ≤ ((1 / 1000 : ℝ) * (s : ℝ) ^ ((2 : ℝ) / 3)) ^ 3 :=
        pow_le_pow_left₀ (Nat.cast_nonneg m) hm_le_real 3
      have h3 : ((1 / 1000 : ℝ) * (s : ℝ) ^ ((2 : ℝ) / 3)) ^ 3 = (1 / 1000000000 : ℝ) * (s : ℝ) ^ 2 := by
        rw [mul_pow, ← Real.rpow_natCast ((s : ℝ) ^ ((2 : ℝ) / 3)) 3, ← Real.rpow_mul hs_pos.le,
            show ((2 : ℝ) / 3) * (3 : ℕ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
        norm_num
      have h4 : (1 / 1000000000 : ℝ) * (s : ℝ) ^ 2 ≤ ((s : ℝ) / 30000) ^ 2 := by
        have hsn : 0 ≤ (s : ℝ) ^ 2 := sq_nonneg (s : ℝ)
        linarith only [hsn]
      linarith only [h1, h2, h3, h4]
    have hnonneg2 : 0 ≤ (s : ℝ) / 30000 := by positivity
    by_contra hlt
    push Not at hlt
    have hmul : ((s : ℝ) / 30000) ^ 2 < ((m : ℝ) * Real.sqrt (m : ℝ)) ^ 2 := by
      have := mul_lt_mul'' hlt hlt hnonneg2 hnonneg2
      simpa [sq] using this
    linarith only [hsq, hmul]
  have hDstar_le : (9 / 2 : ℝ) * (1 + (η : ℝ)) * (Z : ℝ) / (u : ℝ) ≤ 72 * (m : ℝ) := by
    have huR : (0 : ℝ) < (u : ℝ) := Nat.cast_pos.mpr hu_pos
    rw [div_le_iff₀ huR]
    have hZR : (Z : ℝ) ≤ 2 * (m : ℝ) * (K : ℝ) := by exact_mod_cast hZ_le
    have hKR : (K : ℝ) ≤ 4 * (u : ℝ) := by exact_mod_cast hK_le_4u
    have hηR : (0 : ℝ) ≤ (η : ℝ) := by exact_mod_cast hη0.le
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hZ0 : (0 : ℝ) ≤ (Z : ℝ) := Nat.cast_nonneg Z
    nlinarith only [hZR, hKR, hηR, hη_le_one, hm0, hZ0]
  have hdstar_le : (9 / 2 : ℝ) * (η : ℝ) * (Z : ℝ) ≤ 81 * ((m : ℝ) * Real.sqrt (m : ℝ)) := by
    have hη_bd : (η : ℝ) ≤ 6 * Real.log (m : ℝ) / Real.sqrt (m : ℝ) := by
      rw [hη_eq, div_le_div_iff₀ (Nat.cast_pos.mpr hq_pos) (by linarith only [hsqrtm_ge])]
      nlinarith only [hL_le, hq_ge_half, hlogm_pos, hsqrtm_ge]
    have hZ_bd : (Z : ℝ) ≤ 3 * (m : ℝ) ^ 2 / Real.log (m : ℝ) := by
      have hZR : (Z : ℝ) ≤ 2 * (m : ℝ) * (K : ℝ) := by exact_mod_cast hZ_le
      have hmul := mul_le_mul_of_nonneg_left hK_le (by positivity : (0 : ℝ) ≤ 2 * (m : ℝ))
      have hrew : 2 * (m : ℝ) * ((3 / 2 : ℝ) * (m : ℝ) / Real.log (m : ℝ)) = 3 * (m : ℝ) ^ 2 / Real.log (m : ℝ) := by
        field_simp [hlogm_pos.ne']
      linarith only [hZR, hmul, hrew]
    have hprod := mul_le_mul hη_bd hZ_bd (Nat.cast_nonneg Z) (by positivity)
    have hrew : 6 * Real.log (m : ℝ) / Real.sqrt (m : ℝ) * (3 * (m : ℝ) ^ 2 / Real.log (m : ℝ)) =
        18 * ((m : ℝ) * Real.sqrt (m : ℝ)) := by
      have hsqrt_pos : 0 < Real.sqrt (m : ℝ) := by linarith only [hsqrtm_ge]
      have hsq : Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) = (m : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg m)
      have hmul : 6 * Real.log (m : ℝ) / Real.sqrt (m : ℝ) * (3 * (m : ℝ) ^ 2 / Real.log (m : ℝ)) * Real.sqrt (m : ℝ) =
          18 * ((m : ℝ) * Real.sqrt (m : ℝ)) * Real.sqrt (m : ℝ) := by
        field_simp [hlogm_pos.ne', hsqrt_pos.ne']
        nlinarith only [hsq]
      exact mul_right_cancel₀ hsqrt_pos.ne' hmul
    linarith only [hprod, hrew]
  have hI74 := growthRateI_7_4_bounds
  have hIlo : (18025 / 10000 : ℝ) ≤ growthRateI ((7 / 4 : ℚ) : ℝ) := by simpa using hI74.1
  have hIhi : growthRateI ((7 / 4 : ℚ) : ℝ) ≤ (18026 / 10000 : ℝ) := by simpa using hI74.2
  have hcut : r + 1 ≤ oddZetaIrrationalCount s := by
    refine finite_cutoff_criterion (pMax := 2 * m) (r := r) hs_odd hs3 Bset (by omega) hBprime (by rwa [← hK_eq]) h2r_le
      (7 / 4) η (by norm_num) hη0 ?_ ?_ ?_
    · rw [← hK_eq, ← hZ_eq, ← hu_eq]
      have huR : (0 : ℝ) < (u : ℝ) := Nat.cast_pos.mpr hu_pos
      rw [le_div_iff₀ huR]
      have hZR : (m : ℝ) * (K : ℝ) ≤ (Z : ℝ) := by exact_mod_cast hZ_ge
      have h3uR : 3 * (u : ℝ) ≤ (K : ℝ) := by exact_mod_cast h3u_le_K
      have hηpos : (0 : ℝ) < (η : ℝ) := by exact_mod_cast hη0
      have hZ0 : (0 : ℝ) ≤ (Z : ℝ) := Nat.cast_nonneg Z
      have h92 : (1 : ℝ) + 2 * ((7 / 4 : ℚ) : ℝ) = 9 / 2 := by push_cast; norm_num
      rw [h92]
      push_cast
      nlinarith only [hZR, h3uR, hηpos, huR, hmR_ge, hZ0]
    · rw [← hK_eq, ← hZ_eq, ← hu_eq]
      have h92 : (1 : ℝ) + 2 * ((7 / 4 : ℚ) : ℝ) = 9 / 2 := by push_cast; norm_num
      rw [h92]
      linarith only [hDstar_le, hdstar_le, hmsqrt_le, hm_le_s_div, hs_ge_big]
    · rw [← hK_eq, ← hZ_eq, ← hu_eq]
      have h92 : (1 : ℝ) + 2 * ((7 / 4 : ℚ) : ℝ) = 9 / 2 := by push_cast; norm_num
      rw [h92]
      set Dval : ℝ := (9 / 2 : ℝ) * (1 + (η : ℝ)) * (Z : ℝ) / (u : ℝ)
      set dval : ℝ := (9 / 2 : ℝ) * (η : ℝ) * (Z : ℝ)
      have hDval0 : 0 ≤ Dval := by
        have hηpos : (0 : ℝ) < (η : ℝ) := by exact_mod_cast hη0
        positivity
      have hdec_pos : (9 / 10 : ℝ) * (s : ℝ) ≤ (s : ℝ) - Dval - dval - 2 := by
        linarith only [hDstar_le, hdstar_le, hmsqrt_le, hm_le_s_div, hs_ge_big]
      have hΛ_le : ((2 * m : ℕ) : ℝ) * Real.log ((2 * m : ℕ) : ℝ) / (((2 * m : ℕ) : ℝ) - 1) ≤
          2 * (L_num : ℝ) := by
        push_cast
        rw [div_le_iff₀ (by linarith only [hmR_ge])]
        have h1 : (2 * (m : ℝ)) * Real.log (2 * (m : ℝ)) ≤ (2 * (m : ℝ)) * (L_num : ℝ) :=
          mul_le_mul_of_nonneg_left hL_ge (by positivity)
        have hL0 : (0 : ℝ) ≤ (L_num : ℝ) := Nat.cast_nonneg L_num
        nlinarith only [h1, hL0, hmR_ge]
      have hL_ge1 : (1 : ℝ) ≤ (L_num : ℝ) := by exact_mod_cast hL_pos
      have hnum_le : Dval * (((2 * m : ℕ) : ℝ) * Real.log ((2 * m : ℕ) : ℝ) / (((2 * m : ℕ) : ℝ) - 1) +
            growthRateI ((7 / 4 : ℚ) : ℝ)) + growthRateI ((7 / 4 : ℚ) : ℝ) ≤
          (4 * Dval + 2) * (L_num : ℝ) := by
        have h1 : ((2 * m : ℕ) : ℝ) * Real.log ((2 * m : ℕ) : ℝ) / (((2 * m : ℕ) : ℝ) - 1) +
            growthRateI ((7 / 4 : ℚ) : ℝ) ≤ 4 * (L_num : ℝ) := by linarith only [hΛ_le, hIhi, hL_ge1]
        nlinarith only [h1, hDval0, hIhi, hL_ge1]
      have hdiv_le : (Dval * (((2 * m : ℕ) : ℝ) * Real.log ((2 * m : ℕ) : ℝ) / (((2 * m : ℕ) : ℝ) - 1) +
            growthRateI ((7 / 4 : ℚ) : ℝ)) + growthRateI ((7 / 4 : ℚ) : ℝ)) / (η : ℝ) ≤
          (4 * (72 * (m : ℝ)) + 2) * Real.sqrt (m : ℝ) := by
        have hηpos : (0 : ℝ) < (η : ℝ) := by exact_mod_cast hη0
        have hstep1 := div_le_div_of_nonneg_right hnum_le hηpos.le
        have hstep2 : (4 * Dval + 2) * (L_num : ℝ) / (η : ℝ) = (4 * Dval + 2) * (q_den : ℝ) := by
          rw [hη_eq]
          have hLne : (L_num : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL_pos.ne'
          have hqne : (q_den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq_pos.ne'
          field_simp [hLne, hqne]
        rw [hstep2] at hstep1
        have hstep3 : (4 * Dval + 2) * (q_den : ℝ) ≤ (4 * (72 * (m : ℝ)) + 2) * Real.sqrt (m : ℝ) :=
          mul_le_mul (by linarith only [hDstar_le]) hq_le_sqrt (Nat.cast_nonneg q_den) (by positivity)
        exact hstep1.trans hstep3
      have hdiv_s : (4 * (72 * (m : ℝ)) + 2) * Real.sqrt (m : ℝ) ≤ (1 / 100 : ℝ) * (s : ℝ) := by
        have h2sqrt : 2 * Real.sqrt (m : ℝ) ≤ (m : ℝ) * Real.sqrt (m : ℝ) := by nlinarith only [hmR_ge, hsqrtm_ge]
        linarith only [h2sqrt, hmsqrt_le]
      have hmid : ((s : ℝ) - Dval - dval - 2) * (18025 / 10000 : ℝ) ≤
          ((s : ℝ) - Dval - dval - 2) * growthRateI ((7 / 4 : ℚ) : ℝ) :=
        mul_le_mul_of_nonneg_left hIlo (by linarith only [hdec_pos, hs_pos])
      linarith only [hdec_pos, hdiv_le, hdiv_s, hmid, hs_pos]
  -- Convert `r + 1 ≤ oddZetaIrrationalCount s` to `(1 / 16000) * s^(2/3) / log s ≤ oddZetaIrrationalCount s`:
  have hr_ge_halfK : (K : ℝ) / 2 ≤ ((r + 1 : ℕ) : ℝ) := by
    have hnat : K ≤ 2 * (r + 1) := by omega
    have hcast : (K : ℝ) ≤ ((2 * (r + 1) : ℕ) : ℝ) := by exact_mod_cast hnat
    push_cast at hcast ⊢; linarith only [hcast]
  have hlogm_le_logs : Real.log (m : ℝ) ≤ Real.log (s : ℝ) :=
    Real.log_le_log (by linarith only [hmR_ge]) (by linarith only [hm_le_s_div, hs_ge_big])
  have hlogs_pos : 0 < Real.log (s : ℝ) := lt_of_lt_of_le hlogm_pos hlogm_le_logs
  have hfinal : (1 / 16000 : ℝ) * ((s : ℝ) ^ ((2 : ℝ) / 3) / Real.log (s : ℝ)) ≤ ((r + 1 : ℕ) : ℝ) := by
    have h1 : (1 / 16000 : ℝ) * ((s : ℝ) ^ ((2 : ℝ) / 3) / Real.log (s : ℝ)) ≤
        (1 / 8 : ℝ) * (m : ℝ) / Real.log (s : ℝ) := by
      have hrew : (1 / 16000 : ℝ) * ((s : ℝ) ^ ((2 : ℝ) / 3) / Real.log (s : ℝ)) =
          ((1 / 16000 : ℝ) * (s : ℝ) ^ ((2 : ℝ) / 3)) / Real.log (s : ℝ) := by ring
      rw [hrew]
      apply div_le_div_of_nonneg_right _ hlogs_pos.le
      linarith only [hm_ge_half]
    have h2 : (1 / 8 : ℝ) * (m : ℝ) / Real.log (s : ℝ) ≤ (1 / 8 : ℝ) * (m : ℝ) / Real.log (m : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) hlogm_pos hlogm_le_logs
    have h3 : (1 / 8 : ℝ) * (m : ℝ) / Real.log (m : ℝ) ≤ (K : ℝ) / 2 := by
      have hhalf : (1 / 8 : ℝ) * (m : ℝ) / Real.log (m : ℝ) = ((1 / 4 : ℝ) * (m : ℝ) / Real.log (m : ℝ)) / 2 := by ring
      linarith only [hK_ge, hhalf]
    linarith only [h1, h2, h3, hr_ge_halfK]
  have hcutR : ((r + 1 : ℕ) : ℝ) ≤ (oddZetaIrrationalCount s : ℝ) := by exact_mod_cast hcut
  exact hfinal.trans hcutR

/-- **Unconditional asymptotic lower bound directly on Mathlib's `riemannZeta`**:
there exists `c > 0` (explicitly `c = 1 / 16000`) such that for all sufficiently large odd
`s = 2k + 3`, at least `c * s^(2/3) / log s` of `ζ(3), ζ(5), ..., ζ(s)` are irrational. -/
theorem oddZetaIrrationalCount_prime_two_thirds_over_log :
    ∃ c : ℝ, 0 < c ∧
      ∀ᶠ k : ℕ in atTop,
        c * (((2 * k + 3 : ℕ) : ℝ) ^ ((2 : ℝ) / 3) / Real.log ((2 * k + 3 : ℕ) : ℝ)) ≤
          (oddZetaIrrationalCount (2 * k + 3) : ℝ) := by
  refine ⟨1 / 16000, by norm_num, ?_⟩
  have hlim2 := auxPrime_log_sum_div_tendsto 2 (by norm_num)
  have hmem : Set.Ioo ((1 : ℝ) / 2) ((3 : ℝ) / 2) ∈ nhds (((2 : ℕ) : ℝ) - 1) := by
    push_cast; exact Ioo_mem_nhds (by norm_num) (by norm_num)
  have hev_m : ∀ᶠ m : ℕ in atTop,
      (1 / 2 : ℝ) * (m : ℝ) ≤ ∑ p ∈ dyadicPrimes m, Real.log (p : ℝ) ∧
      ∑ p ∈ dyadicPrimes m, Real.log (p : ℝ) ≤ (3 / 2 : ℝ) * (m : ℝ) := by
    filter_upwards [hlim2.eventually hmem, eventually_gt_atTop (0 : ℕ)] with m hm hmp
    rw [Nat.cast_ofNat, primeIntervalMass_two_eq] at hm
    have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hmp
    exact ⟨(le_div_iff₀ hmpos).mp hm.1.le, (div_le_iff₀ hmpos).mp hm.2.le⟩
  rcases eventually_atTop.mp hev_m with ⟨M0, hM0⟩
  let M1 : ℕ := max M0 400000
  have h3 : Tendsto (fun k : ℕ => (1 / 1000 : ℝ) * ((2 * k + 3 : ℕ) : ℝ) ^ ((2 : ℝ) / 3))
      atTop atTop := by
    have h1 : Tendsto (fun k : ℕ => ((2 * k + 3 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp
        (Filter.tendsto_atTop_atTop.mpr (fun N => ⟨N, fun k hk => by omega⟩))
    have h2 : Tendsto (fun k : ℕ => ((2 * k + 3 : ℕ) : ℝ) ^ ((2 : ℝ) / 3)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num)).comp h1
    exact h2.const_mul_atTop (by norm_num)
  filter_upwards [h3.eventually (eventually_ge_atTop (M1 : ℝ))] with k hk_ge
  have hm_ge : M1 ≤ ⌊(1 / 1000 : ℝ) * ((2 * k + 3 : ℕ) : ℝ) ^ ((2 : ℝ) / 3)⌋₊ :=
    Nat.le_floor hk_ge
  set m : ℕ := ⌊(1 / 1000 : ℝ) * ((2 * k + 3 : ℕ) : ℝ) ^ ((2 : ℝ) / 3)⌋₊
  have hm_ge_M0 : M0 ≤ m := le_trans (le_max_left _ _) hm_ge
  have hm_ge_400k : 400000 ≤ m := le_trans (le_max_right _ _) hm_ge
  have hm_le_real : (m : ℝ) ≤ (1 / 1000 : ℝ) * ((2 * k + 3 : ℕ) : ℝ) ^ ((2 : ℝ) / 3) :=
    Nat.floor_le (by positivity)
  have hm_ge_half : (1 / 2000 : ℝ) * ((2 * k + 3 : ℕ) : ℝ) ^ ((2 : ℝ) / 3) ≤ (m : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((1 / 1000 : ℝ) * ((2 * k + 3 : ℕ) : ℝ) ^ ((2 : ℝ) / 3))
    change (1 / 1000 : ℝ) * ((2 * k + 3 : ℕ) : ℝ) ^ ((2 : ℝ) / 3) < (m : ℝ) + 1 at hlt
    have hmR : (400000 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge_400k
    linarith
  have hBprime : ∀ p ∈ dyadicPrimes m, p.Prime ∧ p ≤ 2 * m := by
    intro p hp
    simp only [dyadicPrimes, Finset.mem_filter, Nat.mem_primesLE] at hp
    exact ⟨hp.1.2, hp.1.1⟩
  have hBgt : ∀ p ∈ dyadicPrimes m, m < p := by
    intro p hp
    simp only [dyadicPrimes, Finset.mem_filter] at hp
    exact hp.2
  exact dyadic_prime_cutoff_step ⟨k + 1, by ring⟩ (by omega) hm_ge_400k hm_le_real hm_ge_half
    (dyadicPrimes m) hBprime hBgt (hM0 m hm_ge_M0).1 (hM0 m hm_ge_M0).2

/-! ## Part 3: The 15-Prime Counting Constant `> 1.72553601` and Fixed-Span Bridge -/

/-- **Certified 15-prime counting constant** (`advances/paper.tex` Theorem 1 / §5):
For every `W ≥ W15Lower` (with `W < Z15² / γ₁₅`), the counting formula evaluates strictly above
`1.72553601`:
`(172553601 / 100000000 : ℝ) < (K15 - γ₁₅) * (3 π² / (16 (Z15² / γ₁₅ - W)))^(1/3)`. -/
theorem fifteenPrime_counting_constant_gt_172553601 {W : ℝ}
    (hW : W15Lower ≤ W) (hW_lt : W < Z15 ^ 2 / (gammaVal15 : ℝ)) :
    (172553601 / 100000000 : ℝ) <
      (K15 - (gammaVal15 : ℝ)) *
        (3 * Real.pi ^ 2 / (16 * (Z15 ^ 2 / (gammaVal15 : ℝ) - W))) ^ ((1 : ℝ) / 3) := by
  have hV_pos : 0 < Z15 ^ 2 / (gammaVal15 : ℝ) - W := sub_pos.mpr hW_lt
  have hcube := fifteenPrime_countingFormulaCube_gt hW hV_pos
  push_cast at hcube
  have hKγ_pos : 0 < K15 - (gammaVal15 : ℝ) := by
    have h1 : (0 : ℝ) < (172553601 / 100000000 : ℝ) ^ 3 := by norm_num
    have h2 : 0 < countingFormulaCube K15 Z15 W (gammaVal15 : ℝ) := h1.trans hcube
    unfold countingFormulaCube at h2
    have hfac : 0 < 3 * Real.pi ^ 2 / (16 * (Z15 ^ 2 / (gammaVal15 : ℝ) - W)) :=
      div_pos (mul_pos (by norm_num) (sq_pos_of_pos Real.pi_pos)) (by positivity)
    have hpow : 0 < (K15 - (gammaVal15 : ℝ)) ^ 3 := by nlinarith
    by_contra hle; push Not at hle
    have : (K15 - (gammaVal15 : ℝ)) ^ 3 ≤ 0 := by nlinarith [sq_nonneg (K15 - (gammaVal15 : ℝ))]
    linarith
  have hrpow := Real.rpow_lt_rpow (by positivity) hcube (show (0 : ℝ) < 1 / 3 by norm_num)
  rw [← Real.rpow_natCast (172553601 / 100000000 : ℝ) 3, ← Real.rpow_mul (by positivity),
      show ((3 : ℕ) : ℝ) * (1 / 3) = 1 by norm_num, Real.rpow_one] at hrpow
  unfold countingFormulaCube at hrpow
  rw [Real.mul_rpow (pow_nonneg hKγ_pos.le 3)
        (div_nonneg (mul_nonneg (by norm_num) (sq_nonneg Real.pi)) (by positivity)),
      ← Real.rpow_natCast (K15 - (gammaVal15 : ℝ)) 3, ← Real.rpow_mul hKγ_pos.le,
      show ((3 : ℕ) : ℝ) * (1 / 3) = 1 by norm_num, Real.rpow_one] at hrpow
  exact hrpow

/-- The proven 15-prime constant `1.72553601` reaches within `0.7%` of the exact limiting
arithmetic ceiling `(9 π² G² / 64)^(1/3)` (`> 0.993 * ceiling`). -/
theorem fifteenPrime_within_point_seven_percent_of_ceiling :
    (993 / 1000 : ℝ) * (9 * Real.pi ^ 2 * landauTotientG ^ 2 / 64) ^ ((1 : ℝ) / 3) <
      (172553601 / 100000000 : ℝ) := by
  have hceil := limiting_arithmetic_ceiling_interval.2
  push_cast at hceil
  linarith

/-- **Fixed-span analytic budget bridge to `MainCountingStatement`**:
Whenever `0 < K_val - γ`, `0 < V`, `L < (K_val - γ) * (3 π² / (16 V))^(1/3)`, and every
strictly feasible fixed-span pair `(r, β)` (`0 < r < 1`, `0 < β`, `(2 V / 3) β³ < F(r)`)
yields the eventual counting bound `∀ᶠ k, (K_val - γ) β ≤ normalizedCountRatio (2k + 3)`,
the asymptotic statement `MainCountingStatement L` holds. -/
theorem fixedSpan_budget_implies_MainCountingStatement
    {K_val γ V L : ℝ} (hKγ : 0 < K_val - γ) (hV : 0 < V)
    (hL : L < (K_val - γ) * (3 * Real.pi ^ 2 / (16 * V)) ^ ((1 : ℝ) / 3))
    (hstep : ∀ r β : ℝ, 0 < r → r < 1 → 0 < β → (2 * V / 3) * β ^ 3 < fixedSpanF r →
      ∀ᶠ k : ℕ in atTop, (K_val - γ) * β ≤ normalizedCountRatio (2 * k + 3)) :
    MainCountingStatement L := by
  set β_max : ℝ := (3 * Real.pi ^ 2 / (16 * V)) ^ ((1 : ℝ) / 3)
  have hβmax_pos : 0 < β_max := Real.rpow_pos_of_pos
    (div_pos (mul_pos (by norm_num) (sq_pos_of_pos Real.pi_pos)) (by positivity)) _
  let L' : ℝ := max L 0
  have hL'_lt : L' < (K_val - γ) * β_max :=
    max_lt hL (mul_pos hKγ hβmax_pos)
  let β : ℝ := (L' / (K_val - γ) + β_max) / 2
  have hβ_gt_ratio : L' / (K_val - γ) < β := by
    have : L' / (K_val - γ) < β_max := (div_lt_iff₀ hKγ).mpr (by linarith)
    dsimp [β]; linarith
  have hβ_lt_max : β < β_max := by
    have : L' / (K_val - γ) < β_max := (div_lt_iff₀ hKγ).mpr (by linarith)
    dsimp [β]; linarith
  have hβ_pos : 0 < β := by
    have : 0 ≤ L' / (K_val - γ) := div_nonneg (le_max_right L 0) hKγ.le
    linarith
  have hβ3 : β ^ 3 < 3 * Real.pi ^ 2 / (16 * V) := by
    have h1 := pow_lt_pow_left₀ hβ_lt_max hβ_pos.le (by norm_num : 3 ≠ 0)
    have h2 : β_max ^ 3 = 3 * Real.pi ^ 2 / (16 * V) := by
      dsimp [β_max]
      rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul
        (div_nonneg (mul_nonneg (by norm_num) (sq_nonneg Real.pi)) (by positivity)),
        show ((1 : ℝ) / 3) * (3 : ℕ) = 1 by norm_num, Real.rpow_one]
    linarith
  rcases exists_fixedSpan_ratio_lt hV hβ3 with ⟨r, hr0, hr1, hF⟩
  refine ⟨(K_val - γ) * β, ?_, hstep r β hr0 hr1 hβ_pos hF⟩
  have hL_le : L ≤ L' := le_max_left L 0
  have hlt : L' < (K_val - γ) * β := by
    have := mul_lt_mul_of_pos_left hβ_gt_ratio hKγ
    rwa [mul_div_cancel₀ _ hKγ.ne'] at this
  linarith

/-- Specialization of `fixedSpan_budget_implies_MainCountingStatement` to the 15-prime
target constant `1.72553601`. -/
theorem fifteenPrime_MainCountingStatement_of_fixedSpan {W : ℝ}
    (hW : W15Lower ≤ W) (hW_lt : W < Z15 ^ 2 / (gammaVal15 : ℝ))
    (hstep : ∀ r β : ℝ, 0 < r → r < 1 → 0 < β →
      (2 * (Z15 ^ 2 / (gammaVal15 : ℝ) - W) / 3) * β ^ 3 < fixedSpanF r →
      ∀ᶠ k : ℕ in atTop, (K15 - (gammaVal15 : ℝ)) * β ≤ normalizedCountRatio (2 * k + 3)) :
    MainCountingStatement (172553601 / 100000000 : ℝ) := by
  have hconst := fifteenPrime_counting_constant_gt_172553601 hW hW_lt
  have hV_pos : 0 < Z15 ^ 2 / (gammaVal15 : ℝ) - W := sub_pos.mpr hW_lt
  have hKγ_pos : 0 < K15 - (gammaVal15 : ℝ) := by
    have hfac : 0 < (3 * Real.pi ^ 2 / (16 * (Z15 ^ 2 / (gammaVal15 : ℝ) - W))) ^ ((1 : ℝ) / 3) :=
      Real.rpow_pos_of_pos (div_pos (mul_pos (by norm_num) (sq_pos_of_pos Real.pi_pos)) (by positivity)) _
    by_contra hle; push Not at hle
    have : (K15 - (gammaVal15 : ℝ)) *
        (3 * Real.pi ^ 2 / (16 * (Z15 ^ 2 / (gammaVal15 : ℝ) - W))) ^ ((1 : ℝ) / 3) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hle hfac.le
    linarith
  exact fixedSpan_budget_implies_MainCountingStatement hKγ_pos hV_pos hconst hstep

end OddZetaCount
