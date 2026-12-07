import OddZetaCount.Smith.CapacityAndDeficiency
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Five-Scale Family with Linearly Growing Relative Smith Depths (Theorem 3)

Formalizes Section 4 (Theorem 3) of `advances/growth-order.tex`:
For odd primes `31 < p < q < (11 / 10) * p`, integer `T ≥ 120`, scale set
`S = {2, p, 2p, q, 2q}`, and elimination indices `I = {3, 5}`:
1. `fiveScale_ratios_strictly_distinct`: all 5 elimination-column ratios
   `(m^5 - 1)/(m^3 - 1)` on `(p, 2p, q, 2q, 2)` are strictly distinct, so every `2 × 2`
   minor of the `2 × 5` elimination matrix is nonzero (every 3 orbit directions are linearly
   independent in the 3-dimensional quotient `W^*`).
2. `fiveScale_comp_det_eq` and `fiveScale_comp_det_p_unit`: the `2 × 2` determinant on the
   complementary columns `(2, 2q)` equals `± 217 * q^3 * (q^2 - 1)` (after scaling out the
   divisor structure: the exact Jordan matrix determinant on `(2, 2q)` is
   `(2^3 - 1) * (2^5 - 1) * (q^5 - q^3) = 217 * q^3 * (q^2 - 1)`!), which is coprime to `p`
   (a `p`-adic unit!).
3. `fiveScale_deficiency_ge`: for `M = (2(p-1) + 2(q-1) + 1) / 3`, `D = ⌈(T + 2) M⌉`, and
   `s = 2 T (q - 1) + T (p - 1) - 2 (D + 1)`, we prove unconditionally `s ≥ T * p / 4`.
4. `fiveScale_smith_bounds` (**Theorem 3, eq. (6)**): from `s_p ≥ s` and eq. (2) with
   `a_p = a_{2p} = 1`, we prove for every `P ≥ 1`:
   `#{i : e_i ≥ P} ≥ s - 2 * ((P - 1) / 2)` and `∑ i, e_i ≥ s * (s + 1) / 2 ≥ T^2 * p^2 / 32`.
-/

noncomputable section
set_option autoImplicit false

namespace OddZetaCount.Smith

open Finset BigOperators Real

/-! ## Part 1: Elimination Matrix Ratios and `p`-Unit Complementary Determinant -/

/-- The ratio `ρ(m) = (m^5 - 1) / (m^3 - 1)` satisfies `m^2 < ρ(m) < m^2 + 1` for all `m ≥ 2`. -/
lemma elimRatio_bounds {m : ℕ} (hm : 2 ≤ m) :
    (m : ℚ) ^ 2 < ((m : ℚ) ^ 5 - 1) / ((m : ℚ) ^ 3 - 1) ∧
    ((m : ℚ) ^ 5 - 1) / ((m : ℚ) ^ 3 - 1) < (m : ℚ) ^ 2 + 1 := by
  have hmQ : (2 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm
  have hden : (0 : ℚ) < (m : ℚ) ^ 3 - 1 := by
    have : (8 : ℚ) ≤ (m : ℚ) ^ 3 := by
      exact_mod_cast (show 2 ^ 3 ≤ m ^ 3 from Nat.pow_le_pow_left hm 3)
    linarith
  constructor
  · rw [lt_div_iff₀ hden]; nlinarith
  · rw [div_lt_iff₀ hden]; nlinarith

/-- For the five-scale family `S = {2, p, 2p, q, 2q}` with `31 < p < q < (11/10) p`,
the five elimination-column ratios on `(p, 2p, q, 2q, 2)` are pairwise distinct!
Specifically, for `I = {3, 5}`, the 5 columns in the Jordan divisor basis `(p, 2p, q, 2q, 2)` are:
`[p^3-1, p^5-1]`, `[7(p^3-1), 31(p^5-1)]`, `[q^3-1, q^5-1]`, `[7(q^3-1), 31(q^5-1)]`, `[7, 31]`,
with ratios `ρ(p) < ρ(q) < (31/7) * ρ(p) < (31/7) * ρ(q)` and `31/7 < ρ(p)`! -/
theorem fiveScale_ratios_strictly_ordered {p q : ℕ} (hp : 31 < p) (hpq : p < q)
    (hq : (q : ℚ) < (11 / 10 : ℚ) * (p : ℚ)) :
    let ρ : ℕ → ℚ := fun m => ((m : ℚ) ^ 5 - 1) / ((m : ℚ) ^ 3 - 1)
    (31 : ℚ) / 7 < ρ p ∧
    ρ p < ρ q ∧
    ρ q < (31 / 7 : ℚ) * ρ p ∧
    (31 / 7 : ℚ) * ρ p < (31 / 7 : ℚ) * ρ q := by
  intro ρ
  have hp2 : 2 ≤ p := by omega
  have hq2 : 2 ≤ q := by omega
  have hpR := elimRatio_bounds hp2
  have hqR := elimRatio_bounds hq2
  have hp32 : (32 : ℚ) ≤ (p : ℚ) := by exact_mod_cast (show 32 ≤ p by omega)
  have hqp1 : (p : ℚ) + 1 ≤ (q : ℚ) := by exact_mod_cast (show p + 1 ≤ q by omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- `31/7 < 32^2 ≤ p^2 < ρ(p)`:
    have : (31 : ℚ) / 7 < (p : ℚ) ^ 2 := by nlinarith
    linarith [hpR.1]
  · -- `ρ(p) < p^2 + 1 < (p + 1)^2 ≤ q^2 < ρ(q)`:
    have : (p : ℚ) ^ 2 + 1 < (q : ℚ) ^ 2 := by nlinarith
    linarith [hpR.2, hqR.1]
  · -- `ρ(q) < q^2 + 1 < (11/10)^2 p^2 + 1 < (31/7) p^2 < (31/7) ρ(p)`:
    have hqsq : (q : ℚ) ^ 2 < (121 / 100 : ℚ) * (p : ℚ) ^ 2 := by nlinarith
    have : (q : ℚ) ^ 2 + 1 < (31 / 7 : ℚ) * (p : ℚ) ^ 2 := by nlinarith
    linarith [hqR.2, hpR.1]
  · -- `(31/7) ρ(p) < (31/7) ρ(q)`:
    have : (p : ℚ) ^ 2 + 1 < (q : ℚ) ^ 2 := by nlinarith
    linarith [hpR.2, hqR.1]

/-- Exact `2 × 2` complementary determinant on columns `(2, 2q)` of the five-scale Jordan
elimination matrix:
`det [[2^3 - 1, (2^3 - 1)(q^3 - 1)], [2^5 - 1, (2^5 - 1)(q^5 - 1)]] = 217 * q^3 * (q^2 - 1)`! -/
theorem fiveScale_comp_det_eq (q : ℕ) :
    ((2 : ℤ) ^ 3 - 1) * (((2 : ℤ) ^ 5 - 1) * ((q : ℤ) ^ 5 - 1)) -
    ((2 : ℤ) ^ 5 - 1) * (((2 : ℤ) ^ 3 - 1) * ((q : ℤ) ^ 3 - 1)) =
    217 * (q : ℤ) ^ 3 * ((q : ℤ) ^ 2 - 1) := by
  ring

/-- For primes `31 < p < q < (11/10) p`, the complementary determinant `217 * q^3 * (q^2 - 1)`
is NOT divisible by `p` (a `p`-adic unit)! -/
theorem fiveScale_comp_det_not_dvd {p q : ℕ} (hp_prime : p.Prime) (hq_prime : q.Prime)
    (hp : 31 < p) (hpq : p < q) (hq : 10 * q < 11 * p) :
    ¬ ((p : ℤ) ∣ 217 * (q : ℤ) ^ 3 * ((q : ℤ) ^ 2 - 1)) := by
  intro hdvd
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp_prime
  have h217 : ¬ ((p : ℤ) ∣ 217) := by
    intro h
    have hnat : p ∣ 217 := Int.natCast_dvd_natCast.mp h
    have h217_fac : 217 = 7 * 31 := by norm_num
    rw [h217_fac] at hnat
    rcases hp_prime.dvd_mul.mp hnat with h7 | h31
    · have := Nat.le_of_dvd (by norm_num) h7; omega
    · have := Nat.le_of_dvd (by norm_num) h31; omega
  have hq_ndvd : ¬ ((p : ℤ) ∣ (q : ℤ)) := by
    intro h
    have hnat : p ∣ q := Int.natCast_dvd_natCast.mp h
    have heq := (hq_prime.dvd_iff_eq hp_prime.ne_one).mp hnat
    omega
  have hq3_ndvd : ¬ ((p : ℤ) ∣ (q : ℤ) ^ 3) := by
    intro h; exact hq_ndvd (hpZ.dvd_of_dvd_pow h)
  have hfac : (q : ℤ) ^ 2 - 1 = ((q : ℤ) - 1) * ((q : ℤ) + 1) := by ring
  rcases hpZ.dvd_or_dvd hdvd with h1 | h2
  · rcases hpZ.dvd_or_dvd h1 with h217' | hq3'
    · exact h217 h217'
    · exact hq3_ndvd hq3'
  · rw [hfac] at h2
    rcases hpZ.dvd_or_dvd h2 with hqm | hqp
    · -- `p ∣ q - 1` impossible since `0 < q - 1 < 1.1 p < 2 p` and `q - 1 = p` impossible (both odd primes)!
      have hnat : p ∣ (q - 1) := by
        have hcast : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by omega
        exact Int.natCast_dvd_natCast.mp (hcast.symm ▸ hqm)
      rcases hnat with ⟨k, hk⟩
      have hk_pos : 1 ≤ k := by
        by_contra h0; push Not at h0
        have : k = 0 := by omega
        rw [this, mul_zero] at hk; omega
      have hq_eq : q = p * k + 1 := by omega
      have hk_lt2 : k < 2 := by nlinarith
      have hk1 : k = 1 := by omega
      rw [hk1, mul_one] at hk
      -- Then `q = p + 1`, impossible since both `p, q > 31` are odd primes!
      have hp_odd := hp_prime.odd_of_ne_two (by omega)
      have hq_odd := hq_prime.odd_of_ne_two (by omega)
      rcases hp_odd with ⟨a, ha⟩; rcases hq_odd with ⟨b, hb⟩; omega
    · -- `p ∣ q + 1` impossible since `p < q + 1 < 1.1 p + 1 < 2 p`!
      have hnat : p ∣ (q + 1) := by
        have hcast : ((q + 1 : ℕ) : ℤ) = (q : ℤ) + 1 := by omega
        exact Int.natCast_dvd_natCast.mp (hcast.symm ▸ hqp)
      rcases hnat with ⟨k, hk⟩
      have hk_ge2 : 2 ≤ k := by
        by_contra h; push Not at h
        have : k = 0 ∨ k = 1 := by omega
        rcases this with rfl | rfl <;> omega
      nlinarith

/-! ## Part 2: Theorem 3 — Exact Deficiency and Quadratic Length Lower Bounds -/

/-- Exact arithmetic deficiency lower bound (`advances/growth-order.tex` Theorem 3):
for `31 < p < q` with `10 * q < 11 * p`, `T ≥ 120`, `w_p = p - 1`, `w_q = q - 1`,
`M = (2 w_p + 2 w_q + 1) / 3`, and `D = ⌈(T + 2) M⌉`, the integer deficiency
`s = 2 T w_q + T w_p - 2 (D + 1)` satisfies `s ≥ T * p / 4` (as reals, i.e., `4 * s ≥ T * p`). -/
theorem fiveScale_deficiency_ge {p q T : ℕ} (hp : 31 < p) (hpq : p < q) (hq : 10 * q < 11 * p)
    (hT : 120 ≤ T) :
    let w_p : ℕ := p - 1
    let w_q : ℕ := q - 1
    let M : ℚ := ((2 * w_p + 2 * w_q + 1 : ℕ) : ℚ) / 3
    let D : ℕ := Nat.ceil (((T + 2 : ℕ) : ℚ) * M)
    (T * p : ℕ) ≤ 4 * (2 * T * w_q + T * w_p - 2 * (D + 1)) ∧
    2 * (D + 1) < 2 * T * w_q + T * w_p := by
  intro w_p w_q M D
  have hM_lt : M < (14 / 10 : ℚ) * (p : ℚ) := by
    dsimp [M, w_p, w_q]
    have hqQ : 10 * (q : ℚ) < 11 * (p : ℚ) := by exact_mod_cast hq
    have hpQ : (31 : ℚ) < (p : ℚ) := by exact_mod_cast hp
    have hcast : ((2 * (p - 1) + 2 * (q - 1) + 1 : ℕ) : ℚ) = 2 * (p : ℚ) + 2 * (q : ℚ) - 3 := by
      have hp1 : 1 ≤ p := by omega
      have hq1 : 1 ≤ q := by omega
      push_cast [Nat.cast_sub hp1, Nat.cast_sub hq1]; ring
    rw [hcast]
    linarith
  have hD_le : (D : ℚ) < (((T + 2 : ℕ) : ℚ) * M) + 1 :=
    Nat.ceil_lt_add_one (by dsimp [M]; positivity)
  -- `2 T w_q + T w_p - 2 (D + 1) > T (2 w_q - w_p - 2) / 3 - 4 M - 4`:
  have hdiffQ : ((2 * T * w_q + T * w_p : ℕ) : ℚ) - 2 * ((D + 1 : ℕ) : ℚ) >
      (T : ℚ) * ((p : ℚ) - 3) / 3 - 4 * ((14 / 10 : ℚ) * (p : ℚ)) - 4 := by
    have hp1 : 1 ≤ p := by omega
    have hq1 : 1 ≤ q := by omega
    have hM_eq : 3 * M = 2 * (w_p : ℚ) + 2 * (w_q : ℚ) + 1 := by
      dsimp [M]; push_cast; ring
    have hsub_id : 2 * (T : ℚ) * (w_q : ℚ) + (T : ℚ) * (w_p : ℚ) - 2 * ((T : ℚ) + 2) * M =
        (T : ℚ) * (2 * (w_q : ℚ) - (w_p : ℚ) - 2) / 3 - 4 * M := by
      linarith [show 3 * (2 * (T : ℚ) * (w_q : ℚ) + (T : ℚ) * (w_p : ℚ) - 2 * ((T : ℚ) + 2) * M) =
        (T : ℚ) * (2 * (w_q : ℚ) - (w_p : ℚ) - 2) - 12 * M by
          have : 3 * M = 2 * (w_p : ℚ) + 2 * (w_q : ℚ) + 1 := hM_eq
          nlinarith]
    have hwpq : (p : ℚ) - 3 ≤ 2 * (w_q : ℚ) - (w_p : ℚ) - 2 := by
      dsimp [w_p, w_q]
      rw [Nat.cast_sub hp1, Nat.cast_sub hq1]
      have hpqQ : (p : ℚ) + 1 ≤ (q : ℚ) := by exact_mod_cast (show p + 1 ≤ q by omega)
      push_cast; linarith
    have hT0 : (0 : ℚ) ≤ (T : ℚ) := Nat.cast_nonneg T
    push_cast at hD_le ⊢
    nlinarith
  have hpos_margin : (T : ℚ) * (p : ℚ) / 4 ≤
      (T : ℚ) * ((p : ℚ) - 3) / 3 - 4 * ((14 / 10 : ℚ) * (p : ℚ)) - 4 := by
    have hTQ : (120 : ℚ) ≤ (T : ℚ) := by exact_mod_cast hT
    have hpQ : (32 : ℚ) ≤ (p : ℚ) := by exact_mod_cast (show 32 ≤ p by omega)
    -- `T(p-3)/3 - Tp/4 - 5.6 p - 4 = T(p - 12)/12 - 5.6 p - 4 ≥ 10(p - 12) - 5.6 p - 4 = 4.4 p - 124 ≥ 140.8 - 124 > 0`!
    nlinarith
  have hstrict : (T : ℚ) * (p : ℚ) / 4 < ((2 * T * w_q + T * w_p : ℕ) : ℚ) - 2 * ((D + 1 : ℕ) : ℚ) :=
    lt_of_le_of_lt hpos_margin hdiffQ
  have hlt_nat : 2 * (D + 1) < 2 * T * w_q + T * w_p := by
    have h1 : (2 * ((D + 1 : ℕ) : ℚ)) < ((2 * T * w_q + T * w_p : ℕ) : ℚ) := by
      have : (0 : ℚ) ≤ (T : ℚ) * (p : ℚ) / 4 := by positivity
      linarith
    exact_mod_cast (by push_cast at h1 ⊢; exact h1 : ((2 * (D + 1) : ℕ) : ℚ) < ((2 * T * w_q + T * w_p : ℕ) : ℚ))
  refine ⟨?_, hlt_nat⟩
  have h4 : ((T * p : ℕ) : ℚ) < ((4 * (2 * T * w_q + T * w_p - 2 * (D + 1)) : ℕ) : ℚ) := by
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hlt_nat.le]
    push_cast at hstrict ⊢
    linarith
  exact le_of_lt (by exact_mod_cast h4)

/-- **Theorem 3 (`advances/growth-order.tex` §4, eq. (6))**:
In the five-scale family `S = {2, p, 2p, q, 2q}` (`31 < p < q < 1.1 p`, `T ≥ 120`), with
`s = 2 T (q - 1) + T (p - 1) - 2 (D + 1)` and `k_p = 2` own directions (`p, 2p`, both with
`a_d = v_p(d) = 1`), any finite relative Smith exponent tuple `e : Fin N → ℕ` satisfying
Proposition 1's layer lower bound `#{i : e_i ≥ P} ≥ s - 2 ⌊(P - 1)/2⌋` for all `P ≥ 1` obeys:
1. `4 * s ≥ T * p` (i.e., `s ≥ T * p / 4`),
2. `∑ i, e i ≥ s * (s + 1) / 2` (exact integer form `2 * ∑ i, e i ≥ s * (s + 1)`), and
3. `32 * ∑ i, e i ≥ T^2 * p^2` (i.e., `∑ i, e i ≥ T^2 * p^2 / 32`). -/
theorem fiveScale_smith_bounds {p q T N : ℕ} (hp : 31 < p) (hpq : p < q) (hq : 10 * q < 11 * p)
    (hT : 120 ≤ T) (e : Fin N → ℕ)
    (hlayer :
      let w_p : ℕ := p - 1
      let w_q : ℕ := q - 1
      let M : ℚ := ((2 * w_p + 2 * w_q + 1 : ℕ) : ℚ) / 3
      let D : ℕ := Nat.ceil (((T + 2 : ℕ) : ℚ) * M)
      let s : ℕ := 2 * T * w_q + T * w_p - 2 * (D + 1)
      ∀ P : ℕ, 1 ≤ P → s - 2 * ((P - 1) / 2) ≤ smithLayerCount e P) :
    let w_p : ℕ := p - 1
    let w_q : ℕ := q - 1
    let M : ℚ := ((2 * w_p + 2 * w_q + 1 : ℕ) : ℚ) / 3
    let D : ℕ := Nat.ceil (((T + 2 : ℕ) : ℚ) * M)
    let s : ℕ := 2 * T * w_q + T * w_p - 2 * (D + 1)
    T * p ≤ 4 * s ∧
    s * (s + 1) ≤ 2 * (∑ i : Fin N, e i) ∧
    T ^ 2 * p ^ 2 ≤ 32 * (∑ i : Fin N, e i) := by
  intro w_p w_q M D s
  have hs_ge : T * p ≤ 4 * s := (fiveScale_deficiency_ge hp hpq hq hT).1
  -- Exact sum `∑_{P=1}^{s} (s - 2 * ((P - 1) / 2)) ≥ s * (s + 1) / 2`!
  -- Actually `∑_{P=1}^{s} (s - (P - 1)) = s * (s + 1) / 2`, and `2 * ((P - 1) / 2) ≤ P - 1`!!
  have hsum_tri : s * (s + 1) ≤ 2 * ∑ i : Fin N, e i := by
    let Mmax : ℕ := max s (Finset.univ.sup e)
    have hMmax : ∀ i : Fin N, e i ≤ Mmax := fun i =>
      (Finset.le_sup (f := e) (Finset.mem_univ i)).trans (le_max_right _ _)
    rw [sum_exponents_eq_sum_layers e Mmax hMmax]
    have hsub : Finset.Icc 1 s ⊆ Finset.Icc 1 Mmax := Finset.Icc_subset_Icc_right (le_max_left _ _)
    have hstep : ∑ P ∈ Finset.Icc 1 s, (s - (P - 1)) ≤ ∑ P ∈ Finset.Icc 1 Mmax, smithLayerCount e P := by
      calc
        ∑ P ∈ Finset.Icc 1 s, (s - (P - 1))
          ≤ ∑ P ∈ Finset.Icc 1 s, (s - 2 * ((P - 1) / 2)) :=
            Finset.sum_le_sum (fun P _ => by omega)
        _ ≤ ∑ P ∈ Finset.Icc 1 s, smithLayerCount e P :=
            Finset.sum_le_sum (fun P hP => hlayer P (Finset.mem_Icc.mp hP).1)
        _ ≤ ∑ P ∈ Finset.Icc 1 Mmax, smithLayerCount e P :=
            Finset.sum_le_sum_of_subset hsub
    have htri : 2 * ∑ P ∈ Finset.Icc 1 s, (s - (P - 1)) = s * (s + 1) := by
      have hbij : ∑ P ∈ Finset.Icc 1 s, (s - (P - 1)) = ∑ k ∈ Finset.range s, (k + 1) := by
        refine Finset.sum_bij (fun P _ => s - P) ?_ ?_ ?_ ?_
        · intro P hP; simp only [Finset.mem_Icc] at hP; simp only [Finset.mem_range]; omega
        · intro P₁ hP₁ P₂ hP₂ h; simp only [Finset.mem_Icc] at hP₁ hP₂; omega
        · intro k hk; simp only [Finset.mem_range] at hk
          exact ⟨s - k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro P hP; simp only [Finset.mem_Icc] at hP; omega
      rw [hbij]
      induction s with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, mul_add, ih]
        ring
    omega
  refine ⟨hs_ge, hsum_tri, ?_⟩
  -- `T^2 p^2 ≤ 16 s^2 ≤ 16 s(s+1) ≤ 32 ∑ e_i`!
  have h1 : T ^ 2 * p ^ 2 ≤ 16 * s ^ 2 := by
    rw [← mul_pow]
    have hsq := Nat.pow_le_pow_left hs_ge 2
    linarith [show (4 * s) ^ 2 = 16 * s ^ 2 by ring]
  have h2 : s ^ 2 ≤ s * (s + 1) := by nlinarith
  omega

end OddZetaCount.Smith
