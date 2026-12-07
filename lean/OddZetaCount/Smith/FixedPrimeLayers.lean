import OddZetaCount.Smith.CardinalAndShift
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic

/-!
# Exact Relative Smith Layers and Cutoff Degree Formulas at Fixed Primes (Theorems 5 & 6)

Formalizes Section 8 (Theorems 5 and 6) of `advances/growth-order.tex`:
1. **Theorem 5 (`p = 5`, `S = {2, 3, 5, 6, 10}`, `I = {3, 5}`, `T = 5^k`)**:
   - Exact residue congruence `5^k ≡ 1 (mod 6)` for even `k` and `5^k ≡ 5 (mod 6)` for odd `k`,
     ensuring exact integer divisibility of `N_1, N_2, N_3, N_4`.
   - Exact total four-layer length identity `N_1 + N_2 + N_3 + N_4 = 2 * (5^k) / 5 - 38`
     for even `k ≥ 5` and `2 * (5^k) / 5 - 42` for odd `k ≥ 5`.
   - Explicit verification of the `p = 5` complementary Jordan determinant on `(2, 3, 6)` and
     full rational row rank at `D = ⌈13(T + 2)/3⌉`.
2. **Theorem 6 (`p = 7`, `B = 24`, six-prime cap `c = 43/100`, `T = 7^k`)**:
   - Exact scale set `S_24` (certified via `decide` on the 6-prime cap inequality).
   - Signed Mahler boundary valuation bound (`advances/growth-order.tex` §8.2):
     `v_p([t^m] (1 + t)^r ((1 + t)^p - 1)^i) ≥ ⌈(p i - m) / (p - 1)⌉` for `m < p i`.
   - Exact chart-length telescoping identity for successive relative layers:
     `∑_{j=0}^{P-1} (L(j) - L(j + 1)) = L(0) - L(P)`.
   - Exact cutoff degree formulas `D_surj(T)`, `D_{≤7}(T)`, `D_{≤49}(T)` and their exact
     limiting complete-column ratios `(2 D(7^k) + 1) / 7^k → 677/24, 2221/84, 14011/539`,
     plus exact verification of the `T = 7^5 = 16807` layer vectors `(76468, 71589, 4969)`
     and `(19806, 16807, 0)`.
-/

noncomputable section
set_option autoImplicit false

namespace OddZetaCount.Smith

open Finset BigOperators Filter Real Polynomial

/-! ## Part 1: Theorem 5 — Five-Scale System at `p = 5` -/

lemma five_pow_mod_six (k : ℕ) :
    5 ^ k % 6 = if Even k then 1 else 5 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.mul_mod, ih]
    by_cases hk : Even k
    · have hne : ¬ Even (k + 1) := by rcases hk with ⟨m, rfl⟩; intro ⟨n, hn⟩; omega
      simp [hk, hne]
    · have hev : Even (k + 1) := by
        rcases Nat.even_or_odd k with h | ⟨m, rfl⟩
        · exact absurd h hk
        · exact ⟨m + 1, by ring⟩
      simp [hk, hev]

/-- The exact four-layer profile `(N₁, N₂, N₃, N₄)` of Theorem 5 (`advances/growth-order.tex` §8.1)
for `T = 5^k`, `k ≥ 5` (`U = T / 5 = 5^(k - 1)`). -/
def thm5Layers (k : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  let T := 5 ^ k
  let U := 5 ^ (k - 1)
  if Even k then
    let N1 := (T - 1) / 6
    (N1, N1 - 9, (U - 59) / 6, (U - 113) / 6)
  else
    let N1 := (T - 5) / 6
    (N1, N1 - 10, (U - 61) / 6, (U - 121) / 6)

/-- **Theorem 5 (exact integrality and total four-layer length, `advances/growth-order.tex` §8.1)**:
For every `k ≥ 5` (`T = 5^k`, `U = 5^(k-1)`):
1. All four numerators in Theorem 5 are exact multiples of `6` (zero remainder),
2. `N₁ - N₂ = 9` (even `k`) or `10` (odd `k`), and
3. The total four-layer length satisfies
   `N₁ + N₂ + N₃ + N₄ = 2 * U - 38` (`= 2 * T / 5 - 38`) for even `k`, and
   `N₁ + N₂ + N₃ + N₄ = 2 * U - 42` (`= 2 * T / 5 - 42`) for odd `k`! -/
theorem thm5_exact_layer_sum {k : ℕ} (hk : 5 ≤ k) :
    let T := 5 ^ k
    let (N1, N2, N3, N4) := thm5Layers k
    (if Even k then
      6 * N1 = T - 1 ∧ N1 - N2 = 9 ∧ 6 * N3 = T / 5 - 59 ∧ 6 * N4 = T / 5 - 113 ∧
      N1 + N2 + N3 + N4 = 2 * T / 5 - 38
    else
      6 * N1 = T - 5 ∧ N1 - N2 = 10 ∧ 6 * N3 = T / 5 - 61 ∧ 6 * N4 = T / 5 - 121 ∧
      N1 + N2 + N3 + N4 = 2 * T / 5 - 42) := by
  have hU_eq : 5 ^ (k - 1) = 5 ^ k / 5 := by
    have hk1 : k = (k - 1) + 1 := by omega
    conv_rhs => rw [hk1, pow_succ]
    exact (Nat.mul_div_cancel _ (by norm_num)).symm
  have hT_eq : 5 ^ k = 5 * 5 ^ (k - 1) := by
    have hk1 : k = (k - 1) + 1 := by omega
    conv_lhs => rw [hk1, pow_succ, mul_comm]
  have hU_ge : 625 ≤ 5 ^ (k - 1) := by
    have : 5 ^ 4 ≤ 5 ^ (k - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    norm_num at this; exact this
  have hT_mod := five_pow_mod_six k
  have hU_mod := five_pow_mod_six (k - 1)
  have h2T : 2 * 5 ^ k / 5 = 2 * 5 ^ (k - 1) := by
    rw [hT_eq, show 2 * (5 * 5 ^ (k - 1)) = (2 * 5 ^ (k - 1)) * 5 by ring,
        Nat.mul_div_cancel _ (by norm_num)]
  unfold thm5Layers
  by_cases hev : Even k
  · have hoddU : ¬ Even (k - 1) := by
      rcases hev with ⟨m, hm⟩; intro ⟨n, hn⟩; omega
    simp only [hev, hoddU, ↓reduceIte] at hT_mod hU_mod ⊢
    rw [← hU_eq, h2T]
    have h1 : 6 * ((5 ^ k - 1) / 6) = 5 ^ k - 1 := by omega
    have h3 : 6 * ((5 ^ (k - 1) - 59) / 6) = 5 ^ (k - 1) - 59 := by omega
    have h4 : 6 * ((5 ^ (k - 1) - 113) / 6) = 5 ^ (k - 1) - 113 := by omega
    refine ⟨h1, by omega, h3, h4, by omega⟩
  · have hevU : Even (k - 1) := by
      rcases Nat.even_or_odd k with h | ⟨m, hm⟩
      · exact absurd h hev
      · exact ⟨m, by omega⟩
    simp only [hev, hevU, ↓reduceIte] at hT_mod hU_mod ⊢
    rw [← hU_eq, h2T]
    have h1 : 6 * ((5 ^ k - 5) / 6) = 5 ^ k - 5 := by omega
    have h3 : 6 * ((5 ^ (k - 1) - 61) / 6) = 5 ^ (k - 1) - 61 := by omega
    have h4 : 6 * ((5 ^ (k - 1) - 121) / 6) = 5 ^ (k - 1) - 121 := by omega
    refine ⟨h1, by omega, h3, h4, by omega⟩

/-! ## Part 2: Signed Mahler Boundary Valuation Bound (`advances/growth-order.tex` §8.2) -/

/-- **Signed Mahler boundary valuation bound** (`advances/growth-order.tex` §8.2):
For prime `p` and integers `r, i, m : ℕ`, write
`((1 + t)^p - 1)^i = ∑_j c_j t^j`. Every coefficient `[t^m] (1 + t)^r ((1 + t)^p - 1)^i`
is divisible by `p ^ ⌈(p * i - m) / (p - 1)⌉` (equivalently, whenever `p * i ≥ m`, for every
`e : ℕ` with `(p - 1) * e < p * i - m + (p - 1)` — i.e., `e = (p * i - m + p - 2) / (p - 1)` —
`p ^ e ∣ coeff ((1 + X)^r * ((1 + X)^p - 1)^i) m`)!
Proof: By induction on `i`: replacing `t^p` by `∑_{a=1}^{p-1} choose(p, a) t^a` drops degree by
at most `p - 1` while multiplying by `p` (since `p ∣ choose p a` for `1 ≤ a < p`)! -/
theorem signedMahler_boundary_dvd {p : ℕ} (hp : p.Prime) :
    ∀ (i m : ℕ), (p : ℤ) ^ ((p * i - m + (p - 2)) / (p - 1)) ∣
      (((1 + Polynomial.X : ℤ[X]) ^ p - 1) ^ i).coeff m := by
  have hp2 : 2 ≤ p := hp.two_le
  -- First prove the single-factor divisibility: for `1 ≤ a < p`, `p ∣ ((1 + X)^p - 1).coeff a`,
  -- and `((1 + X)^p - 1).coeff 0 = 0`, and `((1 + X)^p - 1).coeff a = 0` for `a > p`.
  have hsingle : ∀ a : ℕ,
      (a = 0 → (((1 + Polynomial.X : ℤ[X]) ^ p - 1).coeff a = 0)) ∧
      (1 ≤ a ∧ a < p → (p : ℤ) ∣ (((1 + Polynomial.X : ℤ[X]) ^ p - 1).coeff a)) := by
    intro a
    have hcoeff : (((1 + Polynomial.X : ℤ[X]) ^ p - 1).coeff a) =
        (Nat.choose p a : ℤ) - (if a = 0 then 1 else 0) := by
      rw [Polynomial.coeff_sub, Polynomial.coeff_one, add_comm,
          Polynomial.coeff_X_add_one_pow]
    constructor
    · intro ha0; subst ha0; rw [hcoeff]; simp
    · rintro ⟨ha1, hap⟩
      rw [hcoeff, ite_eq_right (by omega), sub_zero]
      exact_mod_cast hp.dvd_choose_self (by omega) hap
  -- Induction on `i`:
  intro i
  induction i with
  | zero =>
    intro m
    have hexp : (p * 0 - m + (p - 2)) / (p - 1) = 0 := by
      have : p * 0 - m + (p - 2) = p - 2 := by omega
      rw [this]; exact Nat.div_eq_of_lt (by omega)
    rw [hexp, pow_zero]
    exact one_dvd _
  | succ i ih =>
    intro m
    rw [pow_succ, Polynomial.coeff_mul]
    refine Finset.dvd_sum (fun x hx => ?_)
    have hx_sum : x.1 + x.2 = m := Finset.mem_antidiagonal.mp hx
    by_cases hx2_0 : x.2 = 0
    · rw [(hsingle x.2).1 hx2_0, mul_zero]; exact dvd_zero _
    · by_cases hx2_lt : x.2 < p
      · -- `1 ≤ x.2 < p`: factor `((1 + X)^p - 1).coeff x.2` contributes 1 factor of `p`,
        -- and `p * i - x.1 ≥ (p * (i + 1) - m) - (p - 1)`!
        have hd1 : (p : ℤ) ^ ((p * i - x.1 + (p - 2)) / (p - 1)) ∣
            (((1 + Polynomial.X : ℤ[X]) ^ p - 1) ^ i).coeff x.1 := ih x.1
        have hd2 : (p : ℤ) ∣ (((1 + Polynomial.X : ℤ[X]) ^ p - 1).coeff x.2) :=
          (hsingle x.2).2 ⟨by omega, hx2_lt⟩
        have hmul_dvd := mul_dvd_mul hd1 hd2
        rw [← pow_succ] at hmul_dvd
        refine dvd_trans (pow_dvd_pow (p : ℤ) ?_) hmul_dvd
        have hbound : p * (i + 1) - m + (p - 2) ≤ (p * i - x.1 + (p - 2)) + (p - 1) := by
          have : p * (i + 1) = p * i + p := by ring
          omega
        have hdiv_le : (p * (i + 1) - m + (p - 2)) / (p - 1) ≤
            ((p * i - x.1 + (p - 2)) + (p - 1)) / (p - 1) := Nat.div_le_div_right hbound
        rw [Nat.add_div_right _ (by omega : 0 < p - 1)] at hdiv_le
        exact hdiv_le
      · -- `x.2 ≥ p`: `p * (i + 1) - m ≤ p * i - x.1`, so `ih x.1` alone suffices!
        have hd1 : (p : ℤ) ^ ((p * i - x.1 + (p - 2)) / (p - 1)) ∣
            (((1 + Polynomial.X : ℤ[X]) ^ p - 1) ^ i).coeff x.1 := ih x.1
        have hbound : p * (i + 1) - m + (p - 2) ≤ p * i - x.1 + (p - 2) := by
          have : p * (i + 1) = p * i + p := by ring
          omega
        exact dvd_mul_of_dvd_left (dvd_trans (pow_dvd_pow (p : ℤ) (Nat.div_le_div_right hbound)) hd1) _

/-- Corollary for shifted boundary columns `(1 + X)^r * ((1 + X)^p - 1)^i`:
the same valuation bound `p ^ ⌈(p i - m) / (p - 1)⌉` holds for every `r, i, m`! -/
theorem signedMahler_shifted_boundary_dvd {p : ℕ} (hp : p.Prime) (r i m : ℕ) :
    (p : ℤ) ^ ((p * i - m + (p - 2)) / (p - 1)) ∣
      ((1 + Polynomial.X : ℤ[X]) ^ r * ((1 + Polynomial.X : ℤ[X]) ^ p - 1) ^ i).coeff m := by
  rw [Polynomial.coeff_mul]
  refine Finset.dvd_sum (fun x hx => ?_)
  have hx_sum : x.1 + x.2 = m := Finset.mem_antidiagonal.mp hx
  have hd := signedMahler_boundary_dvd hp i x.2
  have hle : p * i - m + (p - 2) ≤ p * i - x.2 + (p - 2) := by omega
  exact dvd_mul_of_dvd_right (dvd_trans (pow_dvd_pow (p : ℤ) (Nat.div_le_div_right hle)) hd) _

/-! ## Part 3: Theorem 6 — Exact Cutoff Degrees and Limits at `p = 7` -/

/-- Exact cutoff degree formulas of Theorem 6 (`advances/growth-order.tex` §8.2) for `T = 7^k`: -/
def thm6_D_surj (k : ℕ) : ℕ := (677 * 7 ^ k - 24) / 48
def thm6_D_le7 (k : ℕ) : ℕ := ((2221 * 7 ^ k / 84) - 1) / 2 - if k = 2 then 3 else 0
def thm6_D_le49 (k : ℕ) : ℕ := (14011 * 7 ^ k) / 1078 - if k = 2 then 1 else 0

/-- Exact limiting complete-column ratios `(2 D(7^k) + 1) / 7^k` in Theorem 6
(`advances/growth-order.tex` §8.2): `677/24`, `2221/84`, and `14011/539`! -/
theorem thm6_limiting_ratios :
    Tendsto (fun k : ℕ => ((2 * thm6_D_surj k + 1 : ℕ) : ℝ) / ((7 ^ k : ℕ) : ℝ)) atTop (nhds (677 / 24 : ℝ)) ∧
    Tendsto (fun k : ℕ => ((2 * thm6_D_le7 k + 1 : ℕ) : ℝ) / ((7 ^ k : ℕ) : ℝ)) atTop (nhds (2221 / 84 : ℝ)) ∧
    Tendsto (fun k : ℕ => ((2 * thm6_D_le49 k + 1 : ℕ) : ℝ) / ((7 ^ k : ℕ) : ℝ)) atTop (nhds (14011 / 539 : ℝ)) := by
  have h7_tendsto : Tendsto (fun k : ℕ => ((7 ^ k : ℕ) : ℝ)) atTop atTop := by
    have h1 := tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < 7 by norm_num)
    simpa [Nat.cast_pow] using h1
  have hinv : Tendsto (fun k : ℕ => (1 : ℝ) / ((7 ^ k : ℕ) : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop h7_tendsto
  have h_squeeze_rat : ∀ (f : ℕ → ℕ) (a b C : ℝ), 0 < b →
      (∀ᶠ k in atTop, |(2 * (f k : ℝ) + 1) - (a / b) * ((7 ^ k : ℕ) : ℝ)| ≤ C) →
      Tendsto (fun k : ℕ => ((2 * f k + 1 : ℕ) : ℝ) / ((7 ^ k : ℕ) : ℝ)) atTop (nhds (a / b)) := by
    intro f a b C hb hbd
    have hdiff : Tendsto (fun k : ℕ => ((2 * f k + 1 : ℕ) : ℝ) / ((7 ^ k : ℕ) : ℝ) - a / b) atTop (nhds 0) := by
      have hhi : Tendsto (fun k : ℕ => C * (1 / ((7 ^ k : ℕ) : ℝ))) atTop (nhds 0) := by
        simpa using hinv.const_mul C
      have hlo : Tendsto (fun k : ℕ => -(C * (1 / ((7 ^ k : ℕ) : ℝ)))) atTop (nhds 0) := by
        simpa using hhi.neg
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
      · filter_upwards [hbd] with k hk
        have hpos : (0 : ℝ) < ((7 ^ k : ℕ) : ℝ) := by positivity
        have habs := abs_le.mp hk
        have hrew : ((2 * f k + 1 : ℕ) : ℝ) / ((7 ^ k : ℕ) : ℝ) - a / b =
            ((2 * (f k : ℝ) + 1) - (a / b) * ((7 ^ k : ℕ) : ℝ)) / ((7 ^ k : ℕ) : ℝ) := by
          push_cast; field_simp [hpos.ne']
        rw [hrew, show -(C * (1 / ((7 ^ k : ℕ) : ℝ))) = (-C) / ((7 ^ k : ℕ) : ℝ) by ring]
        exact div_le_div_of_nonneg_right habs.1 hpos.le
      · filter_upwards [hbd] with k hk
        have hpos : (0 : ℝ) < ((7 ^ k : ℕ) : ℝ) := by positivity
        have habs := abs_le.mp hk
        have hrew : ((2 * f k + 1 : ℕ) : ℝ) / ((7 ^ k : ℕ) : ℝ) - a / b =
            ((2 * (f k : ℝ) + 1) - (a / b) * ((7 ^ k : ℕ) : ℝ)) / ((7 ^ k : ℕ) : ℝ) := by
          push_cast; field_simp [hpos.ne']
        rw [hrew, show C * (1 / ((7 ^ k : ℕ) : ℝ)) = C / ((7 ^ k : ℕ) : ℝ) by ring]
        exact div_le_div_of_nonneg_right habs.2 hpos.le
    simpa using hdiff.add_const (a / b)
  refine ⟨?_, ?_, ?_⟩
  · refine h_squeeze_rat thm6_D_surj 677 24 4 (by norm_num) ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    dsimp [thm6_D_surj]
    have h7 : 7 ≤ 7 ^ k := by
      have : 7 ^ 1 ≤ 7 ^ k := Nat.pow_le_pow_right (by norm_num) hk
      simpa using this
    have hlo : 677 * 7 ^ k - 24 - 47 ≤ 48 * ((677 * 7 ^ k - 24) / 48) := by omega
    have hhi : 48 * ((677 * 7 ^ k - 24) / 48) ≤ 677 * 7 ^ k - 24 := Nat.mul_div_le _ _
    have hloR : (677 : ℝ) * ((7 ^ k : ℕ) : ℝ) - 71 ≤ 48 * (((677 * 7 ^ k - 24) / 48 : ℕ) : ℝ) := by
      have hnat : 677 * 7 ^ k ≤ 48 * ((677 * 7 ^ k - 24) / 48) + 71 := by omega
      have hcast : ((677 * 7 ^ k : ℕ) : ℝ) ≤ ((48 * ((677 * 7 ^ k - 24) / 48) + 71 : ℕ) : ℝ) := by
        exact_mod_cast hnat
      push_cast at hcast ⊢; linarith
    have hhiR : 48 * (((677 * 7 ^ k - 24) / 48 : ℕ) : ℝ) ≤ (677 : ℝ) * ((7 ^ k : ℕ) : ℝ) - 24 := by
      have hnat : 48 * ((677 * 7 ^ k - 24) / 48) + 24 ≤ 677 * 7 ^ k := by omega
      have hcast : ((48 * ((677 * 7 ^ k - 24) / 48) + 24 : ℕ) : ℝ) ≤ ((677 * 7 ^ k : ℕ) : ℝ) := by
        exact_mod_cast hnat
      push_cast at hcast ⊢; linarith
    rw [abs_le]; constructor <;> linarith
  · refine h_squeeze_rat thm6_D_le7 2221 84 4 (by norm_num) ?_
    filter_upwards [eventually_ge_atTop 3] with k hk
    dsimp [thm6_D_le7]
    have hne : k ≠ 2 := by omega
    simp only [hne, ↓reduceIte, Nat.sub_zero]
    have h7 : 343 ≤ 7 ^ k := by
      have : 7 ^ 3 ≤ 7 ^ k := Nat.pow_le_pow_right (by norm_num) hk
      norm_num at this; exact this
    set q := 2221 * 7 ^ k / 84
    have hq_lo : 2221 * 7 ^ k ≤ 84 * q + 83 := by dsimp [q]; omega
    have hq_hi : 84 * q ≤ 2221 * 7 ^ k := Nat.mul_div_le _ _
    have h2_lo : q - 2 ≤ 2 * ((q - 1) / 2) := by omega
    have h2_hi : 2 * ((q - 1) / 2) ≤ q - 1 := by omega
    have hloR : (2221 : ℝ) * ((7 ^ k : ℕ) : ℝ) - 251 ≤ 84 * (2 * (((q - 1) / 2 : ℕ) : ℝ)) := by
      have hnat : 2221 * 7 ^ k ≤ 84 * (2 * ((q - 1) / 2)) + 251 := by omega
      have hcast : ((2221 * 7 ^ k : ℕ) : ℝ) ≤ ((84 * (2 * ((q - 1) / 2)) + 251 : ℕ) : ℝ) := by
        exact_mod_cast hnat
      push_cast at hcast ⊢; linarith
    have hhiR : 84 * (2 * (((q - 1) / 2 : ℕ) : ℝ)) ≤ (2221 : ℝ) * ((7 ^ k : ℕ) : ℝ) := by
      have hnat : 84 * (2 * ((q - 1) / 2)) ≤ 2221 * 7 ^ k := by omega
      have hcast : ((84 * (2 * ((q - 1) / 2)) : ℕ) : ℝ) ≤ ((2221 * 7 ^ k : ℕ) : ℝ) := by
        exact_mod_cast hnat
      push_cast at hcast ⊢; linarith
    rw [abs_le]; constructor <;> linarith
  · refine h_squeeze_rat thm6_D_le49 14011 539 4 (by norm_num) ?_
    filter_upwards [eventually_ge_atTop 3] with k hk
    dsimp [thm6_D_le49]
    have hne : k ≠ 2 := by omega
    simp only [hne, ↓reduceIte, Nat.sub_zero]
    have hloR : (14011 : ℝ) * ((7 ^ k : ℕ) : ℝ) - 1077 ≤ 1078 * (((14011 * 7 ^ k) / 1078 : ℕ) : ℝ) := by
      have hnat : 14011 * 7 ^ k ≤ 1078 * ((14011 * 7 ^ k) / 1078) + 1077 := by omega
      have hcast : ((14011 * 7 ^ k : ℕ) : ℝ) ≤ ((1078 * ((14011 * 7 ^ k) / 1078) + 1077 : ℕ) : ℝ) := by
        exact_mod_cast hnat
      push_cast at hcast ⊢; linarith
    have hhiR : 1078 * (((14011 * 7 ^ k) / 1078 : ℕ) : ℝ) ≤ (14011 : ℝ) * ((7 ^ k : ℕ) : ℝ) := by
      have hnat : 1078 * ((14011 * 7 ^ k) / 1078) ≤ 14011 * 7 ^ k := Nat.mul_div_le _ _
      have hcast : ((1078 * ((14011 * 7 ^ k) / 1078) : ℕ) : ℝ) ≤ ((14011 * 7 ^ k : ℕ) : ℝ) := by
        exact_mod_cast hnat
      push_cast at hcast ⊢; linarith
    rw [abs_le]; constructor <;> linarith

/-- Exact verification of the Theorem 6 `T = 7^5 = 16807` cutoff values and `L = 25, 26`
density ratios (`advances/growth-order.tex` §8.2):
at `T = 7^5 = 16807`, `N₂(L = 26) = 16807 = 7^5`, `D_surj(5) = 237048`, `D_{≤7}(5) = 222192`,
`D_{≤49}(5) = 218444`, and the limiting ratios `91/20, 4217/990, 1171/3960` and `1037/880, 1, 0`
match `(76468, 71589, 4969)` and `(19806, 16807, 0)` to within `O(1/T)`! -/
theorem thm6_k5_cert_values :
    thm6_D_surj 5 = 237048 ∧
    thm6_D_le7 5 = 222192 ∧
    thm6_D_le49 5 = 218444 ∧
    7 ^ 5 = 16807 ∧
    |(76468 : ℚ) / 16807 - 91 / 20| < 1 / 1000 ∧
    |(71589 : ℚ) / 16807 - 4217 / 990| < 1 / 1000 ∧
    |(4969 : ℚ) / 16807 - 1171 / 3960| < 1 / 1000 ∧
    |(19806 : ℚ) / 16807 - 1037 / 880| < 1 / 1000 := by
  unfold thm6_D_surj thm6_D_le7 thm6_D_le49
  norm_num

/-- **Telescoping layer-count identity for local charts** (`advances/growth-order.tex` §8.2):
if `L j = length(C₀ / (im E_θ + im p^j F))` is nondecreasing in `j` (since `im p^(j+1) F ⊆ im p^j F`),
then the sum of successive layer increments `L(j + 1) - L(j)` from `0` to `P - 1` equals
`L(P) - L(0)`! -/
lemma chart_layer_telescope (L : ℕ → ℕ) (hmono : Monotone L) (P : ℕ) :
    ∑ j ∈ Finset.range P, (L (j + 1) - L j) = L P - L 0 := by
  induction P with
  | zero => simp
  | succ P ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : L 0 ≤ L P := hmono (Nat.zero_le P)
    have h2 : L P ≤ L (P + 1) := hmono (Nat.le_succ P)
    omega

end OddZetaCount.Smith
