import OddZetaCount.PriceExpectation

/-!
# A common integer denominator for the three interpolation moments

The expected gain reduces to three comparisons of natural-number
products. No floating point evaluation or rounding is needed.
-/

noncomputable section
set_option autoImplicit false

namespace OddZetaCount.PriceCubic

open Finset

def den (p : ℕ) : ℕ := p^2 * (p - 1)^2
def numA (p : ℕ) : ℕ := (p^2 - 1) * (p - 1)^2
def numB (p : ℕ) : ℕ := (p * (p - 1) + 1) * p * (p - 1)
def numC (p : ℕ) : ℕ := (p * (p - 1)^2 + (2*p - 1)) * p

private lemma factorA (p : ℕ) (hp : 2 ≤ p) :
    1 + ((1 - 1 / (p : ℝ)) ^ (1 : ℤ) - 1) / p = (numA p : ℝ) / den p := by
  have h : (1 : ℝ) < p := by exact_mod_cast (show 1 < p by omega)
  have h0 : (0 : ℝ) < p := by linarith
  have h1 : (0 : ℝ) < p - 1 := by linarith
  have hsq : 1 ≤ p^2 := one_le_pow₀ (show 1 ≤ p by omega)
  unfold numA den
  push_cast [Nat.cast_sub (show 1 ≤ p by omega), Nat.cast_sub hsq]
  rw [zpow_one]
  field_simp
  ring

private lemma factorB (p : ℕ) (hp : 2 ≤ p) :
    1 + ((1 - 1 / (p : ℝ)) ^ (-1 : ℤ) - 1) / p = (numB p : ℝ) / den p := by
  have h : (1 : ℝ) < p := by exact_mod_cast (show 1 < p by omega)
  have h0 : (0 : ℝ) < p := by linarith
  have h1 : (0 : ℝ) < p - 1 := by linarith
  unfold numB den
  push_cast [Nat.cast_sub (show 1 ≤ p by omega)]
  rw [show 1 - 1 / (p : ℝ) = (p - 1) / (p : ℝ) by field_simp, zpow_neg_one]
  field_simp
  ring

private lemma factorC (p : ℕ) (hp : 2 ≤ p) :
    1 + ((1 - 1 / (p : ℝ)) ^ (-2 : ℤ) - 1) / p = (numC p : ℝ) / den p := by
  have h : (1 : ℝ) < p := by exact_mod_cast (show 1 < p by omega)
  have h0 : (0 : ℝ) < p := by linarith
  have h1 : (0 : ℝ) < p - 1 := by linarith
  unfold numC den
  push_cast [Nat.cast_sub (show 1 ≤ p by omega), Nat.cast_sub (show 1 ≤ 2*p by omega)]
  rw [show 1 - 1 / (p : ℝ) = (p - 1) / (p : ℝ) by field_simp]
  norm_num [zpow_neg]
  field_simp
  ring

private lemma extra_ge_two (p : ℕ) (hp : p ∈ extraPrimes) : 2 ≤ p := by
  have h : 19 < p := (mem_filter.mp hp).2
  omega

private lemma euler_eq_ratio {j : ℤ} {n : ℕ → ℕ}
    (hf : ∀ p : ℕ, 2 ≤ p →
      1 + ((1 - 1 / (p : ℝ)) ^ j - 1) / p = (n p : ℝ) / den p) :
    eulerMoment extraPrimes j =
      ((∏ p ∈ extraPrimes, n p : ℕ) : ℝ) / ((∏ p ∈ extraPrimes, den p : ℕ) : ℝ) := by
  unfold eulerMoment
  push_cast
  rw [← prod_div_distrib]
  exact prod_congr rfl fun p hp => hf p (extra_ge_two p hp)

private lemma den_positive : 0 < ((∏ p ∈ extraPrimes, den p : ℕ) : ℝ) := by
  apply Nat.cast_pos.mpr
  apply prod_pos
  intro p hp
  have h2 := extra_ge_two p hp
  have h0 : 0 < p := by omega
  have h1 : 0 < p - 1 := by omega
  unfold den
  positivity

/-- Integer product comparisons imply the three required one-sided
moment inequalities without any loss from rounding. -/
theorem moment_bounds_of_integer
    (ha : 1000000 * (∏ p ∈ extraPrimes, numA p) ≤ 989734 * (∏ p ∈ extraPrimes, den p))
    (hb : 10106295 * (∏ p ∈ extraPrimes, den p) ≤ 10000000 * (∏ p ∈ extraPrimes, numB p))
    (hd : 10000000 * (∏ p ∈ extraPrimes, numC p) ≤ 10216408 * (∏ p ∈ extraPrimes, den p)) :
    eulerMoment extraPrimes 1 ≤ 989734 / 1000000 ∧
    10106295 / 10000000 ≤ eulerMoment extraPrimes (-1) ∧
    eulerMoment extraPrimes (-2) ≤ 10216408 / 10000000 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [euler_eq_ratio factorA, div_le_div_iff₀ den_positive (by norm_num), mul_comm _ 1000000]
    exact_mod_cast ha
  · rw [euler_eq_ratio factorB, div_le_div_iff₀ (by norm_num) den_positive, mul_comm _ 10000000]
    exact_mod_cast hb
  · rw [euler_eq_ratio factorC, div_le_div_iff₀ den_positive (by norm_num), mul_comm _ 10000000]
    exact_mod_cast hd

/-- The three exact integer comparisons give the desired strict inequality
for the actual finite Bernoulli expectation. -/
theorem weightedTable_above_half_of_integer
    (ha : 1000000 * (∏ p ∈ extraPrimes, numA p) ≤ 989734 * (∏ p ∈ extraPrimes, den p))
    (hb : 10106295 * (∏ p ∈ extraPrimes, den p) ≤ 10000000 * (∏ p ∈ extraPrimes, numB p))
    (hd : 10000000 * (∏ p ∈ extraPrimes, numC p) ≤ 10216408 * (∏ p ∈ extraPrimes, den p)) :
    1 / 2 < weightedTable extraPrimes / eulerMoment extraPrimes 1 := by
  obtain ⟨ha', hb', hd'⟩ := moment_bounds_of_integer ha hb hd
  exact round50_weightedTable_above_half ha' hb' hd'

end OddZetaCount.PriceCubic
