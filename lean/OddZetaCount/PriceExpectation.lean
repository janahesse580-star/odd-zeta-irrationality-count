import OddZetaCount.PriceCubic

/-!
# The weighted finite Euler-product expectation for q = 2

The higher inverse moments have opposite signs after collecting terms.
Only three one-sided numerical product bounds are needed to obtain a
strict gain over one half. The expectation here is the finite Bernoulli
sum over prime masks. Its identification with a limiting sum over scales
requires the separate asymptotic argument.
-/

noncomputable section
set_option autoImplicit false

namespace OddZetaCount.PriceCubic

open Finset RankAllocation

/-- Prime pool for the independent choices in the interpolation. -/
def extraPrimes : Finset ℕ :=
  (Nat.primesBelow 100001).filter (fun p => 19 < p)

/-- Euler product V when the selected subset is A. -/
def maskValue (A : Finset ℕ) : ℚ := ∏ p ∈ A, (1 - 1 / (p : ℚ))

/-- Probability of choosing precisely A from P. -/
def prob (P A : Finset ℕ) : ℝ :=
  (∏ p ∈ A, (1 : ℝ) / p) * ∏ p ∈ P \ A, (1 - 1 / (p : ℝ))

/-- Euler product for the moment of order j. -/
def eulerMoment (P : Finset ℕ) (j : ℤ) : ℝ :=
  ∏ p ∈ P, (1 + ((1 - 1 / (p : ℝ)) ^ j - 1) / p)

lemma prob_sum (P : Finset ℕ) : ∑ A ∈ P.powerset, prob P A = 1 := by
  unfold prob
  rw [← prod_add]
  simp

lemma prob_nonneg {P : Finset ℕ} (hP : ∀ p ∈ P, 2 ≤ p) (A : Finset ℕ) :
    0 ≤ prob P A := by
  unfold prob
  refine mul_nonneg (prod_nonneg (fun _ _ => by positivity)) (prod_nonneg ?_)
  intro p hp
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hP p (mem_sdiff.mp hp).1
  exact sub_nonneg.mpr ((div_le_iff₀ (by linarith : (0 : ℝ) < p)).mpr (by linarith))

lemma maskValue_bounds {P A : Finset ℕ} (hP : ∀ p ∈ P, 2 ≤ p) (hA : A ∈ P.powerset) :
    0 < maskValue A ∧ maskValue A ≤ 1 := by
  have hp : ∀ p ∈ A, 0 < 1 - 1 / (p : ℚ) := by
    intro p h
    have h2 : (2 : ℚ) ≤ p := by exact_mod_cast hP p (mem_powerset.mp hA h)
    exact sub_pos.mpr ((div_lt_iff₀ (by linarith : (0 : ℚ) < p)).mpr (by linarith))
  exact ⟨prod_pos hp, prod_le_one₀ (fun p h => (hp p h).le)
    (fun _ _ => sub_le_self _ (by positivity))⟩

/-- Independence turns the powerset sum into a product for every
integer exponent, including the two inverse moments. -/
theorem moment_eq (P : Finset ℕ) (j : ℤ) :
    ∑ A ∈ P.powerset, prob P A * (maskValue A : ℝ) ^ j = eulerMoment P j := by
  let f (p : ℕ) := (1 / (p : ℝ)) * (1 - 1 / (p : ℝ)) ^ j
  let g (p : ℕ) := 1 - 1 / (p : ℝ)
  calc
    _ = ∑ A ∈ P.powerset, (∏ p ∈ A, f p) * ∏ p ∈ P \ A, g p := by
      refine sum_congr rfl fun A _ => ?_
      unfold prob maskValue f g
      push_cast
      rw [prod_mul_distrib, prod_zpow]
      ring
    _ = ∏ p ∈ P, (f p + g p) := (prod_add f g P).symm
    _ = _ := by
      refine prod_congr rfl fun p _ => ?_
      unfold f g
      ring

/-- The finite product from the cap construction selects exactly the
same V as the independent-mask model. -/
theorem maskValue_at_scale {m : ℕ} (hm : 0 < m) :
    maskValue (extraPrimes.filter (fun p => p ∣ m)) =
      finiteMask Round50.capPrimes8 interpolationPrimes m := by
  rw [finiteMask_round50 hm, maskValue, extraPrimes, filter_filter]

/-- Average of V times the piecewise affine lower table. -/
def weightedTable (P : Finset ℕ) : ℝ :=
  ∑ A ∈ P.powerset, prob P A * tableBlend (maskValue A) (1 / maskValue A - 1)

/-- Multiplication by V removes the cubic's third inverse power. -/
lemma weighted_cubic {v : ℚ} (hv : 0 < v) :
    (v : ℝ) * (cubic (1 / v - 1) : ℝ) =
      ((tableAt 0 : ℝ) - alpha - beta + delta) * (v : ℝ) ^ (1 : ℤ) +
      (3 * (delta : ℝ) - beta) * (v : ℝ) ^ (-1 : ℤ) -
      (delta : ℝ) * (v : ℝ) ^ (-2 : ℤ) + (alpha + 2 * beta - 3 * delta : ℝ) := by
  have h : 0 < (v : ℝ) := by exact_mod_cast hv
  unfold cubic
  push_cast
  norm_num [zpow_neg]
  field_simp
  ring

/-- Polynomial expectation in collected form. This combines equal
moments before applying interval arithmetic. -/
def certificate (a b d : ℝ) : ℝ :=
  ((tableAt 0 : ℝ) - alpha - beta + delta) * a +
    (3 * (delta : ℝ) - beta) * b - (delta : ℝ) * d + (alpha + 2 * beta - 3 * delta : ℝ)

theorem expectation_lower {P : Finset ℕ} (hP : ∀ p ∈ P, 2 ≤ p) :
    certificate (eulerMoment P 1) (eulerMoment P (-1)) (eulerMoment P (-2)) ≤
      weightedTable P := by
  let a := (tableAt 0 : ℝ) - alpha - beta + delta
  let b := 3 * (delta : ℝ) - beta
  let d := (delta : ℝ)
  let e := (alpha + 2 * beta - 3 * delta : ℝ)
  let m (j : ℤ) (A : Finset ℕ) := prob P A * (maskValue A : ℝ) ^ j
  calc
    _ = ∑ A ∈ P.powerset, (a * m 1 A + b * m (-1) A - d * m (-2) A + e * prob P A) := by
      unfold m
      rw [sum_add_distrib, sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum,
        ← mul_sum, ← mul_sum, moment_eq, moment_eq, moment_eq, prob_sum, mul_one]
      rfl
    _ ≤ _ := by
      refine sum_le_sum fun A hA => ?_
      obtain ⟨h0,h1⟩ := maskValue_bounds hP hA
      have ht : 0 ≤ 1 / maskValue A - 1 :=
        sub_nonneg.mpr ((le_div_iff₀ h0).mpr (by simpa using h1))
      have h := tableBlend_lower h0.le ht
      rw [weighted_cubic h0] at h
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h (prob_nonneg hP A))
      unfold a b d e m
      ring

/-- One-sided rational bounds suffice because the collected coefficient
of the inverse first moment is positive. -/
theorem certificate_above_half {a b d : ℝ}
    (ha : a ≤ 989734 / 1000000)
    (hb : 10106295 / 10000000 ≤ b)
    (hd : d ≤ 10216408 / 10000000) :
    a / 2 < certificate a b d := by
  unfold certificate alpha beta delta
  have hf : (498606793431253161337320826235122215 / 10^36 : ℚ) = tableAt 0 := by
    decide +kernel
  rw [← hf]
  push_cast
  linarith only [ha,hb,hd]

lemma eulerMoment_pos {P : Finset ℕ} (hP : ∀ p ∈ P, 2 ≤ p) :
    0 < eulerMoment P 1 := by
  refine prod_pos fun p hp => ?_
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hP p hp
  have h0 : 0 < (p : ℝ) := by linarith
  rw [zpow_one, sub_sub_cancel_left]
  have h : (1 : ℝ) / p ≤ 1 :=
    (div_le_iff₀ h0).mpr (by linarith)
  have hh : -(1 : ℝ) < -(1 / (p : ℝ)) / p :=
    (lt_div_iff₀ h0).mpr (by linarith)
  linarith only [hh]

theorem weightedTable_above_half {P : Finset ℕ} (hP : ∀ p ∈ P, 2 ≤ p)
    (ha : eulerMoment P 1 ≤ 989734 / 1000000)
    (hb : 10106295 / 10000000 ≤ eulerMoment P (-1))
    (hd : eulerMoment P (-2) ≤ 10216408 / 10000000) :
    1 / 2 < weightedTable P / eulerMoment P 1 := by
  rw [lt_div_iff₀ (eulerMoment_pos hP)]
  rw [show 1 / 2 * eulerMoment P 1 = eulerMoment P 1 / 2 by ring]
  exact (certificate_above_half ha hb hd).trans_le (expectation_lower hP)

/-- Application at the precise prime cutoff from the paper. -/
theorem round50_weightedTable_above_half
    (ha : eulerMoment extraPrimes 1 ≤ 989734 / 1000000)
    (hb : 10106295 / 10000000 ≤ eulerMoment extraPrimes (-1))
    (hd : eulerMoment extraPrimes (-2) ≤ 10216408 / 10000000) :
    1 / 2 < weightedTable extraPrimes / eulerMoment extraPrimes 1 := by
  refine weightedTable_above_half ?_ ha hb hd
  intro p hp
  have h : 19 < p := (mem_filter.mp hp).2
  omega

end OddZetaCount.PriceCubic
