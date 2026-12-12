import OddZetaCount.MainCountingTheorem

/-!
# The true Euler product for the second moment

For any finite exclusion list, the partial products are nonnegative and
decreasing. Their infimum is the limit. A pointwise comparison transfers
the previously established lower Euler product to that actual limit.
-/

noncomputable section
set_option autoImplicit false

namespace OddZetaCount

open Filter

def tailWPartial (ps : List ℕ) (N : ℕ) : ℝ :=
  ∏ p ∈ (Nat.primesBelow N).filter (fun p => p ∉ ps.toFinset),
    (1 - 2 / (p : ℝ)^2 + 1 / (p : ℝ)^3)

def tailWActual (ps : List ℕ) : ℝ := ⨅ N, tailWPartial ps N

private theorem tailWLower_factor_nonneg {p : ℕ} (hp : 2 ≤ p) :
    0 ≤ (1 - 1 / (p : ℝ)^2)^2 * (1 - 1 / (p : ℝ)^4) / (1 - 1 / (p : ℝ)^3) := by
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 1 ≤ p by omega)
  have h (n : ℕ) : 0 ≤ 1 - 1 / (p : ℝ)^n := by
    apply sub_nonneg.mpr
    simpa using one_div_le_one_div_of_le zero_lt_one (one_le_pow₀ hp1 (n := n))
  exact div_nonneg (mul_nonneg (sq_nonneg _) (h 4)) (h 3)

theorem tailW_factor_nonneg {p : ℕ} (hp : 2 ≤ p) :
    0 ≤ 1 - 2 / (p : ℝ)^2 + 1 / (p : ℝ)^3 :=
  (tailWLower_factor_nonneg hp).trans (tailW_factor_ge hp)

theorem tailW_factor_le_one {p : ℕ} (hp : 2 ≤ p) :
    1 - 2 / (p : ℝ)^2 + 1 / (p : ℝ)^3 ≤ 1 := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
  have h : 1 / (p : ℝ)^3 ≤ 2 / (p : ℝ)^2 := by
    field_simp
    linarith
  linarith

private lemma tailW_mem_ge_two {ps : List ℕ} {N p : ℕ}
    (hp : p ∈ (Nat.primesBelow N).filter (fun p => p ∉ ps.toFinset)) : 2 ≤ p :=
  (Nat.mem_primesBelow.mp (Finset.mem_filter.mp hp).1).2.two_le

theorem tailWPartial_nonneg (ps : List ℕ) (N : ℕ) : 0 ≤ tailWPartial ps N :=
  Finset.prod_nonneg fun _ hp => tailW_factor_nonneg (tailW_mem_ge_two hp)

theorem tailWPartial_le_one (ps : List ℕ) (N : ℕ) : tailWPartial ps N ≤ 1 := by
  unfold tailWPartial
  exact Finset.prod_le_one₀
    (fun _ hp => tailW_factor_nonneg (tailW_mem_ge_two hp))
    (fun _ hp => tailW_factor_le_one (tailW_mem_ge_two hp))

theorem tailWPartial_antitone (ps : List ℕ) : Antitone (tailWPartial ps) := by
  intro M N h
  unfold tailWPartial
  exact Finset.prod_le_prod_of_subset_of_le_one₀
    (Finset.filter_subset_filter _ (Nat.primesBelow_mono h))
    (fun _ hp => tailW_factor_nonneg (tailW_mem_ge_two hp))
    (fun _ hp _ => tailW_factor_le_one (tailW_mem_ge_two hp))

private theorem tailWPartial_bddBelow (ps : List ℕ) : BddBelow (Set.range (tailWPartial ps)) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨N, rfl⟩
  exact tailWPartial_nonneg ps N

theorem tailWPartial_tendsto (ps : List ℕ) :
    Tendsto (tailWPartial ps) atTop (nhds (tailWActual ps)) :=
  tendsto_atTop_ciInf (tailWPartial_antitone ps) (tailWPartial_bddBelow ps)

theorem tailWActual_nonneg (ps : List ℕ) : 0 ≤ tailWActual ps :=
  le_ciInf (tailWPartial_nonneg ps)

theorem tailWActual_le_partial (ps : List ℕ) (N : ℕ) :
    tailWActual ps ≤ tailWPartial ps N :=
  ciInf_le (tailWPartial_bddBelow ps) N

theorem tailWActual_le_one (ps : List ℕ) : tailWActual ps ≤ 1 :=
  (tailWActual_le_partial ps 0).trans (tailWPartial_le_one ps 0)

theorem le_tailWActual_of_tendsto (ps : List ℕ) {b : ℝ}
    (h : Tendsto (fun N : ℕ =>
      ∏ p ∈ (Nat.primesBelow N).filter (fun p => p ∉ ps.toFinset),
        ((1 - 1 / (p : ℝ)^2)^2 * (1 - 1 / (p : ℝ)^4) / (1 - 1 / (p : ℝ)^3)))
        atTop (nhds b)) : b ≤ tailWActual ps := by
  refine le_of_tendsto_of_tendsto' h (tailWPartial_tendsto ps) ?_
  intro N
  unfold tailWPartial
  exact Finset.prod_le_prod₀
    (fun _ hp => tailWLower_factor_nonneg (tailW_mem_ge_two hp))
    (fun _ hp => tailW_factor_ge (tailW_mem_ge_two hp))

/-! ## The fifteen-prime second moment -/

/-- The actual second moment, with the full prime tail. -/
def W15Actual : ℝ :=
  (1 / 3 : ℝ) * tailWActual capPrimes15 * (rawMomentSum 2 capPrimes15 1 capVal15 : ℝ)

theorem tailW15Lower_le_actual : tailW15Lower ≤ tailWActual capPrimes15 :=
  le_tailWActual_of_tendsto capPrimes15 tailW15Lower_eulerProduct

private theorem rawW15_bounds :
    0 ≤ (rawMomentSum 2 capPrimes15 1 capVal15 : ℝ) ∧
      (rawMomentSum 2 capPrimes15 1 capVal15 : ℝ) ≤ 1 / 8 := by
  have h := cap15_rawMoment_bounds.2.2.2.2
  have h1 : (124621154297 / 1000000000000 : ℝ) ≤
      (rawMomentSum 2 capPrimes15 1 capVal15 : ℝ) := by
    simpa using (Rat.cast_le (K := ℝ)).mpr h.1
  have h2 : (rawMomentSum 2 capPrimes15 1 capVal15 : ℝ) ≤
      124621155418 / 1000000000000 := by
    simpa using (Rat.cast_le (K := ℝ)).mpr h.2
  exact ⟨le_trans (by norm_num) h1, le_trans h2 (by norm_num)⟩

theorem W15Lower_le_actual : W15Lower ≤ W15Actual := by
  unfold W15Lower W15Actual
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left tailW15Lower_le_actual (by norm_num)) rawW15_bounds.1

theorem W15Actual_le : W15Actual ≤ 1 / 24 := by
  unfold W15Actual
  calc
    _ ≤ 1 / 3 * 1 * (rawMomentSum 2 capPrimes15 1 capVal15 : ℝ) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (tailWActual_le_one _) (by norm_num)) rawW15_bounds.1
    _ ≤ 1 / 3 * 1 * (1 / 8 : ℝ) :=
      mul_le_mul_of_nonneg_left rawW15_bounds.2 (by norm_num)
    _ = _ := by norm_num

/-- A coarse lower estimate suffices for positivity of the denominator. -/
theorem Z15_ge_thirteen_hundredths : (13 / 100 : ℝ) ≤ Z15 := by
  have hzraw : (304383112318 / 1000000000000 : ℝ) ≤
      (rawMomentSum 1 capPrimes15 1 capVal15 : ℝ) := by
    simpa using (Rat.cast_le (K := ℝ)).mpr cap15_rawMoment_bounds.2.2.1
  have hq : 0 < ∏ p ∈ capPrimes15.toFinset, (1 - 1 / (p : ℚ)^2) ∧
      (∏ p ∈ capPrimes15.toFinset, (1 - 1 / (p : ℚ)^2)) ≤ 2 / 3 := by
    rw [List.prod_toFinset _ (show capPrimes15.Nodup by decide)]
    norm_num [capPrimes15]
  have hcast : ((∏ p ∈ capPrimes15.toFinset, (1 - 1 / (p : ℚ)^2) : ℚ) : ℝ) =
      ∏ p ∈ capPrimes15.toFinset, (1 - 1 / (p : ℝ)^2) := by
    push_cast; rfl
  have hp : 0 < ∏ p ∈ capPrimes15.toFinset, (1 - 1 / (p : ℝ)^2) := by
    rw [← hcast]
    simpa using (Rat.cast_lt (K := ℝ)).mpr hq.1
  have hle : (∏ p ∈ capPrimes15.toFinset, (1 - 1 / (p : ℝ)^2)) ≤ 2 / 3 := by
    rw [← hcast]
    simpa using (Rat.cast_le (K := ℝ)).mpr hq.2
  have hpi2 : Real.pi ^ 2 < 10 := by
    have hpi : Real.pi < (22 / 7 : ℝ) := by linarith [Real.pi_lt_d20]
    exact lt_trans (pow_lt_pow_left₀ hpi Real.pi_pos.le (by norm_num : 2 ≠ 0)) (by norm_num)
  have htail : (9 / 10 : ℝ) ≤ tailZ15 := by
    unfold tailZ15
    rw [le_div_iff₀ hp]
    have hlow : (3 / 5 : ℝ) ≤ 6 / Real.pi ^ 2 := by
      rw [le_div_iff₀ (pow_pos Real.pi_pos 2)]
      linarith
    exact le_trans (by linarith only [hle]) hlow
  unfold Z15
  calc
    _ ≤ 1 / 2 * (9 / 10 : ℝ) * (304383112318 / 1000000000000) := by norm_num
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left htail (by norm_num)) hzraw
      (by norm_num) (mul_nonneg (by norm_num) (le_trans (by norm_num) htail))

theorem W15Actual_lt : W15Actual < Z15 ^ 2 / (gammaVal15 : ℝ) := by
  have hγ : (gammaVal15 : ℝ) = 34746519 / 100000000 := by
    unfold gammaVal15
    push_cast
    rfl
  have hz2 := pow_le_pow_left₀ (by norm_num) Z15_ge_thirteen_hundredths 2
  rw [hγ, lt_div_iff₀ (by norm_num)]
  linarith only [W15Actual_le, hz2]

theorem fifteenPrime_actual_counting_constant_gt_172553601 :
    (172553601 / 100000000 : ℝ) <
      (K15 - (gammaVal15 : ℝ)) *
        (3 * Real.pi ^ 2 / (16 * (Z15 ^ 2 / (gammaVal15 : ℝ) - W15Actual))) ^ ((1 : ℝ) / 3) :=
  fifteenPrime_counting_constant_gt_172553601 W15Lower_le_actual W15Actual_lt

/-- Both second-moment premises have been discharged. The analytic fixed-span
estimate is still an explicit hypothesis of this route. -/
theorem fifteenPrime_MainCountingStatement_of_actualFixedSpan
    (hstep : ∀ r β : ℝ, 0 < r → r < 1 → 0 < β →
      (2 * (Z15 ^ 2 / (gammaVal15 : ℝ) - W15Actual) / 3) * β ^ 3 < fixedSpanF r →
      ∀ᶠ k : ℕ in atTop, (K15 - (gammaVal15 : ℝ)) * β ≤ normalizedCountRatio (2 * k + 3)) :
    MainCountingStatement (172553601 / 100000000 : ℝ) :=
  fifteenPrime_MainCountingStatement_of_fixedSpan W15Lower_le_actual W15Actual_lt hstep

end OddZetaCount
