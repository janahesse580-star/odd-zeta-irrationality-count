import OddZetaCount.PriceExpectation

/-!
# From unnormalized node integrals to the finite expectation

This module verifies the normalizing denominator by directed arithmetic.
The ten bounds on the greedy integrals themselves remain inputs. Their
values are the integer integration script's unnormalized lower outputs.
-/

noncomputable section
set_option autoImplicit false

namespace OddZetaCount.PriceCubic

open Finset RankAllocation Round50

/-- The exact lower outputs before normalization. -/
def integralFloor (x : ℚ) : ℚ :=
  (if x = 0/100 then 65955837619462070124411928719823906 else
   if x = 1/100 then 66137940004523415047201469524283136 else
   if x = 2/100 then 66317749775013512105076568909950709 else
   if x = 3/100 then 66495177310979071259721414423100622 else
   if x = 5/100 then 66842721100492095284429493538963347 else
   if x = 8/100 then 67345424402841147338355804071208458 else
   if x = 12/100 then 67979055172809696195954906991499116 else
   if x = 20/100 then 69099826021859327366072794130820389 else
   if x = 30/100 then 70193790106392365141927930931125146 else
   if x = 40/100 then 70906231618989393591559871599209592 else
   0) / 10^36

/-- Upper output for twice the normalizing moment. -/
def rawCeiling : ℚ := 264560525401489219791614556441596437 / 10^36

/-- The first capped moment Z' before restoring the Euler tail. -/
def rawZ : ℝ := (rawMomentSum 1 capPrimes8 1 capVal8 : ℝ) / 2

lemma rawZ_pos : 0 < rawZ := by
  have h := cap8_rawMoment_bounds.2.2.1
  have hp : 0 < rawMomentSum 1 capPrimes8 1 capVal8 := lt_of_lt_of_le (by norm_num) h
  exact div_pos (by exact_mod_cast hp) (by norm_num)

set_option maxHeartbeats 1800000 in
/-- A tighter evaluation than the 21-digit moment certificate. -/
theorem raw_normalizer_le : rawMomentSum 1 capPrimes8 1 capVal8 ≤ rawCeiling := by
  have hps : ∀ p ∈ capPrimes8, 2 ≤ p := by decide
  have h := prunedMomentBounds_sound (S := 10^40) (k := 1) (cn := 396157) (cd := 1000000)
    (by norm_num) (by norm_num) (by norm_num) hps one_pos one_pos one_pos (wn := 1)
  have hcast : ((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ) = 1 := by norm_num
  have hcap : ((396157 : ℕ) : ℚ) / ((1000000 : ℕ) : ℚ) = capVal8 := by
    unfold capVal8
    norm_num
  simp only [hcast, one_mul, hcap] at h
  refine h.2.trans ?_
  decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 5000 in
lemma table_normalization :
    ∀ x ∈ priceNodes, 0 ≤ tableAt x ∧ tableAt x * rawCeiling ≤ 2 * integralFloor x := by
  decide +kernel

lemma normalized_node_le (i : priceNodes) :
    (tableAt i.val : ℝ) * rawZ ≤ (integralFloor i.val : ℝ) := by
  obtain ⟨h0,h1⟩ := table_normalization _ i.property
  have h := (mul_le_mul_of_nonneg_left raw_normalizer_le h0).trans h1
  have h' := (Rat.cast_le (K := ℝ)).mpr h
  push_cast at h'
  unfold rawZ
  linarith only [h']

/-- Finite Bernoulli expectation of the actual interpolated node integrals. -/
def averageIntegral (P : Finset ℕ) (I : priceNodes → ℝ) : ℝ :=
  ∑ A ∈ P.powerset, prob P A *
    ∑ i, offsetWeight (maskValue A) (1 / maskValue A - 1) i * I i

lemma weightedTable_le_integrals {P : Finset ℕ} (hP : ∀ p ∈ P, 2 ≤ p)
    (I : priceNodes → ℝ) (hI : ∀ i, (integralFloor i.val : ℝ) ≤ I i) :
    weightedTable P * rawZ ≤ averageIntegral P I := by
  unfold weightedTable averageIntegral
  rw [sum_mul]
  apply sum_le_sum
  intro A hA
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (prob_nonneg hP A)
  unfold tableBlend
  rw [sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left ((normalized_node_le i).trans (hI i))
    (offsetWeight_nonneg (maskValue_bounds hP hA).1.le _ _)

/-- The node integrals and the finite expectation imply the strict
half-mass bound before the common residual Euler factor is restored. -/
theorem integral_gain {P : Finset ℕ} (hP : ∀ p ∈ P, 2 ≤ p)
    (I : priceNodes → ℝ) (hI : ∀ i, (integralFloor i.val : ℝ) ≤ I i)
    (hgain : 1 / 2 < weightedTable P / eulerMoment P 1) :
    (1 / 2) * eulerMoment P 1 * rawZ < averageIntegral P I := by
  have h := (lt_div_iff₀ (eulerMoment_pos hP)).mp hgain
  exact (mul_lt_mul_of_pos_right h rawZ_pos).trans_le (weightedTable_le_integrals hP I hI)

end OddZetaCount.PriceCubic
