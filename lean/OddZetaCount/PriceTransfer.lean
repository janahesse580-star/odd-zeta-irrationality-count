import OddZetaCount.PriceNodeData
import OddZetaCount.PriceLimits

/-!
# Exact grouping and transfer to the greedy price limit

The finite-prime mask separates the interpolation weights from the
remaining Euler tail. The limit argument uses the individual masked
integral limits as hypotheses, so it does not require a uniform estimate
over an increasing number of masks.
-/

noncomputable section
set_option autoImplicit false

namespace OddZetaCount.PriceCubic

open Finset RankAllocation Round50 Filter

def scaleMask (m : ℕ) := extraPrimes.filter (fun p => p ∣ m)

def maskWeight (A : Finset ℕ) (i : priceNodes) : ℝ :=
  offsetWeight (maskValue A) (1 / maskValue A - 1) i

def barePrice (B : ℕ) (i : priceNodes) (m : ℕ) : ℝ :=
  greedyPrice (scales B) B (maskedWeight capPrimes8 B) (nodePrice capVal8 i) m

def maskedNodeSum (B : ℕ) (A : Finset ℕ) (i : priceNodes) : ℝ :=
  ∑ m ∈ scales B, if scaleMask m = A then
    (outsideMask interpolationPrimes m : ℝ) * barePrice B i m else 0

lemma maskWeight_eq {m : ℕ} (hm : 0 < m) (i : priceNodes) :
    nodeWeights capPrimes8 interpolationPrimes interpolationWeight m i =
      maskWeight (scaleMask m) i * (outsideMask interpolationPrimes m : ℝ) := by
  unfold nodeWeights interpolationWeight maskWeight scaleMask
  rw [interpolation_parameter capPrimes8_subset_interpolationPrimes,
    outsideMask_split capPrimes8_subset_interpolationPrimes, maskValue_at_scale hm]
  unfold offsetWeight
  push_cast
  split <;> split <;> ring

/-- Exact rearrangement of the actual greedy sum for each B. -/
theorem greedyTotal_grouped (B : ℕ) :
    greedyTotal B = ∑ A ∈ extraPrimes.powerset,
      ∑ i : priceNodes, maskWeight A i * maskedNodeSum B A i := by
  unfold greedyTotal maskedNodeSum
  simp only [mul_sum]
  conv_rhs =>
    enter [2, A]
    rw [sum_comm]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro m hm
  have hpos : 0 < m := by
    have hl := (mem_Icc.mp (mem_filter.mp hm).1).1
    omega
  have hmem : scaleMask m ∈ extraPrimes.powerset := mem_powerset.mpr (filter_subset _ _)
  rw [sum_eq_single_of_mem (scaleMask m) hmem]
  · change (∑ i : priceNodes, nodeWeights capPrimes8 interpolationPrimes
      interpolationWeight m i * barePrice B i m) = _
    refine sum_congr rfl fun i _ => ?_
    rw [ite_eq_left rfl, ← mul_assoc, ← maskWeight_eq hpos]
  · intro A _ hA
    simp [Ne.symm hA]

/-- Residual Euler factor after extracting the finite mask probability. -/
def residual : ℝ := tailZ8 / eulerMoment extraPrimes 1

lemma prime_lower : ∀ p ∈ extraPrimes, 2 ≤ p := by
  intro p hp
  have h : 19 < p := (mem_filter.mp hp).2
  omega

lemma residual_pos : 0 < residual := by
  have hpos : 0 < Z8 := lt_of_lt_of_le (by norm_num) Z8_lower
  rw [show Z8 = tailZ8 * rawZ by unfold Z8 rawZ; ring] at hpos
  exact div_pos (pos_of_mul_pos_left hpos rawZ_pos.le) (eulerMoment_pos prime_lower)

/-- Each masked sum still requires its own asymptotic evaluation. -/
def MaskedNodeLimits (I : priceNodes → ℝ) : Prop :=
  ∀ A ∈ extraPrimes.powerset, ∀ i : priceNodes,
    Tendsto (fun B : ℕ => maskedNodeSum B A i / B) atTop
      (nhds (residual * prob extraPrimes A * I i))

theorem greedy_limit_of_nodes {I : priceNodes → ℝ} (h : MaskedNodeLimits I) :
    Tendsto (fun B : ℕ => greedyTotal B / B) atTop
      (nhds (residual * averageIntegral extraPrimes I)) := by
  have he : residual * averageIntegral extraPrimes I =
      ∑ A ∈ extraPrimes.powerset, ∑ i : priceNodes,
        maskWeight A i * (residual * prob extraPrimes A * I i) := by
    unfold averageIntegral
    rw [mul_sum]
    refine sum_congr rfl fun A _ => ?_
    rw [← mul_assoc, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    unfold maskWeight
    ring
  rw [he]
  simp_rw [greedyTotal_grouped, sum_div, mul_div_assoc]
  exact tendsto_finsetSum _ fun A hA =>
    tendsto_finsetSum _ fun i _ => (h A hA i).const_mul _

/-- This is the greedy field of PriceLimits. -/
theorem greedy_price_limit {I : priceNodes → ℝ} (h : MaskedNodeLimits I)
    (hI : ∀ i, (integralFloor i.val : ℝ) ≤ I i)
    (hgain : 1 / 2 < weightedTable extraPrimes / eulerMoment extraPrimes 1) :
    ∃ a : ℝ, Z8 / 2 < a ∧ Tendsto (fun B : ℕ => greedyTotal B / B) atTop (nhds a) := by
  refine ⟨_, ?_, greedy_limit_of_nodes h⟩
  have hg := mul_lt_mul_of_pos_left (integral_gain prime_lower I hI hgain) residual_pos
  have hp := eulerMoment_pos prime_lower
  refine lt_of_eq_of_lt ?_ hg
  unfold residual rawZ Z8
  field_simp

end OddZetaCount.PriceCubic
