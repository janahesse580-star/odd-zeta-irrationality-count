import OddZetaCount.ActualEight
import OddZetaCount.ScaleTransfer

/-!
# Counting consequences of the finite-scale estimate

All moment inequalities, strict margins, flooring and limiting arguments
are internal. The finite-scale estimate for the actual irrational indices
is the explicit analytic input for each specialization below.
-/

noncomputable section
set_option autoImplicit false
namespace OddZetaCount

open FixedSpan

theorem fifteenPrime_counting_of_feasibleBound
    (h : FeasibleBound (capScales capPrimes15 capVal15) (gammaVal15 : ℝ)
      (Z15 ^ 2 / (gammaVal15 : ℝ) - W15Actual)) :
    MainCountingStatement (172553601 / 100000000 : ℝ) := by
  have hk : (758015428034 / 1000000000000 : ℝ) ≤ K15 := by
    unfold K15
    simpa using (Rat.cast_le (K := ℝ)).mpr cap15_rawMoment_bounds.1
  have hK : 0 < K15 - (gammaVal15 : ℝ) := by
    norm_num [gammaVal15]
    linarith
  exact fifteenPrime_MainCountingStatement_of_actualFixedSpan
    (feasibleBound_implies_step capScales15_card_div_tendsto
      (by norm_num [gammaVal15]) hK h)

namespace Round50

theorem counting_of_feasibleBound
    (h : FeasibleBound (capScales capPrimes8 capVal8) (gammaVal8 : ℝ)
      (Z8 ^ 2 / (gammaVal8 : ℝ) - W8Actual)) :
    MainCountingStatement (1730833924012 / 1000000000000 : ℝ) := by
  have hk : (707880018184071691740 / 1000000000000000000000 : ℝ) ≤ K8 := by
    unfold K8
    simpa using (Rat.cast_le (K := ℝ)).mpr cap8_rawMoment_bounds.1
  have hK : 0 < K8 - (gammaVal8 : ℝ) := by
    norm_num [gammaVal8]
    linarith
  exact MainCountingStatement_of_actualFixedSpan
    (feasibleBound_implies_step capScales8_card_div_tendsto
      (by norm_num [gammaVal8]) hK h)

end Round50
end OddZetaCount
