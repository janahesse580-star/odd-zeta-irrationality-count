import OddZetaCount.MomentLimits
import OddZetaCount.ScaleParameters

/-!
# Feasibility, slope, and leading variance for the actual caps

Here B is the integer scale cutoff. The rounded dimension is the floor
of γB. Each assertion is about finite sums over the actual scales.
-/

noncomputable section
set_option autoImplicit false
namespace OddZetaCount
open FixedSpan

theorem fifteenPrime_scale_parameters :
    ScaleParameters (capScales capPrimes15 capVal15)
      (gammaVal15 : ℝ) (capVal15 : ℝ) K15 Z15 W15Actual := by
  have hk : (758015428034 / 1000000000000 : ℝ) ≤ K15 := by
    unfold K15
    simpa using (Rat.cast_le (K := ℝ)).mpr cap15_rawMoment_bounds.1
  have hγ : (gammaVal15 : ℝ) < K15 := by
    norm_num [gammaVal15]
    linarith
  exact scaleParameters_of_moments capScales15_card_div_tendsto totient_sum_tendsto15
    totient_sq_sum_tendsto15 (by norm_num [gammaVal15]) hγ cap15_strict

namespace Round50
theorem eightPrime_scale_parameters :
    ScaleParameters (capScales capPrimes8 capVal8)
      (gammaVal8 : ℝ) (capVal8 : ℝ) K8 Z8 W8Actual := by
  have hk : (707880018184071691740 / 1000000000000000000000 : ℝ) ≤ K8 := by
    unfold K8
    simpa using (Rat.cast_le (K := ℝ)).mpr cap8_rawMoment_bounds.1
  have hγ : (gammaVal8 : ℝ) < K8 := by
    norm_num [gammaVal8]
    linarith
  exact scaleParameters_of_moments capScales8_card_div_tendsto totient_sum_tendsto8
    totient_sq_sum_tendsto8 (by norm_num [gammaVal8]) hγ cap8_strict

end Round50
end OddZetaCount
