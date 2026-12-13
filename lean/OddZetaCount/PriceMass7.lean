import OddZetaCount.CellSum
import OddZetaCount.PriceMass6

/-! # The six conditional integrals at node 20/100

Each proposed rational integral is checked by kernel reduction of the
tree. The final comparison uses these exact values.
-/

set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 15000
namespace OddZetaCount.PriceCubic.Cells

private theorem mass7_00 : piece (20/100) 0 0 =
    81959649304099147268966907911 / 4817100088120320000000000000000 := by decide +kernel

private theorem mass7_01 : piece (20/100) 0 1 =
    116933329104645076809428090627 / 2408550044060160000000000000000 := by decide +kernel

private theorem mass7_10 : piece (20/100) 1 0 =
    38079435978483279383318443361 / 344078577722880000000000000000 := by decide +kernel

private theorem mass7_11 : piece (20/100) 1 1 =
    32668780876161998173062173 / 295165446576000000000000000 := by decide +kernel

private theorem mass7_20 : piece (20/100) 2 0 =
    38079435978483279383318443361 / 344078577722880000000000000000 := by decide +kernel

private theorem mass7_21 : piece (20/100) 2 1 =
    32668780876161998173062173 / 295165446576000000000000000 := by decide +kernel

theorem integral7 : integralFloor (20/100) ≤ priceSum (20/100) := by
  rw [six_eq, six, mass7_00, mass7_01, mass7_10, mass7_11, mass7_20, mass7_21]
  decide +kernel

end OddZetaCount.PriceCubic.Cells
