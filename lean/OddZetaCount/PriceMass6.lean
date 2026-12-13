import OddZetaCount.CellSum
import OddZetaCount.PriceMass5

/-! # The six conditional integrals at node 12/100

Each proposed rational integral is checked by kernel reduction of the
tree. The final comparison uses these exact values.
-/

set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 15000
namespace OddZetaCount.PriceCubic.Cells

private theorem mass6_00 : piece (12/100) 0 0 =
    15671452033249270728305551513307 / 812885639870304000000000000000000 := by decide +kernel

private theorem mass6_01 : piece (12/100) 0 1 =
    53128989936884403627063473021 / 1119677189904000000000000000000 := by decide +kernel

private theorem mass6_10 : piece (12/100) 1 0 =
    2887315669377047016057837485099 / 27096187995676800000000000000000 := by decide +kernel

private theorem mass6_11 : piece (12/100) 1 1 =
    9592193123272489262168272873 / 88203736965093750000000000000 := by decide +kernel

private theorem mass6_20 : piece (12/100) 2 0 =
    2887316643247934865193340271659 / 27096187995676800000000000000000 := by decide +kernel

private theorem mass6_21 : piece (12/100) 2 1 =
    9592196293425118979406237673 / 88203736965093750000000000000 := by decide +kernel

theorem integral6 : integralFloor (12/100) ≤ priceSum (12/100) := by
  rw [six_eq, six, mass6_00, mass6_01, mass6_10, mass6_11, mass6_20, mass6_21]
  decide +kernel

end OddZetaCount.PriceCubic.Cells
