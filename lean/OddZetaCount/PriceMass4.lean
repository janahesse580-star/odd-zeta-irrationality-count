import OddZetaCount.CellSum
import OddZetaCount.PriceMass3

/-! # The six conditional integrals at node 5/100

Each proposed rational integral is checked by kernel reduction of the
tree. The final comparison uses these exact values.
-/

set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 15000
namespace OddZetaCount.PriceCubic.Cells

private theorem mass4_00 : piece (5/100) 0 0 =
    1317780285116495775909752873743 / 61658881127940096000000000000000 := by decide +kernel

private theorem mass4_01 : piece (5/100) 0 1 =
    1435514611119194667151182256603 / 30829440563970048000000000000000 := by decide +kernel

private theorem mass4_10 : piece (5/100) 1 0 =
    752460551883144921540384250091 / 7340342991421440000000000000000 := by decide +kernel

private theorem mass4_11 : piece (5/100) 1 1 =
    228331078712280050425513085691 / 2140933372497920000000000000000 := by decide +kernel

private theorem mass4_20 : piece (5/100) 2 0 =
    752843269073453713146241325291 / 7340342991421440000000000000000 := by decide +kernel

private theorem mass4_21 : piece (5/100) 2 1 =
    228442704559453447977221399291 / 2140933372497920000000000000000 := by decide +kernel

theorem integral4 : integralFloor (5/100) ≤ priceSum (5/100) := by
  rw [six_eq, six, mass4_00, mass4_01, mass4_10, mass4_11, mass4_20, mass4_21]
  decide +kernel

end OddZetaCount.PriceCubic.Cells
