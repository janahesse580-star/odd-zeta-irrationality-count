import OddZetaCount.CellSum
import OddZetaCount.PriceMass8

/-! # The six conditional integrals at node 40/100

Each proposed rational integral is checked by kernel reduction of the
tree. The final comparison uses these exact values.
-/

set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 15000
namespace OddZetaCount.PriceCubic.Cells

private theorem mass9_00 : piece (40/100) 0 0 =
    3003265261111716784360234743677 / 260123404758497280000000000000000 := by decide +kernel

private theorem mass9_01 : piece (40/100) 0 1 =
    29932141635776826289287867877 / 583890919772160000000000000000 := by decide +kernel

private theorem mass9_10 : piece (40/100) 1 0 =
    85716613227823639650492708907 / 722565013218048000000000000000 := by decide +kernel

private theorem mass9_11 : piece (40/100) 1 1 =
    713950645711848603514703417 / 6272265739740000000000000000 := by decide +kernel

private theorem mass9_20 : piece (40/100) 2 0 =
    85716613227823639650492708907 / 722565013218048000000000000000 := by decide +kernel

private theorem mass9_21 : piece (40/100) 2 1 =
    713950645711848603514703417 / 6272265739740000000000000000 := by decide +kernel

theorem integral9 : integralFloor (40/100) ≤ priceSum (40/100) := by
  rw [six_eq, six, mass9_00, mass9_01, mass9_10, mass9_11, mass9_20, mass9_21]
  decide +kernel

end OddZetaCount.PriceCubic.Cells
