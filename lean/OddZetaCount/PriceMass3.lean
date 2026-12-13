import OddZetaCount.CellSum
import OddZetaCount.PriceMass2

/-! # The six conditional integrals at node 3/100

Each proposed rational integral is checked by kernel reduction of the
tree. The final comparison uses these exact values.
-/

set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 15000
namespace OddZetaCount.PriceCubic.Cells

private theorem mass3_00 : piece (3/100) 0 0 =
    915372573962518209136994859559853 / 41619744761359564800000000000000000 := by decide +kernel

private theorem mass3_01 : piece (3/100) 0 1 =
    107143173292466124280844252266697 / 2312208042297753600000000000000000 := by decide +kernel

private theorem mass3_10 : piece (3/100) 1 0 =
    390286765436722805383449615096719 / 3853680070496256000000000000000000 := by decide +kernel

private theorem mass3_11 : piece (3/100) 1 1 =
    17014591775907599412851756865257 / 160570002937344000000000000000000 := by decide +kernel

private theorem mass3_20 : piece (3/100) 2 0 =
    390618571382888888372120176171919 / 3853680070496256000000000000000000 := by decide +kernel

private theorem mass3_21 : piece (3/100) 2 1 =
    17028417023664519537379696910057 / 160570002937344000000000000000000 := by decide +kernel

theorem integral3 : integralFloor (3/100) ≤ priceSum (3/100) := by
  rw [six_eq, six, mass3_00, mass3_01, mass3_10, mass3_11, mass3_20, mass3_21]
  decide +kernel

end OddZetaCount.PriceCubic.Cells
