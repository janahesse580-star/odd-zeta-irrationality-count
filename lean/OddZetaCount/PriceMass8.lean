import OddZetaCount.CellSum
import OddZetaCount.PriceMass7

/-! # The six conditional integrals at node 30/100

Each proposed rational integral is checked by kernel reduction of the
tree. The final comparison uses these exact values.
-/

set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 15000
namespace OddZetaCount.PriceCubic.Cells

private theorem mass8_00 : piece (30/100) 0 0 =
    50115555133054784327547614867 / 3503345518632960000000000000000 := by decide +kernel

private theorem mass8_01 : piece (30/100) 0 1 =
    34616004278151310402743931983217 / 693662412689326080000000000000000 := by decide +kernel

private theorem mass8_10 : piece (30/100) 1 0 =
    105012647918995845529838191189 / 912713700907008000000000000000 := by decide +kernel

private theorem mass8_11 : piece (30/100) 1 1 =
    1882324794037783530596384533 / 16726041972640000000000000000 := by decide +kernel

private theorem mass8_20 : piece (30/100) 2 0 =
    105012647918995845529838191189 / 912713700907008000000000000000 := by decide +kernel

private theorem mass8_21 : piece (30/100) 2 1 =
    1882324794037783530596384533 / 16726041972640000000000000000 := by decide +kernel

theorem integral8 : integralFloor (30/100) ≤ priceSum (30/100) := by
  rw [six_eq, six, mass8_00, mass8_01, mass8_10, mass8_11, mass8_20, mass8_21]
  decide +kernel

end OddZetaCount.PriceCubic.Cells
