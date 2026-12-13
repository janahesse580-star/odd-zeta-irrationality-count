import OddZetaCount.CellSum
import OddZetaCount.PriceMass1

/-! # The six conditional integrals at node 2/100

Each proposed rational integral is checked by kernel reduction of the
tree. The final comparison uses these exact values.
-/

set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 15000
namespace OddZetaCount.PriceCubic.Cells

private theorem mass2_00 : piece (2/100) 0 0 =
    11723230120356728593735510370243 / 525501827794944000000000000000000 := by decide +kernel

private theorem mass2_01 : piece (2/100) 0 1 =
    8907945467515494994970633611451 / 192684003524812800000000000000000 := by decide +kernel

private theorem mass2_10 : piece (2/100) 1 0 =
    32321619485436932706640158696797 / 321140005874688000000000000000000 := by decide +kernel

private theorem mass2_11 : piece (2/100) 1 1 =
    1413087923833077193539632809191 / 13380833578112000000000000000000 := by decide +kernel

private theorem mass2_20 : piece (2/100) 2 0 =
    32355871500555911497455362434397 / 321140005874688000000000000000000 := by decide +kernel

private theorem mass2_21 : piece (2/100) 2 1 =
    1414515091129701309823599631591 / 13380833578112000000000000000000 := by decide +kernel

theorem integral2 : integralFloor (2/100) ≤ priceSum (2/100) := by
  rw [six_eq, six, mass2_00, mass2_01, mass2_10, mass2_11, mass2_20, mass2_21]
  decide +kernel

end OddZetaCount.PriceCubic.Cells
