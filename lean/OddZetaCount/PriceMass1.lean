import OddZetaCount.CellSum
import OddZetaCount.PriceMass0

/-! # The six conditional integrals at node 1/100

Each proposed rational integral is checked by kernel reduction of the
tree. The final comparison uses these exact values.
-/

set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 15000
namespace OddZetaCount.PriceCubic.Cells

private theorem mass1_00 : piece (1/100) 0 0 =
    428046880178002014379339524071387 / 18918065800617984000000000000000000 := by decide +kernel

private theorem mass1_01 : piece (1/100) 0 1 =
    48480167711600125258064637858751 / 1051003655589888000000000000000000 := by decide +kernel

private theorem mass1_10 : piece (1/100) 1 0 =
    385398887820807275484524449893991 / 3853680070496256000000000000000000 := by decide +kernel

private theorem mass1_11 : piece (1/100) 1 1 =
    3379573121594490440907464488481 / 32114000587468800000000000000000 := by decide +kernel

private theorem mass1_20 : piece (1/100) 2 0 =
    385898976432152274492310047346279 / 3853680070496256000000000000000000 := by decide +kernel

private theorem mass1_21 : piece (1/100) 2 1 =
    16918702633445160496528389002917 / 160570002937344000000000000000000 := by decide +kernel

theorem integral1 : integralFloor (1/100) ≤ priceSum (1/100) := by
  rw [six_eq, six, mass1_00, mass1_01, mass1_10, mass1_11, mass1_20, mass1_21]
  decide +kernel

end OddZetaCount.PriceCubic.Cells
