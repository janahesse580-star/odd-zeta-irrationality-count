import OddZetaCount.CellSum
import OddZetaCount.PriceMass4

/-! # The six conditional integrals at node 8/100

Each proposed rational integral is checked by kernel reduction of the
tree. The final comparison uses these exact values.
-/

set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 15000
namespace OddZetaCount.PriceCubic.Cells

private theorem mass5_00 : piece (8/100) 0 0 =
    99554886748038089984853346177 / 4865757664768000000000000000000 := by decide +kernel

private theorem mass5_01 : piece (8/100) 0 1 =
    1255799468930474860360353611911 / 26761667156224000000000000000000 := by decide +kernel

private theorem mass5_10 : piece (8/100) 1 0 =
    1674689706193093355679275220169 / 16057000293734400000000000000000 := by decide +kernel

private theorem mass5_11 : piece (8/100) 1 1 =
    27689843831521380735762840957 / 257323722656000000000000000000 := by decide +kernel

private theorem mass5_20 : piece (8/100) 2 0 =
    1674973302953141099525205327049 / 16057000293734400000000000000000 := by decide +kernel

private theorem mass5_21 : piece (8/100) 2 1 =
    27694388651393940733293772157 / 257323722656000000000000000000 := by decide +kernel

theorem integral5 : integralFloor (8/100) ≤ priceSum (8/100) := by
  rw [six_eq, six, mass5_00, mass5_01, mass5_10, mass5_11, mass5_20, mass5_21]
  decide +kernel

end OddZetaCount.PriceCubic.Cells
