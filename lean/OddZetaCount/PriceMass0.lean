import OddZetaCount.CellSum

/-! # The six conditional integrals at node 0/100

Each proposed rational integral is checked by kernel reduction of the
tree. The final comparison uses these exact values.
-/

set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 15000
namespace OddZetaCount.PriceCubic.Cells

private theorem mass0_00 : piece (0/100) 0 0 =
    43411820118534934453482485471 / 1891806580061798400000000000000 := by decide +kernel

private theorem mass0_01 : piece (0/100) 0 1 =
    159639953548359386768464129691 / 3468312063446630400000000000000 := by decide +kernel

private theorem mass0_10 : piece (0/100) 1 0 =
    344614613634344683158423791419 / 3468312063446630400000000000000 := by decide +kernel

private theorem mass0_11 : piece (0/100) 1 1 =
    12122637171653270051818268369 / 115610402114887680000000000000 := by decide +kernel

private theorem mass0_20 : piece (0/100) 2 0 =
    345154104589288625160846686011 / 3468312063446630400000000000000 := by decide +kernel

private theorem mass0_21 : piece (0/100) 2 1 =
    60702553502363709645382253077 / 578052010574438400000000000000 := by decide +kernel

theorem integral0 : integralFloor (0/100) ≤ priceSum (0/100) := by
  rw [six_eq, six, mass0_00, mass0_01, mass0_10, mass0_11, mass0_20, mass0_21]
  decide +kernel

end OddZetaCount.PriceCubic.Cells
