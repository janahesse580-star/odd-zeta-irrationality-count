import OddZetaCount.DirectGates
import OddZetaCount.PriceType

/-!
# Two valuation digits suffice for the greedy integral

The three-support price and the greedy price have the same four short
multipliers. In the even case a fifth gate tests whether 9m/2 is selected.
All arithmetic below uses rational parameters.
-/

set_option autoImplicit false
namespace OddZetaCount.PriceCubic.Cells
open Finset Round50 AffineTree Direct Layers RankAllocation

def mask (z : PriceType 2) : Finset ℕ :=
  (if 0 < z.1.val then {2} else ∅) ∪ (if 0 < z.2.1.val then {3} else ∅) ∪ z.2.2.val

def threshold (i : ℚ) := (1+i) * capVal8 / 2
def residue (s L : ℚ) := (leaf s (-L)).upper (constTree 0)

def cell (even four h₂ h₃ h₄ h₅ h₉ : Bool) (f s₂ s₃ s₄ s₅ L : ℚ) : AffineTree :=
  let bound := (slope f).lower (constTree L)
  let a₂ := if h₂ then
      if h₄ then (slope s₂).minus (residue s₄ L) else residue s₂ L
    else constTree L
  let a₃ := if h₃ then
      if even && !(four && h₉) then constTree 0 else residue s₃ L
    else constTree L
  let a₅ := if h₅ then
      if even then constTree 0 else residue s₅ L
    else constTree L
  bound.lower (a₂.lower (a₃.lower a₅))

def nineCut (s₃ : ℚ) : ℚ := min (2/9) (capVal8 / (3/2 * s₃))

def shortTree (M : Finset ℕ) (four : Bool) (L : ℚ) :=
  let s₂ := mult M 2
  let s₃ := mult M 3
  let s₄ := mult M 4
  let s₅ := mult M 5
  let even := decide (2 ∈ M)
  branch (1/6) (constTree 0) <|
    branch (endpoint M) (test 2 s₂ fun h₂ => test 3 s₃ fun h₃ =>
      test 4 s₄ fun h₄ => test 5 s₅ fun h₅ =>
        let k := fun h₉ => cell even four h₂ h₃ h₄ h₅ h₉ (factor M) s₂ s₃ s₄ s₅ L
        branch (nineCut s₃) (k true) (k false)) (constTree 0)

def model : PriceModel 2 :=
  fun z i => shortTree (mask z) (decide (2 ≤ z.1.val)) (threshold i.val)

def priceSum (i : ℚ) : ℚ :=
  ∑ z : PriceType 2, typeDensity z *
    (shortTree (mask z) (decide (2 ≤ z.1.val)) (threshold i)).mass 0 1

theorem priceSum_eq (i : priceNodes) : typeIntegral model i = priceSum i.val := rfl

@[simp] theorem eval_residue (s L : ℚ) (x : ℝ) :
    (residue s L).eval x = max ((s:ℝ)*x - L) 0 := by
  simp [residue, eval, sub_eq_add_neg]

theorem eval_cell (even four h₂ h₃ h₄ h₅ h₉ : Bool) (f s₂ s₃ s₄ s₅ L : ℚ) (x : ℝ) :
    (cell even four h₂ h₃ h₄ h₅ h₉ f s₂ s₃ s₄ s₅ L).eval x =
    let a₂ := if h₂ then
        if h₄ then (s₂:ℝ)*x - max ((s₄:ℝ)*x - L) 0 else max ((s₂:ℝ)*x - L) 0
      else (L:ℝ)
    let a₃ := if h₃ then
        if even && !(four && h₉) then 0 else max ((s₃:ℝ)*x - L) 0
      else (L:ℝ)
    let a₅ := if h₅ then
        if even then 0 else max ((s₅:ℝ)*x - L) 0
      else (L:ℝ)
    min (min ((f:ℝ)*x) L) (min a₂ (min a₃ a₅)) := by
  simp only [cell, apply_ite (fun y : AffineTree => y.eval x), eval_lower,
    eval_slope, eval_const, eval_minus, eval_residue, Rat.cast_zero]

end OddZetaCount.PriceCubic.Cells
