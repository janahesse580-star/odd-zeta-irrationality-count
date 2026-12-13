import OddZetaCount.AffineTree

/-!
# A rational piecewise affine tree for the three-support price

The flags h₂,h₃,h₄,h₅ are the four possible extra multiples above
the lower endpoint 1/6. The slopes sⱼ = j f(jm) are fixed on a mask.
-/

set_option autoImplicit false
namespace OddZetaCount.Round50.Direct
open AffineTree

def ceiling : ℚ := capVal8 * (1 - 1 / 3)
def quota (h₂ h₃ h₄ h₅ : Bool) : ℚ :=
  capVal8 / 3 * ((2 - (h₂.toNat + h₃.toNat + h₄.toNat + h₅.toNat) : ℕ) : ℚ)
def stop (even triple h₃ h₅ : Bool) :=
  (h₃ && even) || (h₅ && (even || triple))

def constTree (a : ℚ) := leaf 0 a
def slope (a : ℚ) := leaf a 0
def spare (s : ℚ) := (leaf s (-ceiling)).upper (constTree 0)

def memo (s₂ s₄ : ℚ) (h₄ : Bool) :=
  let t := (slope s₂).lower (constTree ceiling)
  if h₄ then t.lower ((constTree (capVal8/3)).plus (spare s₄)) else t

def block (even triple : Bool) (f s₂ s₃ s₄ s₅ : ℚ) (h₂ h₃ h₄ h₅ : Bool) : AffineTree :=
  let bound := (slope f).lower (constTree ceiling)
  let e := constTree (quota h₂ h₃ h₄ h₅)
  if stop even triple h₃ h₅ then bound.lower e
  else
    let a₂ := if h₂ then e.plus ((slope s₂).minus (memo s₂ s₄ h₄)) else constTree ceiling
    let a₃ := if h₃ then e.plus (spare s₃) else constTree ceiling
    let a₅ := if h₅ then e.plus (spare s₅) else constTree ceiling
    bound.lower (a₂.lower (a₃.lower a₅))

def gate (j : ℕ) (s : ℚ) : ℚ := min (1 / (j:ℚ)) (capVal8 / s)

def test (j : ℕ) (s : ℚ) (k : Bool → AffineTree) :=
  branch (gate j s) (k true) (k false)

/-- The cap upper endpoint is applied in the outer sum. -/
def price (even triple : Bool) (f s₂ s₃ s₄ s₅ : ℚ) : AffineTree :=
  branch (1/6) (constTree 0)
    (test 2 s₂ fun h₂ => test 3 s₃ fun h₃ => test 4 s₄ fun h₄ => test 5 s₅ fun h₅ =>
      block even triple f s₂ s₃ s₄ s₅ h₂ h₃ h₄ h₅)

@[simp] theorem eval_const (a : ℚ) (x : ℝ) : (constTree a).eval x = a := by
  simp [constTree, eval]

@[simp] theorem eval_slope (a : ℚ) (x : ℝ) : (slope a).eval x = (a:ℝ)*x := by
  simp [slope, eval]

@[simp] theorem eval_spare (a : ℚ) (x : ℝ) :
    (spare a).eval x = max ((a:ℝ)*x - ceiling) 0 := by
  simp [spare, eval, sub_eq_add_neg]

theorem eval_test {j : ℕ} {s : ℚ} {x : ℝ} {b : Bool}
    (h : x ≤ (gate j s : ℝ) ↔ b = true) (k : Bool → AffineTree) :
    (test j s k).eval x = (k b).eval x := by
  rw [test, eval]
  cases b <;> simp [h]

theorem eval_memo (s₂ s₄ : ℚ) (h₄ : Bool) (x : ℝ) :
    (memo s₂ s₄ h₄).eval x =
      if h₄ then min (min ((s₂:ℝ)*x) ceiling)
        ((capVal8:ℝ)/3 + max ((s₄:ℝ)*x - ceiling) 0)
      else min ((s₂:ℝ)*x) ceiling := by
  cases h₄ <;> simp [memo]

theorem eval_block (even triple : Bool) (f s₂ s₃ s₄ s₅ : ℚ) (h₂ h₃ h₄ h₅ : Bool)
    (x : ℝ) :
    (block even triple f s₂ s₃ s₄ s₅ h₂ h₃ h₄ h₅).eval x =
    let e : ℝ := quota h₂ h₃ h₄ h₅
    let a₂ := if h₂ then e + ((s₂:ℝ)*x - (memo s₂ s₄ h₄).eval x) else (ceiling:ℝ)
    let a₃ := if h₃ then e + max ((s₃:ℝ)*x - ceiling) 0 else (ceiling:ℝ)
    let a₅ := if h₅ then e + max ((s₅:ℝ)*x - ceiling) 0 else (ceiling:ℝ)
    min (min ((f:ℝ)*x) ceiling) (if stop even triple h₃ h₅ then e else min a₂ (min a₃ a₅)) := by
  simp only [block, apply_ite (fun y : AffineTree => y.eval x), eval_lower, eval_slope,
    eval_const, eval_plus, eval_minus, eval_spare]
  split <;> rfl

end OddZetaCount.Round50.Direct
