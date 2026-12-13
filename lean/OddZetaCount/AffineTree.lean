import OddZetaCount.RampDensity

/-!
# Piecewise affine prices with exact rational integrals

Leaves represent ax+b. Left branches include the splitting point, which
matches the closed cap and the open lower cutoff on a price. The integral
recursion visits only branches that meet the requested interval.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000
namespace OddZetaCount.Round50

inductive AffineTree where
  | leaf (a b : ℚ)
  | branch (pivot : ℚ) (lo hi : AffineTree)

namespace AffineTree

noncomputable def eval : AffineTree → ℝ → ℝ
  | leaf a b, x => (a:ℝ) * x + b
  | branch p lo hi, x => if x ≤ p then lo.eval x else hi.eval x

def mass : AffineTree → ℚ → ℚ → ℚ
  | leaf a b, l, r => (r - l) * (a * (r + l) / 2 + b)
  | branch p lo hi, l, r =>
    if p ≤ l then hi.mass l r
    else if r ≤ p then lo.mass l r
    else lo.mass l p + hi.mass p r

/-- Induction over the nonempty restrictions of a tree. The invariant may
refer to values at the right endpoint, but not at the left endpoint. -/
theorem mass_induct (P : ℚ → ℚ → (ℝ → ℝ) → ℚ → Prop)
    (base : ∀ l r : ℚ, 0 ≤ l → l ≤ r → r ≤ 1 → ∀ a b : ℚ,
      P l r (fun x => (a:ℝ) * x + b) ((r - l) * (a * (r + l) / 2 + b)))
    (congr : ∀ l r : ℚ, 0 ≤ l → l ≤ r → r ≤ 1 → ∀ (f g : ℝ → ℝ) (v : ℚ),
      (∀ x : ℝ, (l:ℝ) < x → x ≤ r → f x = g x) → P l r f v → P l r g v)
    (join : ∀ l p r : ℚ, 0 ≤ l → l < p → p < r → r ≤ 1 →
      ∀ (f : ℝ → ℝ) (a b : ℚ), P l p f a → P p r f b → P l r f (a+b))
    (tree : AffineTree) {l r : ℚ} (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ 1) :
    P l r tree.eval (tree.mass l r) := by
  induction tree generalizing l r with
  | leaf a b => exact base l r hl hlr hr a b
  | branch p lo hi ihl ihr =>
    rw [mass]
    split_ifs with h1 h2
    · refine congr l r hl hlr hr _ _ _ ?_ (ihr hl hlr hr)
      intro x hx _
      have h : (p:ℝ) ≤ l := by exact_mod_cast h1
      rw [eval, ite_eq_right (not_le.mpr (h.trans_lt hx))]
    · refine congr l r hl hlr hr _ _ _ ?_ (ihl hl hlr hr)
      intro x _ hx
      have h : (r:ℝ) ≤ p := by exact_mod_cast h2
      rw [eval, ite_eq_left (hx.trans h)]
    · have hlp := not_le.mp h1
      have hpr := not_le.mp h2
      have hp1 := hpr.le.trans hr
      have hp0 := hl.trans hlp.le
      refine join l p r hl hlp hpr hr _ _ _ ?_ ?_
      · refine congr l p hl hlp.le hp1 _ _ _ ?_ (ihl hl hlp.le hp1)
        intro x _ hx
        rw [eval, ite_eq_left hx]
      · refine congr p r hp0 hpr.le hr _ _ _ ?_ (ihr hp0 hpr.le hr)
        intro x hx _
        rw [eval, ite_eq_right (not_le.mpr hx)]

def bind (t : AffineTree) (k : ℚ → ℚ → AffineTree) : AffineTree :=
  match t with
  | leaf a b => k a b
  | branch p lo hi => branch p (lo.bind k) (hi.bind k)

theorem eval_bind (t : AffineTree) (k : ℚ → ℚ → AffineTree)
    (x : ℝ) (F : ℝ → ℝ) (h : ∀ a b, (k a b).eval x = F ((a:ℝ)*x+b)) :
    (t.bind k).eval x = F (t.eval x) := by
  induction t with
  | leaf a b => exact h a b
  | branch p lo hi hl hr =>
    simp only [bind, eval, hl, hr]
    split <;> rfl

def plus (s t : AffineTree) :=
  s.bind fun a b => t.bind fun c d => leaf (a+c) (b+d)
def minus (s t : AffineTree) :=
  s.bind fun a b => t.bind fun c d => leaf (a-c) (b-d)

def lowerLine (a b c d : ℚ) : AffineTree :=
  if a = c then leaf a (min b d)
  else if c < a then branch ((d-b)/(a-c)) (leaf a b) (leaf c d)
  else branch ((b-d)/(c-a)) (leaf c d) (leaf a b)

def lower (s t : AffineTree) := s.bind fun a b => t.bind (lowerLine a b)
def upper (s t : AffineTree) := (s.plus t).minus (s.lower t)

@[simp] theorem eval_plus (s t : AffineTree) (x : ℝ) :
    (s.plus t).eval x = s.eval x + t.eval x := by
  apply eval_bind _ _ x (fun y => y + t.eval x)
  intro a b
  apply eval_bind _ _ x (fun z => (a:ℝ)*x+b+z)
  intro c d
  simp only [eval, Rat.cast_add]
  ring

@[simp] theorem eval_minus (s t : AffineTree) (x : ℝ) :
    (s.minus t).eval x = s.eval x - t.eval x := by
  apply eval_bind _ _ x (fun y => y - t.eval x)
  intro a b
  apply eval_bind _ _ x (fun z => (a:ℝ)*x+b-z)
  intro c d
  simp only [eval, Rat.cast_sub]
  ring

theorem eval_lowerLine (a b c d : ℚ) (x : ℝ) :
    (lowerLine a b c d).eval x = min ((a:ℝ)*x+b) ((c:ℝ)*x+d) := by
  rw [lowerLine]
  split_ifs with he h
  · subst c
    rw [eval, Rat.cast_min, min_add_add_left]
  · have hp : (0:ℝ) < (a:ℝ) - c := by exact_mod_cast sub_pos.mpr h
    simp only [eval, Rat.cast_div, Rat.cast_sub, le_div_iff₀ hp]
    split_ifs with hx
    · exact (min_eq_left (by linarith)).symm
    · exact (min_eq_right (by linarith)).symm
  · have hp : (0:ℝ) < (c:ℝ) - a := by exact_mod_cast sub_pos.mpr (lt_of_le_of_ne (not_lt.mp h) he)
    simp only [eval, Rat.cast_div, Rat.cast_sub, le_div_iff₀ hp]
    split_ifs with hx
    · exact (min_eq_right (by linarith)).symm
    · exact (min_eq_left (by linarith)).symm

@[simp] theorem eval_lower (s t : AffineTree) (x : ℝ) :
    (s.lower t).eval x = min (s.eval x) (t.eval x) := by
  apply eval_bind _ _ x (fun y => min y (t.eval x))
  intro a b
  exact eval_bind _ _ x (min ((a:ℝ)*x+b)) (fun c d => eval_lowerLine a b c d x)

@[simp] theorem eval_upper (s t : AffineTree) (x : ℝ) :
    (s.upper t).eval x = max (s.eval x) (t.eval x) := by
  rw [upper, eval_minus, eval_plus, eval_lower, sub_eq_iff_eq_add, max_add_min]

end AffineTree
end OddZetaCount.Round50
