import OddZetaCount.ChebCoeffs

/-!
# Real coordinates and row scales for the fixed-span probe

Row i starts at i=0 and has i+1 prescribed poles. The scalar C
absorbs the common integerizing factor and (n+1)^s. The variable
used with the positive pole moduli is x=t/n+1/2.
-/
noncomputable section
set_option autoImplicit false
namespace OddZetaCount.FixedSpan

open Finset

def positivePole (n s i : ℕ) : ℝ :=
  1/2 + (((i / s : ℕ) : ℝ) + 1) / n

def prefixNode (n s i : ℕ) : ℝ :=
  1/2 - ((i / s : ℕ) : ℝ) / n

def windowA (n s : ℕ) (τ : ℝ) (i : ℕ) : ℝ :=
  (positivePole n s i / (τ+1/2))^2

def windowD (n s : ℕ) (τ C : ℝ) (i : ℕ) : ℝ :=
  C / n * (∏ l ∈ range i, (positivePole n s i + prefixNode n s l)) *
    (∏ l ∈ range (i+1), (positivePole n s i + positivePole n s l)) /
    (τ+1/2)^(2*(i+1))

lemma positivePole_half (n s i : ℕ) : 1/2 ≤ positivePole n s i :=
  le_add_of_nonneg_right (by positivity)

lemma positivePole_pos (n s i : ℕ) : 0 < positivePole n s i :=
  lt_of_lt_of_le (by norm_num) (positivePole_half n s i)

lemma positivePole_add (n s i j : ℕ) :
    1 ≤ positivePole n s i + positivePole n s j := by
  linarith [positivePole_half n s i, positivePole_half n s j]

lemma positivePole_sep (n s : ℕ) {i j : ℕ} (h : j ≤ i) :
    1 ≤ positivePole n s i + prefixNode n s j := by
  have h1 : ((j / s : ℕ) : ℝ) ≤ ((i / s : ℕ) : ℝ) :=
    by exact_mod_cast Nat.div_le_div_right h
  have h2 : ((j / s : ℕ) : ℝ) / n ≤ (((i / s : ℕ) : ℝ) + 1) / n :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  unfold positivePole prefixNode
  linarith

lemma windowD_pos {n : ℕ} (hn : 0 < n) (s : ℕ) {τ C : ℝ}
    (hτ : 0 < τ+1/2) (hC : 0 < C) (i : ℕ) : 0 < windowD n s τ C i := by
  unfold windowD
  refine div_pos (mul_pos (mul_pos (by positivity) (prod_pos ?_)) (prod_pos ?_)) (by positivity)
  · intro l hl
    exact lt_of_lt_of_le zero_lt_one (positivePole_sep n s (mem_range.mp hl).le)
  · intro l _
    exact lt_of_lt_of_le zero_lt_one (positivePole_add n s i l)

end OddZetaCount.FixedSpan
