import OddZetaCount.PriceLimits

/-!
# Affine ramps on finite prime masks

A gate at x ≤ t and a positive part with threshold d have breakpoints
t and min t (d/f). The lattice average follows from the zeroth and
first power moments on the mask, including both endpoints.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
namespace OddZetaCount.Round50.Layers
open Finset Filter
open scoped Topology

def factor (M : Finset ℕ) : ℚ := ∏ p ∈ M, (1 - 1 / (p : ℚ))
def density (P M : Finset ℕ) : ℚ := (∏ p ∈ M, 1 / (p : ℚ)) * factor (P \ M)
def fiber (P M : Finset ℕ) (t : ℚ) (B : ℕ) : Finset ℕ :=
  (Icc 1 ⌊(t : ℝ) * B⌋₊).filter (fun m => ∀ p ∈ P, p ∣ m ↔ p ∈ M)

lemma factor_pos {P M : Finset ℕ} (hs : M ⊆ P) (hp : ∀ p ∈ P, Nat.Prime p) :
    0 < factor M := by
  refine prod_pos (fun p h => ?_)
  have h2 : (2:ℚ) ≤ p := by exact_mod_cast (hp p (hs h)).two_le
  linarith [one_div_le_one_div_of_le (show (0:ℚ) < 2 by norm_num) h2]

def line (f d : ℚ) (B m : ℕ) : ℝ := (f:ℝ) * m - (d:ℝ) * B
def primitive (f d t : ℚ) := f * t ^ 2 / 2 - d * t
def area (f d t : ℚ) := primitive f d t - primitive f d (min t (d/f))

theorem line_limit {P M : Finset ℕ} (hs : M ⊆ P) (hp : ∀ p ∈ P, Nat.Prime p)
    (f d t : ℚ) (ht : 0 ≤ t) :
    Tendsto (fun B : ℕ => (∑ m ∈ fiber P M t B, line f d B m) / (B:ℝ)^2)
      atTop (𝓝 ((density P M * primitive f d t : ℚ) : ℝ)) := by
  have ht' : (0:ℝ) ≤ t := by exact_mod_cast ht
  have h0 := mask_multiples_pow_div_tendsto hs hp ht' (k:=0) (by decide)
  have h1 := mask_multiples_pow_div_tendsto hs hp ht' (k:=1) (by decide)
  have h := (h1.const_mul (f:ℝ)).sub (h0.const_mul (d:ℝ))
  norm_num only [pow_one, pow_zero, Nat.cast_zero, Nat.cast_one, zero_add, one_add_one_eq_two,
    div_one, Finset.sum_const, nsmul_eq_mul, mul_one] at h
  convert h using 2
  · rename_i B
    unfold line fiber
    rw [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
    by_cases hb : B = 0
    · simp [hb]
    have hb' : (B:ℝ) ≠ 0 := by exact_mod_cast hb
    field_simp
  · unfold density factor primitive
    push_cast
    ring

def ramp (f d : ℚ) (B m : ℕ) : ℝ := max (line f d B m) 0

lemma ramp_sum (P M : Finset ℕ) {f d t : ℚ} (hf : 0 < f) (hd : 0 ≤ d) (ht : 0 ≤ t)
    (B : ℕ) :
    (∑ m ∈ fiber P M t B, ramp f d B m) =
      (∑ m ∈ fiber P M t B, line f d B m) -
      (∑ m ∈ fiber P M (min t (d/f)) B, line f d B m) := by
  have hf' : (0:ℝ) < f := by exact_mod_cast hf
  have hd' : (0:ℝ) ≤ d := by exact_mod_cast hd
  have ht' : (0:ℝ) ≤ t := by exact_mod_cast ht
  have he : fiber P M (min t (d/f)) B =
      (fiber P M t B).filter (fun m => line f d B m ≤ 0) := by
    ext m
    simp only [fiber, mem_filter, mem_Icc, line, sub_nonpos, Rat.cast_min, Rat.cast_div,
      min_mul_of_nonneg _ _ (Nat.cast_nonneg B), Nat.le_floor_iff (show (0:ℝ) ≤
        min ((t:ℝ)*B) ((d:ℝ)*B/f) by positivity),
      Nat.le_floor_iff (mul_nonneg ht' (Nat.cast_nonneg B)), le_min_iff,
      div_mul_eq_mul_div, le_div_iff₀ hf']
    rw [mul_comm (m:ℝ) (f:ℝ)]
    tauto
  rw [he, sum_filter, ← sum_sub_distrib]
  refine sum_congr rfl (fun m _ => ?_)
  unfold ramp
  split_ifs with h
  · rw [max_eq_right h, sub_self]
  · rw [max_eq_left (le_of_not_ge h), sub_zero]

theorem ramp_limit {P M : Finset ℕ} (hs : M ⊆ P) (hp : ∀ p ∈ P, Nat.Prime p)
    {f d t : ℚ} (hf : 0 < f) (hd : 0 ≤ d) (ht : 0 ≤ t) :
    Tendsto (fun B : ℕ => (∑ m ∈ fiber P M t B, ramp f d B m) / (B:ℝ)^2)
      atTop (𝓝 ((density P M * area f d t : ℚ) : ℝ)) := by
  have h := (line_limit hs hp f d t ht).sub
    (line_limit hs hp f d (min t (d / f)) (le_min ht (div_nonneg hd hf.le)))
  rw [area, mul_sub, Rat.cast_sub]
  exact h.congr (fun B => by rw [ramp_sum P M hf hd ht, sub_div])

def cut (f : ℚ) (i : ℕ) : ℚ :=
  min (1 / (i+1:ℚ)) ((if i < 2 then capVal8 else capVal8 / 2) / f)

def fee (q i : ℕ) : ℚ := capVal8 / q * ((q - i : ℕ) : ℚ)

def unitArea (q i : ℕ) (f : ℚ) : ℚ :=
  area f (fee q (i+1)) (cut f i) - area f (fee q i) (cut f i)

def budget (q : ℕ) (f : ℚ) : ℚ := ∑ i ∈ range q, unitArea q i f

end OddZetaCount.Round50.Layers
