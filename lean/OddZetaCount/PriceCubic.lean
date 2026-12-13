import OddZetaCount.NodeInterpolation

/-!
# The ten-node cubic minorant for the interpolated price at q = 2

The table contains the exact decimal lower certificates printed by the
Round 50 integration script. The result here concerns interpolation of
that table. Its use for the greedy prices requires the separate integral
lower bounds at the ten nodes.

For each pair of adjacent nodes a rational tangent bounds the cubic from
above and lies below the interpolant at both endpoints. This gives a
short exact certificate without computing minimizing vertices.
-/

noncomputable section
set_option autoImplicit false

namespace OddZetaCount.PriceCubic

open Finset RankAllocation

def alpha : ℚ := 13765 / 100000
def beta : ℚ := 85 / 1000
def delta : ℚ := 18 / 100

/-- Lower certificates, with the script's common denominator 10^36. -/
def tableAt (x : ℚ) : ℚ :=
  (if x = 0/100 then 498606793431253161337320826235122215 else
   if x = 1/100 then 499983434067908926480040916176562333 else
   if x = 2/100 then 501342743210625687223486061888156154 else
   if x = 3/100 then 502684043358834119903603817242875856 else
   if x = 5/100 then 505311372503918042460911429476121333 else
   if x = 8/100 then 509111662071578708444055846359344477 else
   if x = 12/100 then 513901724905079432429326096584813841 else
   if x = 20/100 then 522374423901641996064156633235093015 else
   if x = 30/100 then 530644471618495221035007628538733447 else
   if x = 40/100 then 536030320558096836244184183715715728 else
   0) / 10^36

def cubic (t : ℚ) : ℚ := tableAt 0 + alpha*t - beta*t^2 - delta*t^3

/-- Rational points of tangency for the interval starting at x. -/
def anchor (x : ℚ) : ℚ :=
  (if x = 0/100 then 0 else
   if x = 1/100 then 10 else
   if x = 2/100 then 20 else
   if x = 3/100 then 35 else
   if x = 5/100 then 60 else
   if x = 8/100 then 90 else
   if x = 12/100 then 150 else
   if x = 20/100 then 225 else
   if x = 30/100 then 300 else
   if x = 40/100 then 440 else
   0) / 1000

def tangent (a t : ℚ) : ℚ :=
  tableAt 0 + alpha*t - (beta + delta*a) * (2 * anchor a * t - anchor a ^ 2)

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
/-- The small finite certificate only compares adjacent pairs. -/
theorem endpoint_certificate :
    ∀ a ∈ priceNodes, ∀ b ∈ priceNodes, a ≤ b →
      (∀ j ∈ priceNodes, j ≤ a ∨ b ≤ j) →
      tangent a a ≤ tableAt a ∧ tangent a b ≤ tableAt b := by
  decide +kernel

lemma tangent_majorizes {a t : ℚ} (ha : 0 ≤ a) (hat : a ≤ t) :
    cubic t ≤ tangent a t := by
  have hb : 0 ≤ beta := by norm_num [beta]
  have hd : 0 ≤ delta := by norm_num [delta]
  have h : tangent a t - cubic t =
      (beta + delta*a) * (t - anchor a)^2 + delta*(t-a)*t^2 := by
    unfold tangent cubic
    ring
  rw [← sub_nonneg, h]
  have := sub_nonneg.mpr hat
  positivity

lemma node_separation (t : ℚ) :
    ∀ j ∈ priceNodes, j ≤ (lowerNode t).val ∨ (upperNode t).val ≤ j := by
  intro j hj
  rcases le_total j (clampedOffset t) with h|h
  · exact .inl (le_max' _ _ (mem_filter.mpr ⟨hj,h⟩))
  · exact .inr (min'_le _ _ (mem_filter.mpr ⟨hj,h⟩))

lemma tangent_clamp (t : ℚ) (ht : 0 ≤ t) :
    tangent (lowerNode t).val t ≤ tangent (lowerNode t).val (clampedOffset t) := by
  have he : clampedOffset t = min (40/100) t := by rw [clampedOffset, max_eq_right ht]
  rcases le_total t (40/100) with h|h
  · rw [he, min_eq_right h]
  have hc : clampedOffset t = 40/100 := he.trans (min_eq_left h)
  have hlo : (lowerNode t).val = 40/100 := by
    apply le_antisymm ((adjacent_bounds t).1.trans_eq hc)
    have hmem : (40/100 : ℚ) ∈ priceNodes := by simp [priceNodes]
    exact le_max' _ _ (mem_filter.mpr ⟨hmem, hc.ge⟩)
  have hsl : alpha - (beta + delta * (40/100)) * (2 * anchor (40/100)) ≤ 0 := by
    decide +kernel
  rw [hc, hlo]
  unfold tangent
  linarith only [mul_nonpos_of_nonpos_of_nonneg hsl (sub_nonneg.mpr h)]

/-- Interpolation using exactly the two neighboring nodes of the greedy
price construction. The half-line after 0.40 is included. -/
theorem cubic_le_chord (t : ℚ) (ht : 0 ≤ t) :
    cubic t ≤ (1 - upperShare t) * tableAt (lowerNode t).val +
      upperShare t * tableAt (upperNode t).val := by
  obtain ⟨hl,hu⟩ := adjacent_bounds t
  obtain ⟨h0,h1,hbar⟩ := upperShare_spec t
  obtain ⟨hlow,hup⟩ := endpoint_certificate _ (lowerNode t).property _
    (upperNode t).property (hl.trans hu) (node_separation t)
  have hct : clampedOffset t ≤ t := by
    rw [clampedOffset, max_eq_right ht]
    exact min_le_right _ _
  refine (tangent_majorizes (priceNodes_nonneg (lowerNode t)) (hl.trans hct)).trans ?_
  refine (tangent_clamp t ht).trans ?_
  calc
    _ = (1 - upperShare t) * tangent (lowerNode t).val (lowerNode t).val +
        upperShare t * tangent (lowerNode t).val (upperNode t).val := by
      rw [← hbar]
      unfold tangent
      ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hlow (sub_nonneg.mpr h1))
      (mul_le_mul_of_nonneg_left hup h0)

/-- Interpolated table including the omitted product multiplier Y. -/
def tableBlend (Y t : ℚ) : ℝ :=
  ∑ i : priceNodes, offsetWeight Y t i * (tableAt i.val : ℝ)

theorem tableBlend_lower {Y t : ℚ} (hY : 0 ≤ Y) (ht : 0 ≤ t) :
    (Y : ℝ) * (cubic t : ℝ) ≤ tableBlend Y t := by
  have h := (Rat.cast_le (K := ℝ)).mpr (cubic_le_chord t ht)
  push_cast at h
  have hy : 0 ≤ (Y : ℝ) := by exact_mod_cast hY
  rw [tableBlend, offsetWeight_apply]
  exact (mul_le_mul_of_nonneg_left h hy).trans_eq (by ring)

/-- Any improved node estimates inherit the same minorant. -/
theorem actual_table_lower {Y t : ℚ} (hY : 0 ≤ Y) (ht : 0 ≤ t)
    (f : priceNodes → ℝ) (hf : ∀ i, (tableAt i.val : ℝ) ≤ f i) :
    (Y : ℝ) * (cubic t : ℝ) ≤ ∑ i, offsetWeight Y t i * f i := by
  refine (tableBlend_lower hY ht).trans (sum_le_sum ?_)
  exact fun i _ => mul_le_mul_of_nonneg_left (hf i) (offsetWeight_nonneg hY t i)

end OddZetaCount.PriceCubic
