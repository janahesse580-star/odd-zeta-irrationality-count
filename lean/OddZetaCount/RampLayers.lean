import OddZetaCount.RampDensity

/-!
# Discrete layers of the loss

Each layer raises the support by one and charges the difference of two
ramps. All increments are nonnegative, including the boundary terms.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace OddZetaCount.Round50.Layers
open Finset Filter RankAllocation
open scoped Topology

theorem fee_nonneg (q i : ℕ) : 0 ≤ fee q i := by
  have hc : 0 < capVal8 := by norm_num [capVal8]
  unfold fee
  positivity

theorem cut_nonneg {f : ℚ} (hf : 0 < f) (i : ℕ) : 0 ≤ cut f i := by
  unfold cut
  apply le_min (by positivity)
  split_ifs <;> unfold capVal8 <;> positivity

def step (q i : ℕ) (f : ℚ) (B m : ℕ) :=
  ramp f (fee q (i+1)) B m - ramp f (fee q i) B m

lemma step_nonneg (q i : ℕ) (f : ℚ) (B m : ℕ) : 0 ≤ step q i f B m := by
  have hd : fee q (i+1) ≤ fee q i := by
    apply mul_le_mul_of_nonneg_left
    · exact_mod_cast (show q - (i+1) ≤ q - i by omega)
    · unfold capVal8
      positivity
  have h : (fee q (i+1):ℝ) ≤ (fee q i:ℝ) := by exact_mod_cast hd
  exact sub_nonneg.mpr (max_le_max (sub_le_sub_left
    (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg B)) _) le_rfl)

def layerTotal (P M : Finset ℕ) (q i B : ℕ) : ℝ :=
  ∑ m ∈ fiber P M (cut (factor M) i) B, step q i (factor M) B m

def bill (P : Finset ℕ) (q B : ℕ) : ℝ :=
  ∑ M ∈ P.powerset, ∑ i ∈ range q, layerTotal P M q i B

def amount (P : Finset ℕ) (q : ℕ) : ℚ :=
  ∑ M ∈ P.powerset, density P M * budget q (factor M)

theorem bill_limit {P : Finset ℕ} (hp : ∀ p ∈ P, Nat.Prime p) (q : ℕ) :
    Tendsto (fun B : ℕ => bill P q B / (B:ℝ)^2) atTop (𝓝 (amount P q : ℝ)) := by
  unfold bill amount budget
  simp only [sum_div, mul_sum, Rat.cast_sum]
  apply tendsto_finsetSum
  intro M hM
  have hs := mem_powerset.mp hM
  have hf := factor_pos hs hp
  apply tendsto_finsetSum
  intro i _
  have ht := cut_nonneg hf i
  have h := (ramp_limit hs hp hf (fee_nonneg q (i+1)) ht).sub
    (ramp_limit hs hp hf (fee_nonneg q i) ht)
  rw [unitArea, mul_sub, Rat.cast_sub]
  exact h.congr (fun B => by rw [layerTotal]; simp only [step, sum_sub_distrib, sub_div])

lemma step_sum {f : ℚ} {q B m t : ℕ} (hq : 0 < q)
    (hcap : (f:ℝ) * m ≤ (capVal8:ℝ) * B) :
    (∑ i ∈ range (min q t), step q i f B m) =
      ramp f (fee q (min q t)) B m := by
  have hf : fee q 0 = capVal8 := by
    unfold fee
    rw [Nat.sub_zero, div_mul_cancel₀ _ (by exact_mod_cast hq.ne')]
  have hz : ramp f (fee q 0) B m = 0 := by
    rw [hf, ramp, line, max_eq_right (sub_nonpos.mpr hcap)]
  unfold step
  rw [sum_range_sub (fun i => ramp f (fee q i) B m), hz, sub_zero]

lemma fee_support (q t : ℕ) :
    (fee q (min q t) : ℝ) =
      (capVal8:ℝ) / q * max ((q:ℝ) - t) 0 := by
  unfold fee
  rw [Rat.cast_mul, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast,
    Nat.cast_sub (min_le_left _ _), Nat.cast_min]
  rcases le_total (q:ℝ) t with h|h
  · rw [min_eq_left h, sub_self, max_eq_right (sub_nonpos.mpr h)]
  · rw [min_eq_right h, max_eq_left (sub_nonneg.mpr h)]

end OddZetaCount.Round50.Layers
