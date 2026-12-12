import OddZetaCount.LargeSupportPoint

/-!
# A gap in support sizes for the eight-prime cap

For q ≥ 19 a positive loss excludes every support size from 3 to q - 3.
This yields a shorter initial segment with a linearly increasing bound,
and a smaller terminal charge, than the estimate for q ≥ 64.
-/

noncomputable section
set_option autoImplicit false

namespace OddZetaCount.RankAllocation

open Finset Round50

/-- The quadratic t(q-t) is at least 3(q-3) on the excluded interval.
For this cap constant, 3c(q-3) is already greater than q at q = 19. -/
lemma support_gap_of_loss {B q m : ℕ} (hB : 0 < B) (hq : 19 ≤ q)
    (hm : m ∈ capScales capPrimes8 capVal8 B)
    (hpos : discount (capScales capPrimes8 capVal8 B) capVal8 q m <
      (Nat.totient m : ℝ) / B) :
    let t := supportSize (capScales capPrimes8 capVal8 B) m
    t ≤ 2 ∨ q - 2 ≤ t := by
  intro t
  let c := (capVal8 : ℝ)
  have hS : ∀ d ∈ capScales capPrimes8 capVal8 B, 0 < d ∧ d ≤ B := by
    intro d hd
    have h := mem_Icc.mp (mem_filter.mp hd).1
    omega
  have hBR : 0 < (B : ℝ) := by exact_mod_cast hB
  have hqR : 19 ≤ (q : ℝ) := by exact_mod_cast hq
  have hq0 : 0 < (q : ℝ) := by linarith
  have hc : 0 < c := by norm_num [c, capVal8]
  have htB : (t : ℝ) * m ≤ B := by exact_mod_cast supportSize_mul_le hS (hS m hm).1
  by_contra! hbad
  have ht3 : 3 ≤ (t : ℝ) := by exact_mod_cast (show 3 ≤ t by omega)
  have htq : (t : ℝ) + 3 ≤ q := by exact_mod_cast (show t + 3 ≤ q by omega)
  have hquad : 3 * ((q : ℝ) - 3) ≤ (t : ℝ) * (q - (t : ℝ)) := by
    have hleft : 0 ≤ (t : ℝ) - 3 := by linarith
    have hright : 0 ≤ (q : ℝ) - t - 3 := by linarith
    linarith only [mul_nonneg hleft hright]
  have hslope : (q : ℝ) ≤ c * (3 * ((q : ℝ) - 3)) := by
    norm_num [c, capVal8]
    linarith only [hqR]
  have hmin : 1 ≤ c / q * ((q : ℝ) - t) * t := by
    calc
      1 ≤ c * ((t : ℝ) * (q - (t : ℝ))) / q := by
        rw [le_div_iff₀ hq0, one_mul]
        exact hslope.trans (mul_le_mul_of_nonneg_left hquad hc.le)
      _ = _ := by ring
  have hx : c / q * ((q : ℝ) - t) < (m : ℝ) / B := by
    have hphi : (Nat.totient m : ℝ) ≤ m := by exact_mod_cast Nat.totient_le m
    refine lt_of_le_of_lt ?_ (hpos.trans_le (div_le_div_of_nonneg_right hphi hBR.le))
    exact mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
  have hmax : (m : ℝ) / B * t ≤ 1 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hBR, one_mul, mul_comm]
    exact htB
  exact (not_lt_of_ge (hmax.trans hmin)) (mul_lt_mul_of_pos_right hx (by linarith))

/-- In the larger-support alternative, m/B ≤ 1/(q-2) ≤ 9/(8q). -/
lemma supportSize_le_two_of_strong_loss {B q m : ℕ} (hB : 0 < B) (hq : 19 ≤ q)
    (hm : m ∈ capScales capPrimes8 capVal8 B)
    (hlarge : 9 * (B : ℝ) / (8 * q) < (m : ℝ))
    (hpos : discount (capScales capPrimes8 capVal8 B) capVal8 q m <
      (Nat.totient m : ℝ) / B) :
    supportSize (capScales capPrimes8 capVal8 B) m ≤ 2 := by
  rcases support_gap_of_loss hB hq hm hpos with h|h
  · exact h
  let t := supportSize (capScales capPrimes8 capVal8 B) m
  have hS : ∀ d ∈ capScales capPrimes8 capVal8 B, 0 < d ∧ d ≤ B := by
    intro d hd
    have hd' := mem_Icc.mp (mem_filter.mp hd).1
    omega
  have htB : (t : ℝ) * m ≤ B := by exact_mod_cast supportSize_mul_le hS (hS m hm).1
  have ht : (q : ℝ) ≤ t + (2 : ℝ) := by
    change q - 2 ≤ t at h
    exact_mod_cast (show q ≤ t + 2 by omega)
  have hqR : 19 ≤ (q : ℝ) := by exact_mod_cast hq
  have hq0 : 0 < 8 * (q : ℝ) := by linarith
  have hcomp : 8 * (q : ℝ) ≤ 9 * (t : ℝ) := by linarith only [ht, hqR]
  have hmul := mul_le_mul_of_nonneg_right hcomp (Nat.cast_nonneg m : 0 ≤ (m : ℝ))
  exfalso
  linarith only [(div_lt_iff₀ hq0).mp hlarge, hmul, htB]

/-- Uniform pointwise estimate on the cap scales, with the exact natural
floor in the smaller cap. -/
theorem strong_support_point {B q m : ℕ} (hB : 0 < B) (hq : 19 ≤ q)
    (hm : m ∈ capScales capPrimes8 capVal8 B) :
    max ((Nat.totient m : ℝ) / B -
      discount (capScales capPrimes8 capVal8 B) capVal8 q m) 0 ≤
      (if (m : ℝ) ≤ 9 * (B : ℝ) / (8 * q) then (m : ℝ) / B else 0) +
      (if m ∈ capScales capPrimes8 capVal8 ⌊(1 - 2 / (q : ℝ)) * B⌋₊
       then (0 : ℝ) else (4 : ℝ) / (5 * q)) := by
  let S := capScales capPrimes8 capVal8 B
  let c := (capVal8 : ℝ)
  let w := (Nat.totient m : ℝ) / B
  let d := discount S c q m
  let T := ⌊(1 - 2 / (q : ℝ)) * B⌋₊
  have hprime : ∀ p ∈ capPrimes8, p.Prime := by decide
  have hc : 0 < c := by norm_num [c, capVal8]
  have hBR : 0 < (B : ℝ) := by exact_mod_cast hB
  have hqR : 19 ≤ (q : ℝ) := by exact_mod_cast hq
  have hq0 : 0 < (q : ℝ) := by linarith
  have htwo : 0 ≤ (m : ℝ) / B := by positivity
  have hone : 0 ≤ (4 : ℝ) / (5 * q) := by positivity
  have htail : 0 ≤ (if m ∈ capScales capPrimes8 capVal8 T then (0 : ℝ) else (4 : ℝ) / (5 * q)) :=
    ite_nonneg le_rfl hone
  by_cases hsmall : (m : ℝ) ≤ 9 * (B : ℝ) / (8 * q)
  · rw [ite_eq_left hsmall]
    refine le_trans ?_ (le_add_of_nonneg_right htail)
    refine max_le ?_ htwo
    have hd : 0 ≤ d := mul_nonneg (div_nonneg hc.le hq0.le) (le_max_right _ _)
    have hphi : (Nat.totient m : ℝ) ≤ m := by exact_mod_cast Nat.totient_le m
    exact (sub_le_self w hd).trans (div_le_div_of_nonneg_right hphi hBR.le)
  rw [ite_eq_right hsmall, zero_add]
  by_cases hpos : d < w
  · have ht := supportSize_le_two_of_strong_loss hB hq hm (not_le.mp hsmall) hpos
    have htR : (supportSize S m : ℝ) ≤ 2 := by exact_mod_cast ht
    have hdisc : c * (1 - 2 / (q : ℝ)) ≤ d := by
      calc
        _ = c / q * ((q : ℝ) - 2) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left
          ((sub_le_sub_left htR _).trans (le_max_left _ _)) (by positivity)
    have hnot : m ∉ capScales capPrimes8 capVal8 T := by
      intro hmem
      have hfac : 0 ≤ 1 - 2 / (q : ℝ) :=
        sub_nonneg.mpr ((div_le_iff₀ hq0).mpr (by linarith))
      have hfloor : (T : ℝ) ≤ (1 - 2 / (q : ℝ)) * B :=
        Nat.floor_le (mul_nonneg hfac hBR.le)
      apply (not_le_of_gt hpos)
      refine le_trans ?_ hdisc
      apply (div_le_iff₀ hBR).mpr
      rw [mul_assoc]
      exact (capScales_totient_le hprime hmem).trans (mul_le_mul_of_nonneg_left hfloor hc.le)
    rw [ite_eq_right hnot]
    refine max_le ?_ hone
    have hw : w ≤ c := (div_le_iff₀ hBR).mpr (capScales_totient_le hprime hm)
    calc
      w - d ≤ c - c * (1 - 2 / (q : ℝ)) := sub_le_sub hw hdisc
      _ = 2 * c / q := by ring
      _ ≤ ((4 : ℝ) / 5) / q := div_le_div_of_nonneg_right (by norm_num [c, capVal8]) hq0.le
      _ = (4 : ℝ) / (5 * q) := by ring
  · rw [max_eq_right (sub_nonpos.mpr (not_lt.mp hpos))]
    exact htail

end OddZetaCount.RankAllocation
