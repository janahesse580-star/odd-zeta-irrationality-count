import OddZetaCount.NodeInterpolation

/-!
# Pointwise loss estimate for support parameter q ≥ 64

Outside the initial segment m ≤ 2B/q, a positive loss forces at most
two multiples in the full support. Its size is at most 1/q and it vanishes
on the cap scaled down by 1 - 2/q.
-/

noncomputable section
set_option autoImplicit false

namespace OddZetaCount.RankAllocation

open Finset Round50

/-- Every counted multiple has a distinct positive multiplier at most B/m. -/
lemma supportSize_mul_le {S : Finset ℕ} {B m : ℕ}
    (hS : ∀ d ∈ S, 0 < d ∧ d ≤ B) (hm : 0 < m) :
    supportSize S m * m ≤ B := by
  have hsub : S.filter (fun d => m ∣ d) ⊆
      (Icc 1 (B / m)).image (fun j => j * m) := by
    intro d hd
    obtain ⟨hdS, hdiv⟩ := mem_filter.mp hd
    obtain ⟨hd0, hdB⟩ := hS d hdS
    exact mem_image.mpr ⟨d / m, mem_Icc.mpr
      ⟨Nat.div_pos (Nat.le_of_dvd hd0 hdiv) hm, Nat.div_le_div_right hdB⟩,
      Nat.div_mul_cancel hdiv⟩
  have hcard : supportSize S m ≤ B / m := by
    refine ((card_le_card hsub).trans card_image_le).trans ?_
    simp
  exact (Nat.mul_le_mul_right m hcard).trans (Nat.div_mul_le_self B m)

/-- A row larger than 2B/q with positive clipped loss has at most two
multiples. The first bound gives m/B > 1/6 and hence at most five
multiples. Substitution then gives m/B > 1/3. -/
lemma supportSize_le_two_of_loss {B q m : ℕ} (hB : 0 < B) (hq : 64 ≤ q)
    (hm : m ∈ capScales capPrimes8 capVal8 B)
    (hlarge : 2 * (B : ℝ) / q < (m : ℝ))
    (hpos : discount (capScales capPrimes8 capVal8 B) capVal8 q m <
      (Nat.totient m : ℝ) / B) :
    supportSize (capScales capPrimes8 capVal8 B) m ≤ 2 := by
  let S := capScales capPrimes8 capVal8 B
  let c := (capVal8 : ℝ)
  let t := supportSize S m
  have hS : ∀ d ∈ S, 0 < d ∧ d ≤ B := by
    intro d hd
    have h := mem_Icc.mp (mem_filter.mp hd).1
    omega
  have hm0 := (hS m hm).1
  have hBR : 0 < (B : ℝ) := by exact_mod_cast hB
  have hqR : 64 ≤ (q : ℝ) := by exact_mod_cast hq
  have hq0 : 0 < (q : ℝ) := by linarith
  have hc : 0 < c := by norm_num [c, capVal8]
  have htB : (t : ℝ) * m ≤ B := by exact_mod_cast supportSize_mul_le hS hm0
  have hhalf : (t : ℝ) < (q : ℝ) / 2 := by
    have hl := (div_lt_iff₀ hq0).mp hlarge
    by_contra! hn
    linarith only [hl, htB, mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg m : 0 ≤ (m : ℝ))]
  have hx : c / q * max ((q : ℝ) - t) 0 < (m : ℝ) / B := by
    have hphi : (Nat.totient m : ℝ) ≤ m := by exact_mod_cast Nat.totient_le m
    exact hpos.trans_le (div_le_div_of_nonneg_right hphi hBR.le)
  have hdiscount : c - c / q * t < (m : ℝ) / B := by
    refine lt_of_le_of_lt ?_ hx
    calc
      _ = c / q * ((q : ℝ) - t) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
  have hsplit : c / q * t ≤ c / 2 := by
    refine le_trans (mul_le_mul_of_nonneg_left hhalf.le
      (div_nonneg hc.le hq0.le)) ?_
    exact le_of_eq (by field_simp)
  have hx6 : (1 : ℝ) / 6 < m / (B : ℝ) := by
    have hc6 : (1 : ℝ) / 6 < c / 2 := by norm_num [c, capVal8]
    linarith only [hc6, hsplit, hdiscount]
  have ht5 : (t : ℝ) ≤ 5 := by
    have hlt : (t : ℝ) < 6 := by
      by_contra! hn
      linarith only [(lt_div_iff₀ hBR).mp hx6, htB,
        mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg m : 0 ≤ (m : ℝ))]
    have hlt' : t < 6 := by exact_mod_cast hlt
    exact_mod_cast (show t ≤ 5 by omega)
  have hcut : c / q * t ≤ c / 64 * 5 :=
    mul_le_mul (div_le_div_of_nonneg_left hc.le (by norm_num) hqR)
      ht5 (Nat.cast_nonneg _) (by positivity)
  have hx3 : (1 : ℝ) / 3 < m / (B : ℝ) := by
    have hc3 : (1 : ℝ) / 3 < c - c / 64 * 5 := by norm_num [c, capVal8]
    linarith only [hc3, hcut, hdiscount]
  have hlt : (t : ℝ) < 3 := by
    by_contra! hn
    linarith only [(lt_div_iff₀ hBR).mp hx3, htB,
      mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg m : 0 ≤ (m : ℝ))]
  have hlt' : t < 3 := by exact_mod_cast hlt
  change t ≤ 2
  omega

/-- Uniform pointwise estimate on the cap scales, with the exact natural
floor in the smaller cap. -/
theorem large_support_point {B q m : ℕ} (hB : 0 < B) (hq : 64 ≤ q)
    (hm : m ∈ capScales capPrimes8 capVal8 B) :
    max ((Nat.totient m : ℝ) / B -
      discount (capScales capPrimes8 capVal8 B) capVal8 q m) 0 ≤
      (if (m : ℝ) ≤ 2 * (B : ℝ) / q then (2 : ℝ) / q else 0) +
      (if m ∈ capScales capPrimes8 capVal8 ⌊(1 - 2 / (q : ℝ)) * B⌋₊
       then (0 : ℝ) else 1 / q) := by
  let S := capScales capPrimes8 capVal8 B
  let c := (capVal8 : ℝ)
  let w := (Nat.totient m : ℝ) / B
  let d := discount S c q m
  let T := ⌊(1 - 2 / (q : ℝ)) * B⌋₊
  have hprime : ∀ p ∈ capPrimes8, p.Prime := by decide
  have hc : 0 < c := by norm_num [c, capVal8]
  have hBR : 0 < (B : ℝ) := by exact_mod_cast hB
  have hqR : 64 ≤ (q : ℝ) := by exact_mod_cast hq
  have hq0 : 0 < (q : ℝ) := by linarith
  have htwo : 0 ≤ (2 : ℝ) / q := by positivity
  have hone : 0 ≤ (1 : ℝ) / q := by positivity
  have htail : 0 ≤ (if m ∈ capScales capPrimes8 capVal8 T then (0 : ℝ) else 1 / q) :=
    ite_nonneg le_rfl hone
  by_cases hsmall : (m : ℝ) ≤ 2 * (B : ℝ) / q
  · rw [ite_eq_left hsmall]
    refine le_trans ?_ (le_add_of_nonneg_right htail)
    refine max_le ?_ htwo
    have hd : 0 ≤ d := mul_nonneg (div_nonneg hc.le hq0.le) (le_max_right _ _)
    have hphi : (Nat.totient m : ℝ) ≤ m := by exact_mod_cast Nat.totient_le m
    refine (sub_le_self w hd).trans ((div_le_iff₀ hBR).mpr ?_)
    refine hphi.trans (hsmall.trans (le_of_eq ?_))
    ring
  rw [ite_eq_right hsmall, zero_add]
  by_cases hpos : d < w
  · have ht := supportSize_le_two_of_loss hB hq hm (not_le.mp hsmall) hpos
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
      _ ≤ (1 : ℝ) / q := div_le_div_of_nonneg_right (by norm_num [c, capVal8]) hq0.le
  · rw [max_eq_right (sub_nonpos.mpr (not_lt.mp hpos))]
    exact htail

end OddZetaCount.RankAllocation
