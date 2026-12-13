import OddZetaCount.CutoffLimits
import OddZetaCount.AllPrices

/-!
# Simultaneous arithmetic conditions at the rounded cutoff

The retained fraction exceeds one quarter. Together with the elementary
bound φ(b) ≤ b this controls the total degree on the selected scales.
-/

noncomputable section
set_option autoImplicit false
namespace OddZetaCount.Round50
open FixedSpan Filter Finset

theorem scales_range (B : ℕ) : ∀ b ∈ scales B, 2 ≤ b ∧ b ≤ B :=
  fun _ hb => mem_Icc.mp (mem_filter.mp hb).1

theorem scales_closed (B : ℕ) :
    ∀ b ∈ scales B, ∀ d, 2 ≤ d → d ∣ b → d ∈ scales B :=
  fun _ hb _ hd hdb => capScales_divisor_closed (P := capPrimes8) (by decide) hb hdb hd

theorem scale_quarter : ∀ᶠ B : ℕ in atTop, B ≤ 4 * dim B := by
  have hγ : (1/4 : ℝ) < (gammaVal8 : ℝ) := by norm_num [gammaVal8]
  filter_upwards [eventually_gt_atTop (0:ℕ),
    eightPrime_scale_parameters.dim_ratio.eventually_const_lt hγ] with B hB he
  change (1/4 : ℝ) < (dim B:ℝ) / B at he
  rw [lt_div_iff₀ (by positivity : 0 < (B:ℝ))] at he
  exact_mod_cast (show (B:ℝ) ≤ 4*(dim B:ℝ) by linarith)

theorem scale_totient_le {B : ℕ} (h : B ≤ 4 * dim B) :
    (∑ b ∈ scales B, b.totient) ≤ 4 * dim B * B := by
  calc
    _ ≤ ∑ _b ∈ scales B, B := sum_le_sum fun b hb =>
      (Nat.totient_le b).trans (scales_range B b hb).2
    _ = (scales B).card * B := by rw [sum_const, smul_eq_mul]
    _ ≤ _ := Nat.mul_le_mul_right B ((capScales_card_le _ _ B).trans h)

theorem scale_choice {β : ℝ} (hβ : 0 < β) (a τ : ℕ) (g : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ k : ℕ in atTop,
      let B := cutoff β k
      let s := 2*k+3
      0 < dim B ∧ dim B ≤ (scales B).card ∧ dim B ≤ B ∧ 8*a ≤ dim B ∧
      16*B*(1+2*τ) ≤ s ∧ (∑ b ∈ scales B, b.totient) ≤ 4*dim B*B ∧
      g * (B:ℝ) ≤ (s:ℝ)*(ε/2) := by
  have hb := cutoff_tendsto hβ
  have hsmall := (cutoff_div_order hβ).const_mul (16*(1+2*(τ:ℝ)))
  have hcost := (cutoff_div_order hβ).const_mul g
  rw [mul_zero] at hsmall hcost
  filter_upwards [hb.eventually eightPrime_scale_parameters.eventually_feasible,
    hb.eventually scale_quarter, hb.eventually (eventually_ge_atTop (32*a)),
    hsmall.eventually_lt_const zero_lt_one,
    hcost.eventually_lt_const (half_pos he)] with k hfeas hquarter ha hdim hg
  obtain ⟨hpos,hcard,_⟩ := hfeas
  have hs : 0 < ((2*k+3 : ℕ) : ℝ) := by positivity
  rw [← mul_div_assoc, div_lt_iff₀ hs, one_mul] at hdim
  rw [← mul_div_assoc, div_lt_iff₀ hs, mul_comm (ε/2)] at hg
  refine ⟨hpos, hcard, hcard.trans (capScales_card_le _ _ _), ?_, ?_,
    scale_totient_le hquarter, hg.le⟩
  · omega
  · rw [mul_right_comm] at hdim
    exact_mod_cast hdim.le

end OddZetaCount.Round50

#print axioms OddZetaCount.Round50.scale_choice
