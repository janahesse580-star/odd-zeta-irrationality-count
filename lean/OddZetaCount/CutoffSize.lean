import OddZetaCount.ScaleTransfer

/-!
# Available odd exponents at the fixed-span cutoff
-/

noncomputable section
set_option autoImplicit false
namespace OddZetaCount.FixedSpan
open Filter Real Finset

theorem eventual_cutoff_le {β : ℝ} (hβ : 0 < β) :
    ∀ᶠ k : ℕ in atTop, cutoff β k ≤ k + 1 := by
  have hs : Tendsto (fun k : ℕ => ((2 * k + 3 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp
      (Filter.tendsto_atTop_atTop.mpr (fun N => ⟨N, fun k hk => by omega⟩))
  have hr := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp hs
  have hl := Real.tendsto_log_atTop.comp hs
  filter_upwards [hr.eventually (eventually_ge_atTop (3 * β)),
      hl.eventually (eventually_ge_atTop 1)] with k hk hlog
  let s : ℝ := ((2*k+3 : ℕ) : ℝ)
  change 3 * β ≤ s ^ ((1 : ℝ) / 3) at hk
  change 1 ≤ log s at hlog
  have hpos : 0 < s := by unfold s; positivity
  have hpow : 1 ≤ (log s) ^ ((1 : ℝ) / 3) :=
    Real.one_le_rpow hlog (by norm_num)
  have hsize : size k ≤ s ^ ((2 : ℝ) / 3) :=
    div_le_self (by positivity) hpow
  have hx : 3 * (β * size k) ≤ s := by
    rw [← mul_assoc]
    refine (mul_le_mul hk hsize (size_pos k).le (by positivity)).trans ?_
    rw [← Real.rpow_add hpos, show (1 : ℝ) / 3 + 2 / 3 = 1 by norm_num, Real.rpow_one]
  have hsle : s ≤ 3 * ((k : ℝ) + 1) := by
    unfold s
    push_cast
    linarith
  have hcast : (cutoff β k : ℝ) ≤ (k : ℝ) + 1 := by
    have hfloor : (cutoff β k : ℝ) ≤ β * size k :=
      Nat.floor_le (mul_pos hβ (size_pos k)).le
    linarith
  exact_mod_cast hcast

theorem capScales_card_le (ps : List ℕ) (c : ℚ) (B : ℕ) :
    (capScales ps c B).card ≤ B := by
  have hs : capScales ps c B ⊆ Finset.Icc 1 B := by
    intro m hm
    have h := Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1
    exact Finset.mem_Icc.mpr ⟨by omega, h.2⟩
  have h := Finset.card_le_card hs
  rw [Nat.card_Icc] at h
  omega

end OddZetaCount.FixedSpan
