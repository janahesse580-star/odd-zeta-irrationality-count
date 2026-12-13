import OddZetaCount.FullGridTransfer

/-!
# Transfer at the strict π²/8 threshold

Choose β strictly inside the limiting interval and use the remaining
slack to absorb the floor and the one-unit dimension tolerance.
-/

noncomputable section
set_option autoImplicit false
namespace OddZetaCount.Round50
open Filter FixedSpan

theorem counting_of_pi_budget
    (h : ∀ β : ℝ, 0 < β → (2 * variance / 3) * β^3 < Real.pi^2 / 8 →
      ∀ᶠ k : ℕ in atTop, FiniteBound scales (gammaVal8 : ℝ) (cutoff β k) k) :
    MainCountingStatement (1730833924012 / 1000000000000 : ℝ) := by
  let c : ℝ := 1730833924012 / 1000000000000
  let g : ℝ := K8 - (gammaVal8 : ℝ)
  let b : ℝ := (3 * Real.pi^2 / (16 * variance)) ^ ((1 : ℝ)/3)
  have hV : 0 < variance := sub_pos.mpr W8Actual_lt
  have hg : 0 < g := by
    have hk : (707880018184071691740 / 1000000000000000000000 : ℝ) ≤ K8 := by
      unfold K8
      simpa using (Rat.cast_le (K := ℝ)).mpr cap8_rawMoment_bounds.1
    unfold g
    norm_num [gammaVal8]
    linarith
  have hc : 0 < c := by unfold c; norm_num
  have hγ : 0 ≤ (gammaVal8 : ℝ) := by norm_num [gammaVal8]
  have hgap : c < g*b := actual_constant_gt
  have hlt : c/g < b := (div_lt_iff₀ hg).mpr (by rwa [mul_comm])
  obtain ⟨β, hβl, hβr⟩ := exists_between hlt
  have hβ : 0 < β := (div_pos hc hg).trans hβl
  have hb : b^3 = 3 * Real.pi^2 / (16 * variance) := by
    unfold b
    rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul
      (div_nonneg (mul_nonneg (by norm_num) (sq_nonneg Real.pi)) (by positivity)),
      show ((1 : ℝ)/3) * (3 : ℕ) = 1 by norm_num, Real.rpow_one]
  have hβ3 := pow_lt_pow_left₀ hβr hβ.le (by norm_num : 3 ≠ 0)
  rw [hb, lt_div_iff₀ (by positivity)] at hβ3
  have hp : (2 * variance / 3) * β^3 < Real.pi^2 / 8 := by linarith only [hβ3]
  have hcb : c < g*β := by rw [mul_comm]; exact (div_lt_iff₀ hg).mp hβl
  obtain ⟨c', hcc, hc'⟩ := exists_between hcb
  have hlim := (count_limit (γ := (gammaVal8 : ℝ)) (S := scales)
    capScales8_card_div_tendsto hβ).eventually_const_lt hc'
  refine ⟨c', hcc, ?_⟩
  filter_upwards [hlim, h β hβ hp] with k hk hcount
  rw [ratio_eq]
  refine hk.le.trans (div_le_div_of_nonneg_right ?_ (size_pos k).le)
  have hfloor := Nat.floor_le (mul_nonneg hγ (Nat.cast_nonneg (cutoff β k) (α := ℝ)))
  unfold FiniteBound at hcount
  have hcast : ((scales (cutoff β k)).card : ℝ) ≤
      (oddZetaIrrationalCount (2*k+3) : ℝ) +
        (⌊(gammaVal8 : ℝ) * (cutoff β k : ℝ)⌋₊ : ℝ) + 1 := by exact_mod_cast hcount
  linarith only [hcast, hfloor]

theorem counting_le_of_pi_budget
    (h : ∀ β : ℝ, 0 < β → (2 * variance / 3) * β^3 < Real.pi^2 / 8 →
      ∀ᶠ k : ℕ in atTop, FiniteBound scales (gammaVal8 : ℝ) (cutoff β k) k) :
    ∀ c ≤ (1730833924012 / 1000000000000 : ℝ), MainCountingStatement c := by
  obtain ⟨c', hlt, he⟩ := counting_of_pi_budget h
  exact fun _ hc => ⟨c', hc.trans_lt hlt, he⟩

end OddZetaCount.Round50

#print axioms OddZetaCount.Round50.counting_of_pi_budget
#print axioms OddZetaCount.Round50.counting_le_of_pi_budget
