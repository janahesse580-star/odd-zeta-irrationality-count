import OddZetaCount.MainCountingTheorem

/-!
# Rounded dimensions and the fixed-span scale parameters

The dimension is rounded before subtraction from the number of scales.
The finite variance uses exactly the same positive integer dimension.
All limits are taken in the scale cutoff B.
-/

noncomputable section
set_option autoImplicit false

namespace OddZetaCount.FixedSpan

open Filter Topology

/-- Dimension kept after elimination. -/
def retained (γ : ℝ) (B : ℕ) : ℕ := ⌊γ * (B : ℝ)⌋₊

theorem retained_div_tendsto {γ : ℝ} (hγ : 0 < γ) :
    Tendsto (fun B : ℕ => (retained γ B : ℝ) / (B : ℝ)) atTop (𝓝 γ) := by
  have hb : Tendsto (fun B : ℕ => (B : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h := (tendsto_nat_floor_div_atTop.comp (hb.const_mul_atTop hγ)).mul_const γ
  rw [one_mul] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with B hB
  change (retained γ B : ℝ) / (γ * (B : ℝ)) * γ = _
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  field_simp

/-- The dimension, rank, average weight and variance used in the
fixed-span argument, for a general sequence of scale families. -/
structure ScaleParameters (S : ℕ → Finset ℕ) (γ c K Z W : ℝ) : Prop where
  dim_ratio :
    Tendsto (fun B : ℕ => (retained γ B : ℝ) / (B : ℝ)) atTop (𝓝 γ)
  eventually_feasible :
    ∀ᶠ B : ℕ in atTop, 0 < retained γ B ∧ retained γ B ≤ (S B).card ∧
      c ≤ (∑ m ∈ S B, (Nat.totient m : ℝ)) / ((B : ℝ) * (retained γ B : ℝ))
  rank_ratio :
    Tendsto (fun B : ℕ => (((S B).card - retained γ B : ℕ) : ℝ) / (B : ℝ))
      atTop (𝓝 (K - γ))
  variance_ratio :
    Tendsto (fun B : ℕ =>
      ((∑ m ∈ S B, (Nat.totient m : ℝ)) ^ 2 / (retained γ B : ℝ) -
        ∑ m ∈ S B, (Nat.totient m : ℝ) ^ 2) / (B : ℝ) ^ 3)
      atTop (𝓝 (Z ^ 2 / γ - W))
  average_ratio :
    Tendsto (fun B : ℕ =>
      (∑ m ∈ S B, (Nat.totient m : ℝ)) / ((B : ℝ) * (retained γ B : ℝ)))
      atTop (𝓝 (Z / γ))

/-- Convergence of the count and the first two totient moments suffices
for the rounded dimension, rank, and variance conclusions. -/
theorem scaleParameters_of_moments {S : ℕ → Finset ℕ} {γ c K Z W : ℝ}
    (hcard : Tendsto (fun B : ℕ => ((S B).card : ℝ) / (B : ℝ)) atTop (𝓝 K))
    (hsum : Tendsto (fun B : ℕ =>
      (∑ m ∈ S B, (Nat.totient m : ℝ)) / (B : ℝ) ^ 2) atTop (𝓝 Z))
    (hsq : Tendsto (fun B : ℕ =>
      (∑ m ∈ S B, (Nat.totient m : ℝ) ^ 2) / (B : ℝ) ^ 3) atTop (𝓝 W))
    (hγ : 0 < γ) (hγK : γ < K) (hc : c * γ < Z) :
    ScaleParameters S γ c K Z W := by
  have hdim := retained_div_tendsto hγ
  have hgap := hcard.sub hdim
  have hnat : ∀ᶠ B : ℕ in atTop, 0 < retained γ B ∧ retained γ B ≤ (S B).card := by
    filter_upwards [eventually_gt_atTop (0 : ℕ), hdim.eventually_const_lt hγ,
      hgap.eventually_const_lt (sub_pos.mpr hγK)] with B hB hu hdiff
    have hB' : (0 : ℝ) < B := by exact_mod_cast hB
    rw [lt_div_iff₀ hB', zero_mul] at hu
    rw [← sub_div, lt_div_iff₀ hB', zero_mul] at hdiff
    exact ⟨by exact_mod_cast hu, by exact_mod_cast (sub_pos.mp hdiff).le⟩
  have havg : Tendsto (fun B : ℕ =>
      (∑ m ∈ S B, (Nat.totient m : ℝ)) / ((B : ℝ) * (retained γ B : ℝ)))
      atTop (𝓝 (Z / γ)) := by
    refine (hsum.div hdim hγ.ne').congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ), hnat] with B hB hu
    have hB' : (0 : ℝ) < B := by exact_mod_cast hB
    have hu' : (0 : ℝ) < retained γ B := by exact_mod_cast hu.1
    simp only [Pi.div_apply]
    field_simp
  refine ⟨hdim, ?_, ?_, ?_, havg⟩
  · filter_upwards [hnat, havg.eventually_const_lt ((lt_div_iff₀ hγ).mpr hc)] with B hu h
    exact ⟨hu.1, hu.2, h.le⟩
  · refine hgap.congr' ?_
    filter_upwards [hnat] with B hu
    rw [Nat.cast_sub hu.2, sub_div]
  · refine (((hsum.pow 2).div hdim hγ.ne').sub hsq).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ), hnat] with B hB hu
    have hB' : (0 : ℝ) < B := by exact_mod_cast hB
    have hu' : (0 : ℝ) < retained γ B := by exact_mod_cast hu.1
    simp only [Pi.div_apply]
    rw [sub_div]
    congr 1
    field_simp

end OddZetaCount.FixedSpan
