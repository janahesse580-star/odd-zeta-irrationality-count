import OddZetaCount.MainCountingTheorem

/-!
# Transfer from integer scale counts to the fixed-span asymptotic bound

The finite assertion below uses a natural cutoff and rounded quotient
dimension. Its transfer to the normalized count is insensitive to either
rounding. A slightly larger feasible β absorbs the vanishing error.
-/

noncomputable section
set_option autoImplicit false
namespace OddZetaCount.FixedSpan

open Filter Topology Real

def size (k : ℕ) : ℝ :=
  ((2 * k + 3 : ℕ) : ℝ) ^ ((2 : ℝ) / 3) /
    (Real.log ((2 * k + 3 : ℕ) : ℝ)) ^ ((1 : ℝ) / 3)

def cutoff (β : ℝ) (k : ℕ) : ℕ := ⌊β * size k⌋₊

lemma size_pos (k : ℕ) : 0 < size k := by
  have h : (1 : ℝ) < ((2 * k + 3 : ℕ) : ℝ) := by exact_mod_cast (show 1 < 2*k+3 by omega)
  have hl := Real.log_pos h
  unfold size
  positivity

theorem size_tendsto : Tendsto size atTop atTop := by
  have hs : Tendsto (fun k : ℕ => ((2 * k + 3 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp
      (Filter.tendsto_atTop_atTop.mpr (fun N => ⟨N, fun k hk => by omega⟩))
  have hr := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp hs
  refine tendsto_atTop_mono (fun k => ?_) hr
  change ((2*k+3 : ℕ) : ℝ) ^ ((1 : ℝ) / 3) ≤ size k
  unfold size
  set s := ((2*k+3 : ℕ) : ℝ)
  have h : 1 < s := by unfold s; exact_mod_cast (show 1 < 2*k+3 by omega)
  have hs' : 0 < s := by linarith
  have hl := Real.log_pos h
  rw [le_div_iff₀ (Real.rpow_pos_of_pos hl _)]
  calc
    _ ≤ s ^ ((1 : ℝ) / 3) * s ^ ((1 : ℝ) / 3) :=
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hl.le (Real.log_le_self hs'.le) (by norm_num)) (by positivity)
    _ = _ := by rw [← Real.rpow_add hs']; norm_num

theorem cutoff_tendsto {β : ℝ} (hβ : 0 < β) : Tendsto (cutoff β) atTop atTop :=
  tendsto_nat_floor_atTop.comp (size_tendsto.const_mul_atTop hβ)

theorem cutoff_ratio {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun k => (cutoff β k : ℝ) / size k) atTop (𝓝 β) := by
  have h := (tendsto_nat_floor_div_atTop.comp (size_tendsto.const_mul_atTop hβ)).mul_const β
  rw [one_mul] at h
  refine h.congr (fun k => ?_)
  change (cutoff β k : ℝ) / (β * size k) * β = _
  field_simp [hβ.ne', (size_pos k).ne']

lemma ratio_eq (k : ℕ) :
    normalizedCountRatio (2*k+3) = (oddZetaIrrationalCount (2*k+3) : ℝ) / size k := by
  unfold normalizedCountRatio size
  rw [div_div_eq_mul_div]

/-- A finite count would follow by excluding a full-rank elimination with
fewer than |S_B| − ⌊γB⌋ irrational indices. The definition retains a
one-unit tolerance for the dimension convention. -/
def FiniteBound (S : ℕ → Finset ℕ) (γ : ℝ) (B k : ℕ) : Prop :=
  (S B).card ≤ oddZetaIrrationalCount (2*k+3) + ⌊γ * (B : ℝ)⌋₊ + 1

def FeasibleBound (S : ℕ → Finset ℕ) (γ V : ℝ) : Prop :=
  ∀ r β : ℝ, 0 < r → r < 1 → 0 < β → (2 * V / 3) * β ^ 3 < fixedSpanF r →
    ∀ᶠ k : ℕ in atTop, FiniteBound S γ (cutoff β k) k

theorem count_limit {S : ℕ → Finset ℕ} {K γ β : ℝ}
    (hS : Tendsto (fun B : ℕ => ((S B).card : ℝ) / (B : ℝ)) atTop (𝓝 K))
    (hβ : 0 < β) :
    Tendsto (fun k : ℕ =>
      (((S (cutoff β k)).card : ℝ) - γ * (cutoff β k : ℝ) - 1) / size k)
      atTop (𝓝 ((K - γ) * β)) := by
  have ha := ((hS.comp (cutoff_tendsto hβ)).sub_const γ).mul (cutoff_ratio hβ)
  have hzero : Tendsto (fun k : ℕ => (1 : ℝ) / size k) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop size_tendsto
  have hb := ha.sub hzero
  rw [sub_zero] at hb
  refine hb.congr' ?_
  filter_upwards [(cutoff_tendsto hβ).eventually (eventually_gt_atTop 0)] with k hk
  have hp : (0 : ℝ) < cutoff β k := by exact_mod_cast hk
  simp only [Function.comp_apply]
  field_simp [hp.ne', (size_pos k).ne']

theorem feasibleBound_implies_step {S : ℕ → Finset ℕ} {K γ V : ℝ}
    (hS : Tendsto (fun B : ℕ => ((S B).card : ℝ) / (B : ℝ)) atTop (𝓝 K))
    (hγ : 0 ≤ γ) (hK : 0 < K - γ) (h : FeasibleBound S γ V)
    (r β : ℝ) (hr : 0 < r) (hr' : r < 1) (hβ : 0 < β)
    (hF : (2 * V / 3) * β ^ 3 < fixedSpanF r) :
    ∀ᶠ k : ℕ in atTop, (K - γ) * β ≤ normalizedCountRatio (2 * k + 3) := by
  have hc : Continuous (fun b : ℝ => (2 * V / 3) * b ^ 3) := by fun_prop
  have he : ∀ᶠ b : ℝ in 𝓝[>] β, (2 * V / 3) * b ^ 3 < fixedSpanF r :=
    (hc.continuousWithinAt (x := β) (s := Set.Ioi β)).eventually (gt_mem_nhds hF)
  obtain ⟨b, hb, hFb⟩ := (eventually_mem_nhdsWithin.and he).exists
  have hlt : β < b := hb
  have hb0 := hβ.trans hlt
  have ht := (count_limit (γ := γ) hS hb0).eventually_const_lt (mul_lt_mul_of_pos_left hlt hK)
  filter_upwards [ht, h r b hr hr' hb0 hFb] with k hk hk'
  rw [ratio_eq]
  refine hk.le.trans (div_le_div_of_nonneg_right ?_ (size_pos k).le)
  unfold FiniteBound at hk'
  have hfloor := Nat.floor_le (mul_nonneg hγ (Nat.cast_nonneg (cutoff b k) (α := ℝ)))
  have hcast : ((S (cutoff b k)).card : ℝ) ≤
      (oddZetaIrrationalCount (2*k+3) : ℝ) + (⌊γ * (cutoff b k : ℝ)⌋₊ : ℝ) + 1 := by
    exact_mod_cast hk'
  linarith

end OddZetaCount.FixedSpan
