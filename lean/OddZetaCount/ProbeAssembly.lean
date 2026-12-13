import OddZetaCount.HeightKernel
import OddZetaCount.DegreeChoice
import OddZetaCount.ScaleChoice
import OddZetaCount.LossGrid
import OddZetaCount.RowSize
import OddZetaCount.ExtraCost

/-!
# Actual probes, with all three exponent estimates

Fix the ratio and its two integer spans before choosing the order k.
For each padded exceptional set choose the quotient columns and
clearing factor once. The height, row and defect bounds then hold
simultaneously at every sufficiently large even mesh denominator n.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace OddZetaCount.Round50
open FixedSpan Filter Real Matrix

private lemma large_even {P : ℕ → Prop} (h : ∀ᶠ n : ℕ in atTop, P n) :
    ∃ n, Even n ∧ P n := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  exact ⟨N+N, ⟨N, rfl⟩, hN _ (by omega)⟩

/-- The estimates have the normalization (s n τ)². Only an actual
cover, with no prescribed numerator or matrix data, is needed. -/
theorem actual_probes {r β ε : ℝ} {a τ : ℕ}
    (hr : 0 < r) (hr' : r < 1) (hβ : 0 < β) (he : 0 < ε)
    (ha : 0 < a) (hat : a < τ) (ht' : shiftParam τ r ≤ 1/2)
    (hratio : ∀ n : ℕ, 0 < n → ((a*n : ℕ):ℝ)*((τ:ℝ)*n)⁻¹ = r) :
    ∀ᶠ k : ℕ in atTop, let B := cutoff β k;
      ∀ idx : Fin (removed B) → ℕ, Covers k B idx →
        ∃ w : Probe, Function.Injective w.T.mulVec ∧
          w.estimates (spanCost variance β τ) (gridGain r τ 0 - 5/(τ:ℝ)) ε := by
  have ht := ha.trans hat
  have ht1 : (1:ℝ) ≤ τ := by exact_mod_cast ht
  have hv : 0 < poleFloor r := (uniform_pole hr.le hr' (le_refl 0) (by linarith)).1
  have hv' : poleFloor r ≤ 1 := by
    unfold poleFloor semicircleU
    exact (Real.sqrt_le_sqrt (sub_le_self _ (sq_nonneg _))).trans (by simp)
  let g := windowGrowth τ (poleFloor r)
  have hheight := eventual_height_kernel (S := scales) (u := dim)
    (γ := (gammaVal8:ℝ)) (by norm_num [gammaVal8])
    totient_sum_tendsto8 totient_sq_sum_tendsto8 eightPrime_scale_parameters.dim_ratio hβ ht he
  filter_upwards [hheight, scale_choice hβ a τ (defectRate τ g) he,
    (cutoff_tendsto hβ).eventually loss_unconditional] with k hh hsel hprice
  intro B idx hc
  let s := 2*k+3
  let Z := ∑ b ∈ scales B, b.totient
  have hs3 : 3 ≤ s := by unfold s; omega
  have hs : 0 < s := by omega
  have hodd : Odd s := ⟨k+1, by unfold s; omega⟩
  obtain ⟨hu,huc,hub,hua,hb,hz,hg⟩ := hsel
  have hB : ∀ b ∈ scales B, 2 ≤ b := fun b hb => (scales_range B b hb).1
  have hl : LossBound B 0 idx := hprice idx hc.1 (fun i =>
    lt_of_lt_of_le (by decide : 0 < 3) (mem_oddIndicesUpTo.mp (hc.2.1 i)).1)
  have hdim : removed B + dim B ≤ (scales B).card := (Nat.sub_add_cancel huc).le
  obtain ⟨V,hV⟩ := exists_quotientColumns (scales B) idx hdim
  obtain ⟨C,hC,hVC⟩ := quotientColumn_bound (scales B) V
  obtain ⟨A,hA,hprobe⟩ := kernel_exists_probe s hodd hs3 idx hc.image
  have h₁ := hh (scales_range B) (scales_closed B) V
  have h₂ := kernel_rows_eventually (scales B) (dim B) hs hA (zero_le_one.trans hC)
    ht1 hr.le hr' ht' he
  have h₃ := kernel_extra_eventually hs ht he hg
  obtain ⟨n,hn,hn0,hnB,hnZ,hK,hR,hX⟩ := large_even
    ((eventually_gt_atTop 0).and ((eventually_ge_atTop B).and
      ((eventually_ge_atTop (4*s+3*Z)).and (h₁.and (h₂.and h₃)))))
  obtain ⟨hp,D,hF,hD,hM,hdeg,hquot,hsmall,hwindow,hdefect⟩ :=
    degree_choice hs3 hn0 hn hu hub ha hat.le hua hb hz
  let e : Fin (dim B*(D+1)) ≃ Fin (dim B) × Fin (D+1) := finProdFinEquiv.symm
  obtain ⟨m,K,hmin,hᵢ,hroot,hgram,hvol⟩ := hK hn D hF hD hM e
  have hH : a*n < τ*n := Nat.mul_lt_mul_of_pos_right hat hn0
  have hw := loss_grid hc hl hu huc hB (hnB.trans (Nat.le_mul_of_pos_left n ha))
    hnZ hz hp hwindow
  have hu' := fun j hj => (grid_floor hn0 hs (zero_lt_one.trans_le ht1) hr.le hr' ht'
    (hratio n hn0) (i := j) hj).2
  obtain ⟨_, w, hi, hwp, hwm, hwH, hwL, hwR⟩ := hprobe hB (scales_closed B)
    hn hn0 hH hdeg hquot hw e hV hC hVC K hᵢ hroot hgram hvol hv hv' hu'
  refine ⟨w, hi, ((s:ℝ)*n*τ)^2, by positivity, hwH.le, ?_, ?_⟩
  · apply hX w
    · rw [hwp]; positivity
    · rw [hwp]; exact (Nat.mul_le_mul_right s hH.le).trans_eq (by ring)
    · rw [hwp,hwm]; exact hdefect m hmin
    · rw [hwp]; exact hwL
  · rw [hwR]
    exact hR D (a*n) hsmall (hratio n hn0)

end OddZetaCount.Round50
