import OddZetaCount.LimitGain

/-!
# Integer choices for both spans

The ratios j/(j+1) approach one from below. Scaling both integers by
the same large factor preserves their ratio exactly for every mesh.
-/

noncomputable section
set_option autoImplicit false
namespace OddZetaCount.FixedSpan
open Real Filter Topology

lemma ratio_limit :
    Tendsto (fun j : ℕ => (j:ℝ)/(j+1)) atTop (𝓝[<] (1:ℝ)) := by
  have ht : Tendsto (fun j : ℕ => (j:ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono (fun j => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have h : Tendsto (fun j : ℕ => ((j:ℝ)+1)⁻¹) atTop (𝓝 0) := ht.inv_tendsto_atTop
  rw [tendsto_nhdsWithin_iff]
  constructor
  · have h' := h.const_sub 1
    rw [sub_zero] at h'
    refine h'.congr (fun j => ?_)
    have : (0:ℝ) < j+1 := by positivity
    field_simp
    <;> ring
  · exact Eventually.of_forall (fun j =>
      show (j:ℝ)/(j+1) < 1 from (div_lt_iff₀ (by positivity : (0:ℝ) < j+1)).mpr (by linarith))

theorem integer_span {V β : ℝ} (h : (2 * V / 3) * β ^ 3 < π^2 / 8) :
    ∃ a t : ℕ, 0 < a ∧ a < t ∧ ∃ r : ℝ, 0 < r ∧ r < 1 ∧
      (∀ n : ℕ, 0 < n → ((a*n : ℕ):ℝ)*((t:ℝ)*n)⁻¹ = r) ∧
      shiftParam t r ≤ 1/2 ∧ ∃ ε : ℝ, 0 < ε ∧
      spanCost V β t + 3*ε < gridGain r t 0 - 5/(t:ℝ) := by
  have hh := (fixedSpanF_tendsto_pi_sq_div_eight.comp ratio_limit).eventually_const_lt h
  obtain ⟨j, hj, hF⟩ := ((eventually_gt_atTop (0:ℕ)).and hh).exists
  let r := (j:ℝ)/(j+1)
  have hr : 0 < r := by unfold r; positivity
  have hr' : r < 1 := (div_lt_iff₀ (by positivity : (0:ℝ) < j+1)).mpr (by linarith)
  have ht : Tendsto (fun i : ℕ => (j+1)*i) atTop atTop :=
    tendsto_atTop_mono (fun i => Nat.le_mul_of_pos_left i (Nat.succ_pos j)) tendsto_id
  obtain ⟨i, hi, hshift, hgap⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (ht.eventually (gridGain_gap hr hr' (V := V) (β := β) hF))).exists
  refine ⟨j*i, (j+1)*i, by positivity, Nat.mul_lt_mul_of_pos_right (by omega) hi,
    r, hr, hr', ?_, hshift, ?_⟩
  · intro n hn
    unfold r
    push_cast
    field_simp
  · let t : ℝ := ↑((j+1)*i : ℕ)
    change spanCost V β t + 5/t < gridGain r t 0 at hgap
    exact ⟨(gridGain r t 0 - 5/t - spanCost V β t)/4, by linarith, by
      change spanCost V β t + 3*_ < gridGain r t 0 - 5/t
      linarith⟩

end OddZetaCount.FixedSpan
