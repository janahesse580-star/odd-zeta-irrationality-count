import OddZetaCount.ScaleTransfer

/-!
# Limits for the rounded odd-weight cutoff

The exact cube of size k is s²/log s with s=2k+3. After taking logs
the only nonconstant terms are log(B/size)/log s and log log s/log s.
These estimates give the main term and three smaller error ratios.
-/

noncomputable section
set_option autoImplicit false
namespace OddZetaCount.FixedSpan
open Filter Topology Real

private lemma oddOrder_gt_one (k : ℕ) : 1 < ((2*k+3:ℕ):ℝ) := by
  exact_mod_cast (show 1 < 2*k+3 by omega)

private lemma oddOrder_log :
    Tendsto (fun k : ℕ => log ((2*k+3:ℕ):ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp
    (Filter.tendsto_atTop_atTop.mpr (fun N => ⟨N, fun k hk => by omega⟩)))

lemma size_cube (k : ℕ) :
    size k ^ 3 = ((2*k+3:ℕ):ℝ)^2 / log ((2*k+3:ℕ):ℝ) := by
  have hs := zero_lt_one.trans (oddOrder_gt_one k)
  have hl := Real.log_pos (oddOrder_gt_one k)
  unfold size
  rw [div_pow, ← Real.rpow_mul_natCast hs.le, ← Real.rpow_mul_natCast hl.le]
  norm_num

lemma size_log (k : ℕ) :
    log (size k) = 2/3 * log ((2*k+3:ℕ):ℝ) - 1/3 * log (log ((2*k+3:ℕ):ℝ)) := by
  have hs := zero_lt_one.trans (oddOrder_gt_one k)
  have hl := Real.log_pos (oddOrder_gt_one k)
  unfold size
  rw [Real.log_div (by positivity) (by positivity), Real.log_rpow hs, Real.log_rpow hl]

theorem cutoff_log_ratio {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun k => log (cutoff β k : ℝ) / log ((2*k+3:ℕ):ℝ)) atTop (𝓝 (2/3)) := by
  have hr := ((cutoff_ratio hβ).log hβ.ne').div_atTop oddOrder_log
  have hl : Tendsto (fun k : ℕ => log (log ((2*k+3:ℕ):ℝ)) / log ((2*k+3:ℕ):ℝ))
      atTop (𝓝 0) := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp oddOrder_log
  have h := (hr.add_const (2/3:ℝ)).sub (hl.const_mul (1/3))
  rw [zero_add, mul_zero, sub_zero] at h
  refine h.congr' ?_
  filter_upwards [(cutoff_tendsto hβ).eventually (eventually_gt_atTop 0)] with k hk
  have hb : (cutoff β k:ℝ) ≠ 0 := by positivity
  have hs := (size_pos k).ne'
  have hs' := (Real.log_pos (oddOrder_gt_one k)).ne'
  rw [Real.log_div hb hs, size_log]
  field_simp
  ring

theorem cutoff_cube_log_order {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun k => (cutoff β k : ℝ)^3 * log ((2*k+3:ℕ):ℝ) / ((2*k+3:ℕ):ℝ)^2)
      atTop (𝓝 (β^3)) := by
  refine ((cutoff_ratio hβ).pow 3).congr fun k => ?_
  rw [div_pow, size_cube, div_div_eq_mul_div]

theorem cutoff_cube_log {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun k => (cutoff β k : ℝ)^3 * log (cutoff β k:ℝ) / ((2*k+3:ℕ):ℝ)^2)
      atTop (𝓝 (2*β^3/3)) := by
  have h := (cutoff_cube_log_order hβ).mul (cutoff_log_ratio hβ)
  rw [show β^3 * (2/3) = 2*β^3/3 by ring] at h
  refine h.congr fun k => ?_
  have hs := zero_lt_one.trans (oddOrder_gt_one k)
  have hl := Real.log_pos (oddOrder_gt_one k)
  field_simp

theorem cutoff_cube_div {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun k => (cutoff β k : ℝ)^3 / ((2*k+3:ℕ):ℝ)^2) atTop (𝓝 0) := by
  refine ((cutoff_cube_log_order hβ).div_atTop oddOrder_log).congr fun k => ?_
  have hs := zero_lt_one.trans (oddOrder_gt_one k)
  have hl := Real.log_pos (oddOrder_gt_one k)
  field_simp

theorem order_div_cutoff_sq {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun k => ((2*k+3:ℕ):ℝ) / (cutoff β k : ℝ)^2) atTop (𝓝 0) := by
  have hupper : Tendsto (fun k : ℕ => exp ((-(1/6):ℝ) * log ((2*k+3:ℕ):ℝ)))
      atTop (𝓝 0) := Real.tendsto_exp_atBot.comp
    (oddOrder_log.const_mul_atTop_of_neg (by norm_num : (-(1/6):ℝ) < 0))
  refine squeeze_zero' (Eventually.of_forall (fun _ => by positivity)) ?_ hupper
  filter_upwards [(cutoff_tendsto hβ).eventually (eventually_gt_atTop 0),
    (cutoff_log_ratio hβ).eventually (lt_mem_nhds (show (7/12:ℝ) < 2/3 by norm_num))]
    with k hk he
  have hb : 0 < (cutoff β k:ℝ) := by positivity
  have hs := zero_lt_one.trans (oddOrder_gt_one k)
  have hl := Real.log_pos (oddOrder_gt_one k)
  have he' : (7/12:ℝ) * log ((2*k+3:ℕ):ℝ) < log (cutoff β k:ℝ) :=
    (lt_div_iff₀ hl).mp he
  rw [← Real.log_le_log_iff (by positivity) (Real.exp_pos _), Real.log_exp,
    Real.log_div hs.ne' (by positivity), Real.log_pow]
  norm_num at he' ⊢
  linarith only [he']

theorem cutoff_div_order {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun k => (cutoff β k : ℝ) / ((2*k+3:ℕ):ℝ)) atTop (𝓝 0) := by
  have h := (cutoff_cube_div hβ).mul (order_div_cutoff_sq hβ)
  rw [zero_mul] at h
  refine h.congr' ?_
  filter_upwards [(cutoff_tendsto hβ).eventually (eventually_gt_atTop 0)] with k hk
  have hs := zero_lt_one.trans (oddOrder_gt_one k)
  have hb : 0 < (cutoff β k:ℝ) := by positivity
  field_simp

end OddZetaCount.FixedSpan
