import OddZetaCount.ShiftedIntegral

/-!
# Lower sums for the prescribed-pole gain

Moving the integration points slightly to the right handles all grid
endpoints at once. The displacement can be chosen independently of n.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
namespace OddZetaCount.FixedSpan
open Real Finset MeasureTheory

theorem integral_le_cells {f : ℝ → ℝ} (hf : Continuous f) {d : ℝ} (hd : 0 < d)
    (H : ℕ) (g : ℕ → ℝ)
    (h : ∀ j < H, ∀ x ∈ Set.Icc ((j:ℝ)*d) (((j:ℝ)+1)*d), f x ≤ g j) :
    (∫ x in (0:ℝ)..(H:ℝ)*d, f x) ≤ d * ∑ j ∈ range H, g j := by
  induction H with
  | zero => simp
  | succ j ih =>
    have ha : (j:ℝ)*d ≤ ((j:ℝ)+1)*d := by linarith
    have hb : (∫ x in (j:ℝ)*d..((j:ℝ)+1)*d, f x) ≤
        ∫ _ in (j:ℝ)*d..((j:ℝ)+1)*d, g j :=
      intervalIntegral.integral_mono_on ha (hf.intervalIntegrable _ _)
        intervalIntegrable_const (h j (Nat.lt_succ_self _))
    rw [intervalIntegral.integral_const, smul_eq_mul,
      show ((j:ℝ)+1)*d-j*d = d by ring] at hb
    rw [Nat.cast_succ, sum_range_succ, mul_add]
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable (0:ℝ) ((j:ℝ)*d)) (hf.intervalIntegrable _ _)]
    exact add_le_add (ih (fun i hi => h i (by omega))) hb

theorem log_grid_lower {d r t : ℝ} {H : ℕ} (hd : 0 < d) (hr : 0 ≤ r)
    (hr1 : r < 1) (hsize : (H:ℝ)*d = r) (ht : 0 ≤ t) (ht1 : t < 1)
    (z : ℕ → ℝ) (hz : ∀ j < H, 0 ≤ z j ∧ z j ≤ (j:ℝ)*d + (1-r)*t) :
    shiftK r t ≤ d^2 * ∑ j ∈ range H, ∑ k ∈ range H,
      log (semicircleU (z j) + semicircleU (z k)) := by
  let clip := fun x : ℝ => min r (max 0 x)
  let y := fun x : ℝ => clip x + (1 - clip x)*t
  let U := fun x => semicircleU (y x)
  have hy (x : ℝ) : 0 ≤ y x ∧ y x < 1 := by
    have h₁ : 0 ≤ clip x := le_min hr (le_max_left _ _)
    have h₂ : clip x < 1 := lt_of_le_of_lt (min_le_left ..) hr1
    unfold y
    exact ⟨add_nonneg h₁ (mul_nonneg (sub_nonneg.mpr h₂.le) ht),
      by linarith only [mul_pos (sub_pos.mpr h₂) (sub_pos.mpr ht1)]⟩
  have hu (x : ℝ) : 0 < U x := by
    have h := hy x
    apply Real.sqrt_pos.mpr
    nlinarith [mul_pos (sub_pos.mpr h.2) (show 0 < 1+y x by linarith [h.1])]
  have hU : Continuous U :=
    continuous_semicircleU.comp (by unfold y clip; fun_prop)
  let F := fun x y => log (U x + U y)
  have hF : Continuous F.uncurry := by
    unfold Function.uncurry F
    exact ((hU.comp (by fun_prop)).add (hU.comp (by fun_prop))).log
      (fun _ => (add_pos (hu _) (hu _)).ne')
  let G := fun x => ∫ v in (0:ℝ)..r, F x v
  have hG : Continuous G := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) (f:=F) hF 0 r
  have hut {x : ℝ} (hx : x ∈ Set.uIcc (0:ℝ) r) :
      U x = semicircleU (x + (1-x)*t) := by
    rw [Set.uIcc_of_le hr] at hx
    simp only [U, y, clip, max_eq_right hx.1, min_eq_right hx.2]
  have he : shiftK r t = ∫ x in (0:ℝ)..r, G x := by
    apply intervalIntegral.integral_congr
    intro x hx
    apply intervalIntegral.integral_congr
    intro v hv
    simp only [G, F, hut hx, hut hv]
  have point (j : ℕ) (hj : j < H) (x : ℝ)
      (hx : x ∈ Set.Icc ((j:ℝ)*d) (((j:ℝ)+1)*d)) : U x ≤ semicircleU (z j) := by
    have hlow : 0 ≤ x := (mul_nonneg (Nat.cast_nonneg _) hd.le).trans hx.1
    have hhigh : x ≤ r := hx.2.trans ((mul_le_mul_of_nonneg_right
      (show (j:ℝ)+1 ≤ H by exact_mod_cast hj) hd.le).trans_eq hsize)
    have hzy : z j ≤ y x := by
      simp only [y, clip, max_eq_right hlow, min_eq_right hhigh]
      linarith only [(hz j hj).2, hx.1, mul_le_mul_of_nonneg_right hhigh ht]
    exact Real.sqrt_le_sqrt (sub_le_sub_left (pow_le_pow_left₀ (hz j hj).1 hzy 2) _)
  rw [he, ← hsize, pow_two, mul_assoc, mul_sum]
  apply integral_le_cells hG hd
  intro j hj x hx
  unfold G
  rw [← hsize]
  apply integral_le_cells (f:=F x) (by
    exact hF.comp (show Continuous (fun y => (x,y)) by fun_prop)) hd
  intro k hk v hv
  exact log_le_log (add_pos (hu x) (hu v)) (add_le_add (point j hj x hx) (point k hk v hv))

end OddZetaCount.FixedSpan
