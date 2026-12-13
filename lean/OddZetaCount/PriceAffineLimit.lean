import OddZetaCount.PriceEulerLimit
import OddZetaCount.AffineTree

/-!
# Euler-weighted averages of the affine price trees

Write a scale as d*n for a fixed multiplier d. A single prefix of
the n-sum then has endpoint t/d, while the line is evaluated at d*n/B.
The resulting density includes the Jacobian 1/d. Prefix differences
respect the tree convention of intervals open at the left endpoint.
-/

noncomputable section
set_option autoImplicit false

namespace OddZetaCount.PriceCubic

open Filter Round50 Finset

def scaledFiber (P M : Finset ℕ) (d : ℕ) (t : ℚ) (B : ℕ) :=
  maskFiber P M ((t : ℝ) / d) B

def pricePrefix (P M : Finset ℕ) (d : ℕ) (f : ℝ → ℝ) (t : ℚ) (B : ℕ) : ℝ :=
  ∑ n ∈ scaledFiber P M d t B, omitted n * f ((d : ℝ) * n / B)

lemma scaledFiber_iff {P M : Finset ℕ} {B d n : ℕ} (hB : 0 < B) (hd : 0 < d)
    {t : ℚ} (ht : 0 ≤ t) :
    n ∈ scaledFiber P M d t B ↔
      0 < n ∧ (∀ p ∈ P, p ∣ n ↔ p ∈ M) ∧ (d : ℝ) * n / B ≤ t := by
  have hbr : 0 < (B : ℝ) := by exact_mod_cast hB
  have hdr : 0 < (d : ℝ) := by exact_mod_cast hd
  have htr : 0 ≤ (t : ℝ) := by exact_mod_cast ht
  rw [scaledFiber, maskFiber, mem_filter, mem_Icc, Nat.le_floor_iff (by positivity),
    div_mul_eq_mul_div, le_div_iff₀ hdr, div_le_iff₀ hbr, mul_comm (n : ℝ)]
  exact ⟨fun h => ⟨h.1.1,h.2,h.1.2⟩, fun h => ⟨⟨h.1,h.2.2⟩,h.2.1⟩⟩

lemma prefix_linear_limit {P M : Finset ℕ} (hP : P ⊆ through) (hM : M ⊆ P)
    {d : ℕ} (hd : 0 < d) {t : ℚ} (ht : 0 ≤ t) (ht1 : t ≤ 1) (a b : ℚ) :
    Tendsto (fun B : ℕ => pricePrefix P M d (fun x => (a : ℝ)*x + b) t B / B)
      atTop (nhds (residual * prob P M / d * ((a : ℝ) * (t : ℝ)^2 / 2 + b * (t : ℝ)))) := by
  have htr : 0 ≤ (t : ℝ) := by exact_mod_cast ht
  have hdr : 0 < (d : ℝ) := by exact_mod_cast hd
  have htr1 : (t : ℝ) ≤ 1 := by exact_mod_cast ht1
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d from hd)
  have hl : 0 ≤ (t : ℝ) / d := by positivity
  have hu : (t : ℝ) / d ≤ 1 := (div_le_iff₀ hdr).mpr (by linarith)
  have h0 := omitted_fiber_limit hP hM hl hu (show 0 ≤ 2 by norm_num)
  have h1 := omitted_fiber_limit hP hM hl hu (show 1 ≤ 2 by norm_num)
  have h := (h1.const_mul ((a : ℝ) * d)).add (h0.const_mul (b : ℝ))
  have he : residual * prob P M / d * ((a : ℝ) * (t : ℝ)^2 / 2 + b * (t : ℝ)) =
      ((a : ℝ) * d) * (residual * fiberTerm P M ((t : ℝ) / d) 1) +
      (b : ℝ) * (residual * fiberTerm P M ((t : ℝ) / d) 0) := by
    unfold fiberTerm
    push_cast
    field_simp
    ring
  rw [he]
  refine h.congr fun B => ?_
  unfold pricePrefix scaledFiber
  simp only [sum_div, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun n _ => by ring

def IntervalLimit (P M : Finset ℕ) (d : ℕ) (l r : ℚ) (f : ℝ → ℝ) (v : ℚ) : Prop :=
  Tendsto (fun B : ℕ => (pricePrefix P M d f r B - pricePrefix P M d f l B) / B)
    atTop (nhds (residual * prob P M / d * (v : ℝ)))

lemma interval_congr {P M : Finset ℕ} {d : ℕ} (hd : 0 < d) {l r : ℚ}
    (hl : 0 ≤ l) (hlr : l ≤ r) {f g : ℝ → ℝ} {v : ℚ}
    (he : ∀ x : ℝ, (l : ℝ) < x → x ≤ r → f x = g x)
    (h : IntervalLimit P M d l r f v) : IntervalLimit P M d l r g v := by
  unfold IntervalLimit at h ⊢
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with B hb
  have hr := hl.trans hlr
  have hsub : scaledFiber P M d l B ⊆ scaledFiber P M d r B := by
    intro n hn
    obtain ⟨h0,hm,hx⟩ := (scaledFiber_iff hb hd hl).mp hn
    exact (scaledFiber_iff hb hd hr).mpr
      ⟨h0,hm,hx.trans (by exact_mod_cast hlr)⟩
  unfold pricePrefix
  rw [← sum_sdiff_eq_sub hsub, ← sum_sdiff_eq_sub hsub]
  refine congrArg (fun z : ℝ => z / B) (sum_congr rfl (fun n hn => ?_))
  obtain ⟨hmem,hnot⟩ := Finset.mem_sdiff.mp hn
  obtain ⟨hn0,hm,hx⟩ := (scaledFiber_iff hb hd hr).mp hmem
  have hlt : (l : ℝ) < (d : ℝ) * n / B :=
    lt_of_not_ge fun hle => hnot ((scaledFiber_iff hb hd hl).mpr ⟨hn0,hm,hle⟩)
  rw [he _ hlt hx]

theorem interval_tree_limit {P M : Finset ℕ} (hP : P ⊆ through) (hM : M ⊆ P)
    {d : ℕ} (hd : 0 < d) (tree : AffineTree) {l r : ℚ} (hl : 0 ≤ l)
    (hlr : l ≤ r) (hr : r ≤ 1) :
    IntervalLimit P M d l r tree.eval (tree.mass l r) := by
  refine AffineTree.mass_induct (IntervalLimit P M d) ?_ ?_ ?_ tree hl hlr hr
  · intro l r hl hlr hr a b
    have h := (prefix_linear_limit hP hM hd (hl.trans hlr) hr a b).sub
      (prefix_linear_limit hP hM hd hl (hlr.trans hr) a b)
    unfold IntervalLimit
    simp_rw [sub_div]
    convert h using 2
    push_cast
    ring
  · intro l r hl hlr _ f g v he hh
    exact interval_congr hd hl hlr he hh
  · intro l p r _ _ _ _ f a b h1 h2
    unfold IntervalLimit at *
    have h := h2.add h1
    simp_rw [← add_div, sub_add_sub_cancel] at h
    convert h using 2
    push_cast
    ring

theorem tree_limit {P M : Finset ℕ} (hP : P ⊆ through) (hM : M ⊆ P)
    {d : ℕ} (hd : 0 < d) (tree : AffineTree) :
    Tendsto (fun B : ℕ => pricePrefix P M d tree.eval 1 B / B)
      atTop (nhds (residual * prob P M / d * (tree.mass 0 1 : ℝ))) := by
  have h := interval_tree_limit hP hM hd tree (le_refl 0) zero_le_one (le_refl 1)
  have hz (B : ℕ) : pricePrefix P M d tree.eval 0 B = 0 := by
    simp [pricePrefix, scaledFiber, maskFiber]
  unfold IntervalLimit at h
  simpa only [hz,sub_zero] using h

end OddZetaCount.PriceCubic
