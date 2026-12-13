import OddZetaCount.AffineTree

/-!
# Summing a rational price tree on a divisibility class
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace OddZetaCount.Round50.Layers
open Finset Filter
open scoped Topology

def avg (P M : Finset ℕ) (u : ℚ) (f : ℝ → ℝ) (B : ℕ) : ℝ :=
  (∑ m ∈ fiber P M u B, f ((m:ℝ)/B)) / B

lemma avg_line {P M : Finset ℕ} (hs : M ⊆ P) (hp : ∀ p ∈ P, p.Prime)
    {u : ℚ} (hu : 0 ≤ u) (a b : ℚ) :
    Tendsto (avg P M u (fun x => (a:ℝ)*x+b)) atTop
      (𝓝 ((density P M * primitive a (-b) u : ℚ) : ℝ)) := by
  refine (line_limit hs hp a (-b) u hu).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with B hb
  have h : (B:ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  rw [sq, ← div_div, avg, sum_div]
  refine congrArg (fun z : ℝ => z / B) (sum_congr rfl (fun m _ => ?_))
  rw [line, Rat.cast_neg]
  field_simp
  <;> ring

lemma avg_congr {P M : Finset ℕ} {l r : ℚ} (hl : 0 ≤ l) (hlr : l ≤ r)
    {f g : ℝ → ℝ} (h : ∀ x : ℝ, (l:ℝ) < x → x ≤ r → f x = g x)
    {B : ℕ} (hB : 0 < B) :
    avg P M r f B - avg P M l f B = avg P M r g B - avg P M l g B := by
  have hb : (0:ℝ) < B := by exact_mod_cast hB
  have hl' : (0:ℝ) ≤ l := by exact_mod_cast hl
  have hr' : (l:ℝ) ≤ r := by exact_mod_cast hlr
  have sub : fiber P M l B ⊆ fiber P M r B := by
    intro m hm
    obtain ⟨hm, he⟩ := mem_filter.mp hm
    obtain ⟨h1, h2⟩ := mem_Icc.mp hm
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨h1, h2.trans (Nat.floor_mono (mul_le_mul_of_nonneg_right
      hr' hb.le))⟩, he⟩
  unfold avg
  rw [← sub_div, ← sub_div, ← sum_sdiff_eq_sub sub, ← sum_sdiff_eq_sub sub]
  refine congrArg (fun z : ℝ => z / B) (sum_congr rfl (fun m hm => ?_))
  obtain ⟨hrm, hlm⟩ := mem_sdiff.mp hm
  obtain ⟨hI,hpat⟩ := mem_filter.mp hrm
  obtain ⟨hm1, hm2⟩ := mem_Icc.mp hI
  refine h _ ((lt_div_iff₀ hb).mpr ?_) ((div_le_iff₀ hb).mpr (by exact_mod_cast (Nat.le_floor_iff (mul_nonneg (hl'.trans hr') hb.le)).mp hm2))
  · by_contra! hx
    exact hlm (mem_filter.mpr ⟨mem_Icc.mpr ⟨hm1, Nat.le_floor hx⟩, hpat⟩)


theorem avg_tree {P M : Finset ℕ} (hs : M ⊆ P) (hp : ∀ p ∈ P, p.Prime)
    (tree : AffineTree) {u : ℚ} (hu : 0 ≤ u) (hu1 : u ≤ 1) :
    Tendsto (avg P M u tree.eval) atTop
      (𝓝 ((density P M * tree.mass 0 u : ℚ) : ℝ)) := by
  let A := fun (l r : ℚ) (f : ℝ → ℝ) (v : ℚ) =>
    Tendsto (fun B => avg P M r f B - avg P M l f B) atTop
      (𝓝 ((density P M * v : ℚ) : ℝ))
  suffices A 0 u tree.eval (tree.mass 0 u) by
    exact this.congr (fun B => by simp [avg, fiber])
  apply AffineTree.mass_induct A _ _ _ tree le_rfl hu hu1
  · intro l r hl hlr _ a b
    have h := (avg_line hs hp (hl.trans hlr) a b).sub (avg_line hs hp hl a b)
    unfold A
    rw [show (r-l) * (a * (r+l) / 2 + b) =
      primitive a (-b) r - primitive a (-b) l by unfold primitive; ring, mul_sub, Rat.cast_sub]
    exact h
  · intro l r hl hlr _ f g v e h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℕ)] with B hB
    exact avg_congr hl hlr e hB
  · intro l p r _ _ _ _ f a b h1 h2
    unfold A at *
    rw [mul_add, Rat.cast_add]
    exact (h1.add h2).congr (fun B => by ring)

end OddZetaCount.Round50.Layers
