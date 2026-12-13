import OddZetaCount.WindowScales

/-!
# The factorial-window diagonal as a single logarithmic sum

In row i = js + a, complete the last incomplete block of both products.
All extra factors are at least one. In reverse order the first product
gives the shifts 1 through j+1. The second gives j+2 through 2j+2.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace OddZetaCount.FixedSpan
open Finset Real

lemma sum_blocks {s : ℕ} (hs : 0 < s) (g : ℕ → ℝ) (h : ℕ) :
    (∑ l ∈ range (h*s), g (l / s)) = (s:ℝ) * ∑ j ∈ range h, g j := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [Nat.succ_mul, sum_range_add, ih, Finset.sum_range_succ g, mul_add]
    congr 1
    have he : (∑ k ∈ range s, g ((h*s+k)/s)) = ∑ _ ∈ range s, g h := by
      refine sum_congr rfl (fun k hk => ?_)
      rw [Nat.mul_comm, Nat.mul_add_div hs, Nat.div_eq_of_lt (mem_range.mp hk), add_zero]
    rw [he, sum_const, card_range, nsmul_eq_mul]

def logStep (n k : ℕ) := Real.log (1 + ((k:ℝ)+1) / n)

theorem prefix_bound {n s : ℕ} (hs : 0 < s) (i : ℕ) :
    (∑ l ∈ range i, log (positivePole n s i + prefixNode n s l)) +
      (∑ l ∈ range (i+1), log (positivePole n s i + positivePole n s l)) ≤
    (s:ℝ) * ∑ k ∈ range (2*(i/s+1)), logStep n k := by
  let j := i/s
  have hi : i < (j+1)*s := (Nat.div_lt_iff_lt_mul hs).mp (Nat.lt_add_one _)
  let a := fun l => log (positivePole n s i + prefixNode n s l)
  let b := fun l => log (positivePole n s i + positivePole n s l)
  have ha : (∑ l ∈ range i, a l) ≤ ∑ l ∈ range ((j+1)*s), a l := by
    refine sum_le_sum_of_subset_of_nonneg (range_mono hi.le) (fun l hl _ => log_nonneg ?_)
    have ht : l/s ≤ i/s := Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hs).mpr (mem_range.mp hl))
    have ht' : ((l/s:ℕ):ℝ) ≤ ((i/s:ℕ):ℝ)+1 := by exact_mod_cast ht.trans (Nat.le_succ _)
    unfold positivePole prefixNode
    linarith only [div_le_div_of_nonneg_right ht' (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  have hb : (∑ l ∈ range (i+1), b l) ≤ ∑ l ∈ range ((j+1)*s), b l := by
    exact sum_le_sum_of_subset_of_nonneg (range_mono hi)
      (fun l _ _ => log_nonneg (positivePole_add n s i l))
  refine (add_le_add ha hb).trans_eq ?_
  have ea : (∑ l ∈ range ((j+1)*s), a l) =
      (s:ℝ) * ∑ k ∈ range (j+1), logStep n k := by
    rw [← sum_range_reflect (logStep n) (j+1)]
    have h := sum_blocks hs (fun k => logStep n (j+1-1-k)) (j+1)
    simp only [Nat.add_sub_cancel] at h ⊢
    rw [← h]
    refine sum_congr rfl (fun l hl => ?_)
    have ht : l/s ≤ j := Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hs).mpr (mem_range.mp hl))
    unfold a positivePole prefixNode logStep
    rw [Nat.cast_sub ht]
    unfold j
    congr 1
    ring
  have eb : (∑ l ∈ range ((j+1)*s), b l) =
      (s:ℝ) * ∑ k ∈ range (j+1), logStep n (j+1+k) := by
    rw [← sum_blocks hs (fun k => logStep n (j+1+k)) (j+1)]
    refine sum_congr rfl (fun l _ => ?_)
    unfold b positivePole logStep j
    push_cast
    congr 1
    ring
  rw [ea, eb, ← mul_add, two_mul, Finset.sum_range_add (logStep n) (j+1) (j+1)]

theorem windowD_log {n s : ℕ} (hn : 0 < n) (hs : 0 < s) {τ C : ℝ}
    (hτ : 1 ≤ τ) (hC : 0 < C) (i : ℕ) :
    log (windowD n s τ C i) ≤
      log C + 2*(s:ℝ)*log τ + (s:ℝ) *
        ∑ k ∈ range (2*(i/s+1)), log (τ⁻¹ + (k+1:ℝ)*(τ*n)⁻¹) := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < τ := zero_lt_one.trans_le hτ
  have hn0 : (0:ℝ) < n := zero_lt_one.trans_le hn'
  have hT : 0 < τ+1/2 := by positivity
  have ha (l : ℕ) (hl : l ∈ range i) : 0 < positivePole n s i + prefixNode n s l :=
    zero_lt_one.trans_le (positivePole_sep n s (mem_range.mp hl).le)
  have hb (l : ℕ) (_ : l ∈ range (i+1)) : 0 < positivePole n s i + positivePole n s l :=
    zero_lt_one.trans_le (positivePole_add n s i l)
  have hr (k : ℕ) : log (τ⁻¹ + (k+1:ℝ)*(τ*n)⁻¹) = logStep n k - log τ := by
    rw [show τ⁻¹ + (k+1:ℝ)*(τ*n)⁻¹ = (1 + ((k:ℝ)+1)/n)/τ by field_simp,
      log_div (by positivity) hp.ne']
    rfl
  rw [windowD, log_div (mul_pos (mul_pos (div_pos hC hn0) (prod_pos ha)) (prod_pos hb)).ne'
    (by positivity), log_mul (mul_pos (div_pos hC hn0) (prod_pos ha)).ne' (prod_pos hb).ne',
    log_mul (div_pos hC hn0).ne' (prod_pos ha).ne', log_div hC.ne' hn0.ne',
    log_prod (fun l h => (ha l h).ne'), log_prod (fun l h => (hb l h).ne'), log_pow]
  simp_rw [hr]
  rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
  push_cast
  have hi : ((i/s:ℕ):ℝ)*s ≤ i := by exact_mod_cast Nat.div_mul_le_self i s
  have hg := mul_le_mul_of_nonneg_right hi (log_nonneg hτ)
  have hm := Real.log_le_log hp (show τ ≤ τ+1/2 by linarith)
  have hl := mul_le_mul_of_nonneg_left hm (show 0 ≤ (i:ℝ)+1 by positivity)
  linarith only [prefix_bound (n:=n) hs i, hg, hl, log_nonneg hn', log_nonneg hτ]

end OddZetaCount.FixedSpan
