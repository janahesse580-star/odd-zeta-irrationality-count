import OddZetaCount.RootRate

/-!
# Recovering the full square moment

The price of discarded rows is linear in their number. The replacement
of log b by log B costs at most T² B³, by log(B/b) ≤ B/b and φ(b) ≤ b.
-/

noncomputable section
set_option autoImplicit false
namespace OddZetaCount.FixedSpan
open Real Finset Filter

variable {I B T : ℕ} {S : Finset ℕ} {d : Fin I → ℕ}

private lemma log_loss {B b r T : ℝ} (hb : 0 < b) (hbB : b ≤ B) (hr : 0 ≤ r)
    (hT : 0 ≤ T) (hrb : r ≤ T*b) :
    (r^2-r)*(log B - log b) ≤ T^2 * B^2 := by
  have hlog := Real.log_le_log hb hbB
  have hB := hb.trans_le hbB
  calc
    _ ≤ (T*b)^2*(log B - log b) := mul_le_mul_of_nonneg_right
      ((sub_le_self _ hr).trans (pow_le_pow_left₀ hr hrb 2)) (sub_nonneg.mpr hlog)
    _ ≤ (T*b)^2*(B/b) := by
      rw [← Real.log_div hB.ne' hb.ne']
      exact mul_le_mul_of_nonneg_left (Real.log_le_self (by positivity)) (sq_nonneg _)
    _ = T^2*B*b := by field_simp
    _ ≤ T^2*B*B := mul_le_mul_of_nonneg_left hbB (by positivity)
    _ = _ := by ring

private lemma square_deduction_one {B b r T w : ℝ} (hb : 0 < b) (hbB : b ≤ B)
    (hB : 1 ≤ B) (hr : 0 ≤ r) (hT : 0 ≤ T) (hw : w ≤ b) (hrw : r ≤ T*w) :
    (T^2*w^2-2*T*B*(T*w-r)-r)*log B - T^2*B^2 ≤ (r^2-r)*log b := by
  have hwb := mul_le_mul_of_nonneg_left (hw.trans hbB) hT
  have hrb := hrw.trans (mul_le_mul_of_nonneg_left hw hT)
  have h1 : T^2*w^2-2*T*B*(T*w-r)-r ≤ r^2-r := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hrw) (sub_nonneg.mpr hwb), sq_nonneg (T*w-r)]
  linarith only [mul_le_mul_of_nonneg_right h1 (Real.log_nonneg hB),
    log_loss hb hbB hr hT hrb]

def rootZ (S : Finset ℕ) : ℝ := ∑ b ∈ S, (b.totient:ℝ)
def rootW (S : Finset ℕ) : ℝ := ∑ b ∈ S, (b.totient:ℝ)^2

theorem denDeduction_lower (hB : 0 < B) (hS : ∀ b ∈ S, 2 ≤ b ∧ b ≤ B)
    (hd : ∀ i, d i ∈ S) (hc : ∀ b ∈ S, rootCount d b ≤ T * b.totient) :
    ((T:ℝ)^2 * rootW S - 2*T*B*(T*rootZ S-I)-I)*log B - T^2*B^3 ≤ denDeduction S d := by
  have hcard : (S.card:ℝ) ≤ B := by
    have hsub : S ⊆ Icc 1 B := fun b hb =>
      mem_Icc.mpr ⟨le_trans (by decide) (hS b hb).1,(hS b hb).2⟩
    have h := card_le_card hsub
    rw [Nat.card_Icc] at h
    exact_mod_cast (show S.card ≤ B by omega)
  have hI : ∑ b ∈ S,(rootCount d b:ℝ) = I := by exact_mod_cast sum_rootCount hd
  have hstep (b : ℕ) (hb : b ∈ S) : ((T:ℝ)^2*(b.totient:ℝ)^2 -
      2*T*B*(T*(b.totient:ℝ) - rootCount d b) - rootCount d b) * log B - T^2 * B^2 ≤
      ((rootCount d b:ℝ)^2 - rootCount d b)*log b := by
    have hb0 : 0 < b := by have := (hS b hb).1; omega
    exact square_deduction_one (by positivity) (by exact_mod_cast (hS b hb).2)
      (by exact_mod_cast hB) (by positivity) (by positivity)
      (by exact_mod_cast Nat.totient_le b) (by exact_mod_cast hc b hb)
  have hsum := sum_le_sum hstep
  simp only [sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    hI, sum_const, nsmul_eq_mul] at hsum
  unfold denDeduction rootZ rootW
  linarith only [hsum, mul_le_mul_of_nonneg_right hcard (by positivity : 0 ≤ (T:ℝ)^2 * B^2)]

end OddZetaCount.FixedSpan
