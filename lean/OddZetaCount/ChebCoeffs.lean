import OddZetaCount.RationalChebyshev

/-!
# Triangular Chebyshev coefficients for repeated poles

Write t = (z-1)/(z+1) and u_l = sqrt(1-a_l). Then
t² = 1-1/y, so each prefix F_j satisfies t² F_(j+1) = u_j² F_(j+1) - F_j.
One elimination step multiplies the current linear form c+d t by (u_n+t)²,
using this identity in place of polynomial division. Taking the even part
after all factors have been removed gives real coefficients. No distinctness
or separation between the poles is needed.
-/

noncomputable section
set_option autoImplicit false
namespace OddZetaCount.FixedSpan

open Finset

def squarePrefix (a : ℕ → ℝ) (n : ℕ) (y : ℝ) : ℝ :=
  ∏ l ∈ range n, y / (1 - a l * y)

/-- For a zero-based row index i, this is the coefficient at F_(i+1). -/
def chebDiag (a : ℕ → ℝ) (i : ℕ) : ℝ :=
  (∏ l ∈ range (i+1), (poleU (a i) + poleU (a l)) ^ 2) / 2

/-- Coefficient of F_k in the part even in t of
(c+d t) (∏ l < n, (u_l+t)²) F_(n+b). -/
def reduceEven (u : ℕ → ℝ) : ℕ → ℕ → ℝ → ℝ → ℕ → ℝ
  | 0, b, c, _, k => if k = b then c else 0
  | n+1, b, c, d, k =>
    reduceEven u n (b+1) (u n ^ 2 * c + (c + 2 * u n * d) * u (n+b) ^ 2)
      (2 * u n * c + u n ^ 2 * d + d * u (n+b) ^ 2) k -
    reduceEven u n b (c + 2 * u n * d) d k

def chebCoeff (a : ℕ → ℝ) (i j : ℕ) : ℝ :=
  reduceEven (poleU ∘ a) (i+1) 0 1 0 (j+1)

lemma reduceEven_lt (u : ℕ → ℝ) (n b : ℕ) (c d : ℝ) (k : ℕ)
    (hk : k < b ∨ n+b < k) : reduceEven u n b c d k = 0 := by
  induction n generalizing b c d with
  | zero => rw [reduceEven, ite_eq_right (by omega)]
  | succ n ih =>
    rw [reduceEven, ih _ _ _ (by omega), ih _ _ _ (by omega), sub_zero]

theorem chebCoeff_upper (a : ℕ → ℝ) {i j : ℕ} (hij : i < j) :
    chebCoeff a i j = 0 :=
  reduceEven_lt _ _ _ _ _ _ (by omega)

lemma reduceEven_zero (u : ℕ → ℝ) (n : ℕ) (c : ℝ) :
    reduceEven u n 0 c 0 0 = (-1) ^ n * c := by
  induction n with
  | zero => simp [reduceEven]
  | succ n ih =>
    rw [reduceEven, reduceEven_lt _ _ _ _ _ _ (by omega), mul_zero, add_zero, ih, pow_succ]
    ring

lemma reduceEven_top (u : ℕ → ℝ) (n b : ℕ) (c d : ℝ) (i : ℕ) (hi : n+b = i+1) :
    reduceEven u n b c d (i+1) =
      ((c + d * u i) * (∏ l ∈ range n, (u i + u l) ^ 2) +
       (c - d * u i) * (∏ l ∈ range n, (u l - u i) ^ 2)) / 2 := by
  induction n generalizing b c d with
  | zero =>
    rw [reduceEven, ite_eq_left (by omega)]
    simp only [range_zero, prod_empty]
    ring
  | succ n ih =>
    rw [reduceEven, reduceEven_lt u n b _ _ _ (by omega), sub_zero,
      ih _ _ _ (by omega), prod_range_succ, prod_range_succ, show n+b = i by omega]
    ring

theorem chebCoeff_diag (a : ℕ → ℝ) (i : ℕ) :
    chebCoeff a i i = chebDiag a i := by
  unfold chebCoeff chebDiag
  rw [reduceEven_top _ (i+1) 0 _ _ i rfl]
  have h : (∏ l ∈ range (i+1), ((poleU ∘ a) l - (poleU ∘ a) i) ^ 2) = 0 := by
    rw [prod_range_succ, sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero]
  rw [h]
  simp

private lemma reduction_bound (u v c d : ℝ) (hu : |u| ≤ 1) (hv : |v| ≤ 1) :
    |u ^ 2 * c + (c + 2 * u * d) * v ^ 2| +
      |2 * u * c + u ^ 2 * d + d * v ^ 2| + (|c + 2 * u * d| + |d|) ≤
      8 * (|c| + |d|) := by
  have huv : |u| ^ 2 ≤ 1 := pow_le_one₀ (abs_nonneg _) hu
  have hvv : |v| ^ 2 ≤ 1 := pow_le_one₀ (abs_nonneg _) hv
  have hca : |c + 2 * u * d| ≤ |c| + 2 * |d| := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)) _
  have hc : |u ^ 2 * c + (c + 2 * u * d) * v ^ 2| ≤ |c| + (|c| + 2 * |d|) := by
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_pow]
      exact mul_le_of_le_one_left (abs_nonneg _) huv
    · rw [abs_mul, abs_pow]
      exact (mul_le_of_le_one_right (abs_nonneg _) hvv).trans hca
  have hd : |2 * u * c + u ^ 2 * d + d * v ^ 2| ≤ (2 * |c| + |d|) + |d| := by
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
    · rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
      exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    · rw [abs_mul, abs_pow]
      exact mul_le_of_le_one_left (abs_nonneg _) huv
    · rw [abs_mul, abs_pow]
      exact mul_le_of_le_one_right (abs_nonneg _) hvv
  linarith [abs_nonneg c, abs_nonneg d]

theorem reduceEven_bound (u : ℕ → ℝ) (n b : ℕ) (c d : ℝ) (k : ℕ)
    (hu : ∀ l < n+b, |u l| ≤ 1) :
    |reduceEven u n b c d k| ≤ 8 ^ n * (|c| + |d|) := by
  induction n generalizing b c d with
  | zero =>
    rw [reduceEven, pow_zero, one_mul]
    split
    · exact le_add_of_nonneg_right (abs_nonneg _)
    · rw [abs_zero]; positivity
  | succ n ih =>
    rw [reduceEven]
    refine (abs_sub _ _).trans ((add_le_add (ih _ _ _ fun l hl => hu l (by omega))
      (ih _ _ _ fun l hl => hu l (by omega))).trans ?_)
    rw [← mul_add, pow_succ (8:ℝ) n, mul_assoc ((8:ℝ)^n) 8]
    exact mul_le_mul_of_nonneg_left
      (reduction_bound _ _ _ _ (hu n (by omega)) (hu (n+b) (by omega))) (by positivity)

theorem chebCoeff_bound (a : ℕ → ℝ) (i j : ℕ) (ha : ∀ l ≤ i, 0 < a l) :
    |chebCoeff a i j| ≤ 8 ^ (i+1) := by
  have h : ∀ l < i+1+0, |(poleU ∘ a) l| ≤ 1 := by
    intro l hl
    rw [Function.comp_apply, abs_of_nonneg (show 0 ≤ poleU (a l) from Real.sqrt_nonneg _)]
    exact (poleU_lt_one (ha l (by omega))).le
  simpa [chebCoeff] using reduceEven_bound (poleU ∘ a) (i+1) 0 1 0 (j+1) h

lemma chebDiag_pos (a : ℕ → ℝ) (i : ℕ) (ha : ∀ l ≤ i, a l < 1) :
    0 < chebDiag a i := by
  refine div_pos (prod_pos fun l hl => ?_) (by norm_num)
  exact pow_pos (add_pos (poleU_pos (ha i le_rfl))
    (poleU_pos (ha l (by simpa using mem_range.mp hl)))) _

lemma chebDiag_lower (a : ℕ → ℝ) (i : ℕ) {v : ℝ} (hv : 0 < v)
    (hu : ∀ l ≤ i, v ≤ poleU (a l)) :
    ((2 * v) ^ 2) ^ (i+1) / 2 ≤ chebDiag a i := by
  unfold chebDiag
  refine div_le_div_of_nonneg_right ?_ (by norm_num)
  calc
    _ = ∏ _l ∈ range (i+1), (2 * v) ^ 2 := by rw [prod_const, card_range]
    _ ≤ _ := by
      refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun l hl => ?_
      have h : 2*v ≤ poleU (a i) + poleU (a l) := by
        rw [two_mul]
        exact add_le_add (hu i le_rfl) (hu l (by simpa using mem_range.mp hl))
      gcongr

end OddZetaCount.FixedSpan
