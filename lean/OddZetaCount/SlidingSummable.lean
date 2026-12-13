import OddZetaCount.SlidingKernel

/-!
# Ordinary convergence of the fixed-span rows

Far enough out on an orbit, each point has distance at least one
from the finitely many poles. A fixed exponential majorant in the row
number then suffices to prove absolute convergence on both tails.
-/

noncomputable section
set_option autoImplicit false
namespace OddZetaCount.FixedSpan
open Polynomial Filter

private lemma sliding_bound (n s i : ℕ) (z : ℂ)
    (hz : ∀ j ≤ i, 1 ≤ ‖z - slidingPole n s j‖) :
    ‖slidingTest n s i z‖ ≤ (1 + ‖(n : ℂ)+1‖) ^ i := by
  let K := 1 + ‖(n : ℂ)+1‖
  have hK : 0 ≤ K := by unfold K; positivity
  have hfactor (j : ℕ) (hj : j ≤ i) :
      ‖z - slidingNode n s j‖ ≤ K * ‖z - slidingPole n s j‖ := by
    have he : z - slidingNode n s j = z - slidingPole n s j - ((n : ℂ)+1) := by
      unfold slidingNode slidingPole
      ring
    rw [he]
    refine (norm_sub_le _ _).trans ?_
    unfold K
    rw [add_mul, one_mul]
    exact add_le_add_right (le_mul_of_one_le_right (norm_nonneg _) (hz j hj)) _
  have hprod (r : ℕ) (hr : r ≤ i) :
      ‖(nodeProduct (slidingNode n s) r).eval z‖ ≤
        K ^ r * ‖(nodeProduct (slidingPole n s) r).eval z‖ := by
    induction r with
    | zero => simp [nodeProduct]
    | succ r ih =>
      rw [nodeProduct_succ, nodeProduct_succ, eval_mul, eval_mul, norm_mul, norm_mul,
        eval_sub, eval_sub, eval_X, eval_C, eval_C]
      exact (mul_le_mul (ih (by omega)) (hfactor r (by omega)) (norm_nonneg _)
        (mul_nonneg (pow_nonneg hK _) (norm_nonneg _))).trans (le_of_eq (by ring))
  have hn : (nodeProduct (slidingPole n s) (i+1)).eval z ≠ 0 :=
    nodeProduct_nonzero _ _ _ (fun j hj => sub_ne_zero.mp (norm_pos_iff.mp
      (zero_lt_one.trans_le (hz j (Nat.le_of_lt_succ hj)))))
  unfold slidingTest windowFraction
  rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr hn), nodeProduct_succ, eval_mul, norm_mul,
    eval_sub, eval_X, eval_C]
  exact (hprod i le_rfl).trans (mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_right (norm_nonneg _) (hz i le_rfl)) (pow_nonneg hK _))

variable {n s H : ℕ}

theorem ProbeNumerators.summable_slidingTest (w : ProbeNumerators n s H) (i : ℕ)
    {b : ℕ} (hb : b ∈ w.B) {θ : ℚ} (hθ : θ ∈ w.Θ b) :
    Summable (w.testTerm (slidingTest n s i) b θ) := by
  have ht : (0 : ℝ) < θ := by exact_mod_cast (w.range b hb θ hθ).1
  have hs := summable_kernel_poly_pow (m := 0) (n := n) (s := s) (w.degree b hb)
    (by simpa using w.summable) ht
  have hw : Summable (fun ν => ‖gridWeight n s (w.P b) θ ν‖) := by
    refine hs.congr (fun ν => ?_)
    have hk := (commonKernel_le_pow_inv n s (by positivity : 0 < (ν : ℝ) + θ)).1
    rw [pow_zero, mul_one]
    unfold gridWeight gridPoint
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hk]
  let K := (1 + ‖(n : ℂ)+1‖) ^ i
  refine Summable.of_norm_bounded_eventually_nat (hw.mul_right (K + K)) ?_
  filter_upwards [eventually_ge_atTop (i+2)] with ν hν
  have hν' : (i : ℝ) + 2 ≤ ν := by exact_mod_cast hν
  have hg (j : ℕ) (hj : j ≤ i) :
      1 ≤ ‖(gridPoint n θ ν : ℂ) - slidingPole n s j‖ ∧
      1 ≤ ‖-(gridPoint n θ ν : ℂ) - slidingPole n s j‖ := by
    have hj' : ((j/s : ℕ) : ℝ) ≤ i := by exact_mod_cast (Nat.div_le_self j s).trans hj
    have he : slidingPole n s j =
        ((-((n : ℝ)/2 + ((j/s : ℕ) : ℝ) + 1) : ℝ) : ℂ) := by
      unfold slidingPole
      push_cast
      rfl
    rw [he, ← Complex.ofReal_neg (gridPoint n θ ν), ← Complex.ofReal_sub,
      ← Complex.ofReal_sub, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs]
    unfold gridPoint
    constructor
    · refine le_trans ?_ (le_abs_self _)
      linarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) i,
        Nat.cast_nonneg (α := ℝ) (j/s)]
    · refine le_trans ?_ (neg_le_abs _)
      linarith
  simp only [testTerm]
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
    (add_le_add (sliding_bound n s i _ (fun j h => (hg j h).1))
      (sliding_bound n s i _ (fun j h => (hg j h).2)))) (norm_nonneg _)

theorem ProbeNumerators.summable_factorialTerm (w : ProbeNumerators n s H)
    (hn : Even n) (hs : Odd s) (j a : ℕ) (ha : a < s) {b : ℕ} (hb : b ∈ w.B)
    {θ : ℚ} (hθ : θ ∈ w.Θ b) :
    Summable (w.factorialTerm j a b θ) :=
  ((w.summable_slidingTest (j*s+a) hb hθ).mul_left (((n : ℂ)+1)^s)).congr
    (w.factorial_identity hn hs j a ha b hb θ hθ)

def ProbeNumerators.rowValue (w : ProbeNumerators n s H) (j a : ℕ) : ℂ :=
  ∑ b ∈ w.B, ∑ θ ∈ w.Θ b, ∑' ν, w.factorialTerm j a b θ ν

theorem ProbeNumerators.exists_nonzero_row (w : ProbeNumerators n s H)
    (hn : Even n) (hn0 : 0 < n) (hs : Odd s) (hs2 : 2 ≤ s) :
    ∃ j < H, ∃ a < s, w.rowValue j a ≠ 0 := by
  obtain ⟨i, hi, hbad⟩ := w.sliding_nonvanishing hn hn0 hs hs2
  have hs0 : 0 < s := by omega
  have hj : i / s < H := (Nat.div_lt_iff_lt_mul hs0).mpr hi
  have ha : i % s < s := Nat.mod_lt _ hs0
  refine ⟨_, hj, _, ha, ?_⟩
  intro hzero
  let z := ((n : ℂ)+1)^s
  have hz : z ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Nat.succ_ne_zero n))
  apply hbad
  refine ⟨fun b θ => ∑' ν, w.testTerm (slidingTest n s i) b θ ν,
    fun b hb θ ht => (w.summable_slidingTest i hb ht).hasSum, ?_⟩
  apply (mul_right_injective₀ hz)
  dsimp only
  rw [mul_zero, ← hzero]
  unfold rowValue
  simp_rw [Finset.mul_sum, ← tsum_mul_left]
  refine Finset.sum_congr rfl fun b hb => Finset.sum_congr rfl fun θ ht => tsum_congr fun ν => ?_
  have hi' : i/s*s + i%s = i := by rw [Nat.mul_comm, Nat.div_add_mod]
  rw [← w.factorial_identity hn hs _ _ ha b hb θ ht ν, hi']

/-- No convergence or rank assumptions are needed. The inputs are the
finite numerator data and the identification of the integer entries
with the signed factorial window sums up to nonzero scalars. -/
theorem factorial_row_injective {m p : ℕ} (T : Matrix (Fin p) (Fin m) ℤ)
    (hn : Even n) (hn0 : 0 < n) (hs : Odd s) (hs2 : 2 ≤ s)
    (hrows : ∀ v : Fin m → ℤ, v ≠ 0 → ∃ w : ProbeNumerators n s H,
      ∀ j < H, ∀ a < s, ∃ (r : Fin p) (u : ℂ), u ≠ 0 ∧
        ((T.mulVec v r : ℤ) : ℂ) = u * w.rowValue j a) :
    Function.Injective T.mulVec := by
  intro x y hxy
  by_contra hne
  obtain ⟨w, hw⟩ := hrows (x-y) (sub_ne_zero.mpr hne)
  obtain ⟨j, hj, a, ha, hrow⟩ := w.exists_nonzero_row hn hn0 hs hs2
  obtain ⟨r, u, hu, he⟩ := hw _ hj _ ha
  rw [Matrix.mulVec_sub, hxy, sub_self, Pi.zero_apply, Int.cast_zero] at he
  exact (mul_ne_zero hu hrow) he.symm

end OddZetaCount.FixedSpan

#print axioms OddZetaCount.FixedSpan.ProbeNumerators.summable_factorialTerm
#print axioms OddZetaCount.FixedSpan.ProbeNumerators.exists_nonzero_row
#print axioms OddZetaCount.FixedSpan.factorial_row_injective
