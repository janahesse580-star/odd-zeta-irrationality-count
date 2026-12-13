import OddZetaCount.SlidingInjection
import OddZetaCount.RationalChebyshev

/-!
# Exact correspondence with the fixed-span factorial kernel

Work with the unscaled variable x = t + n/2. At every nonintegral
translated grid point the paired window is the common kernel times a
pair of sliding tests and the constant (n+1)^s.
-/

noncomputable section
set_option autoImplicit false
namespace OddZetaCount.FixedSpan

open Polynomial

private lemma node_block (n s j a : ℕ) (ha : a ≤ s) (z : ℂ) :
    (nodeProduct (slidingNode n s) (j*s + a)).eval z =
    (nodeProduct (slidingNode n s) (j*s)).eval z *
      (z - ((n : ℂ)/2 - j))^a := by
  induction a with
  | zero => simp
  | succ a ih =>
    have has : a < s := ha
    have hdiv : (j*s + a) / s = j := by
      rw [add_comm, Nat.add_mul_div_right _ _ (by omega : 0 < s), Nat.div_eq_of_lt has, zero_add]
    rw [← add_assoc, nodeProduct_succ, eval_mul, eval_sub, eval_X, eval_C,
      ih has.le, pow_succ, ← mul_assoc]
    simp only [slidingNode, hdiv]

private lemma node_full_blocks (n s j : ℕ) (t : ℝ) :
    (nodeProduct (slidingNode n s) (j*s)).eval ((t : ℂ) + (n : ℂ)/2) =
      (risingFac t j : ℂ)^s := by
  induction j with
  | zero => simp [nodeProduct, risingFac]
  | succ j ih =>
    rw [Nat.succ_mul, node_block n s j s le_rfl, ih]
    unfold risingFac
    rw [Finset.prod_range_succ, Complex.ofReal_mul, mul_pow]
    push_cast
    ring

private lemma pole_full_blocks (n s j : ℕ) (t : ℝ) :
    (nodeProduct (slidingPole n s) (j*s)).eval ((t : ℂ) + (n : ℂ)/2) =
      (risingFac (t+n+1) j : ℂ)^s := by
  induction j with
  | zero => simp [nodeProduct, risingFac]
  | succ j ih =>
    rw [Nat.succ_mul, sliding_block n s j s le_rfl, ih]
    unfold risingFac
    rw [Finset.prod_range_succ, Complex.ofReal_mul, mul_pow]
    push_cast
    ring

theorem slidingTest_eval (n s j a : ℕ) (ha : a < s) (t : ℝ) :
    slidingTest n s (j*s+a) ((t : ℂ)+(n : ℂ)/2) =
    ((risingFac t j ^ s * (t+j)^a /
      (risingFac (t+n+1) j ^ s * (t+n+j+1)^(a+1)) : ℝ) : ℂ) := by
  unfold slidingTest windowFraction
  rw [add_assoc (j*s) a 1, node_block _ _ _ _ ha.le,
    sliding_block n s j (a+1) ha, node_full_blocks, pole_full_blocks]
  push_cast
  ring

private lemma risingFac_concat (t : ℝ) (m k : ℕ) :
    risingFac t (m+k) = risingFac t m * risingFac (t+m) k := by
  unfold risingFac
  rw [Finset.prod_range_add]
  simp [add_assoc]

private lemma risingFac_nonzero {t : ℝ} (ht : ∀ l : ℕ, t + l ≠ 0) (m : ℕ) :
    risingFac t m ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => ht i)

private lemma risingFac_cross (n s j a : ℕ) (ha : a < s) (t : ℝ) :
    risingFac t j ^ s * risingFac (t+j) (n+2) ^ s =
      risingFac t (n+1)^s * risingFac (t+n+1) j ^ s *
        ((t+n+j+1)^(a+1) * (t+n+j+1)^(s-(a+1))) := by
  have he : risingFac t j * risingFac (t+j) (n+2) =
      risingFac t (n+1) * risingFac (t+n+1) j * (t+n+j+1) := by
    rw [← risingFac_concat, show j + (n+2) = (n+1) + (j+1) by omega,
      risingFac_concat, Nat.cast_add, Nat.cast_one, ← add_assoc]
    have hd : risingFac (t+n+1) (j+1) = risingFac (t+n+1) j * (t+n+j+1) := by
      unfold risingFac
      rw [Finset.prod_range_succ]
      ring
    rw [hd, mul_assoc]
  rw [← pow_add, Nat.add_sub_of_le ha, ← mul_pow, he, mul_pow, mul_pow]

theorem slidingTest_kernel (n s j a : ℕ) (ha : a < s) (t : ℝ)
    (ht : ∀ l : ℕ, t + l ≠ 0) :
    ((n : ℂ)+1)^s * commonKernel n s t * slidingTest n s (j*s+a) ((t : ℂ)+(n : ℂ)/2) =
      (slidingWindowKernel n s (j+1) (a+1) t : ℂ) := by
  rw [slidingTest_eval _ _ _ _ ha]
  have hreal : ((n : ℝ)+1)^s * commonKernel n s t *
      (risingFac t j ^ s * (t+j)^a /
        (risingFac (t+n+1) j ^ s * (t+n+j+1)^(a+1))) =
      slidingWindowKernel n s (j+1) (a+1) t := by
    have h1 := risingFac_nonzero ht (n+1)
    have h2 : risingFac (t+n+1) j ≠ 0 := by
      refine risingFac_nonzero ?_ _
      intro l
      convert ht (n+1+l) using 1
      push_cast
      ring
    have h3 : risingFac (t+j) (n+2) ≠ 0 := by
      refine risingFac_nonzero ?_ _
      intro l
      convert ht (j+l) using 1
      push_cast
      ring
    have h4 : t + n + j + 1 ≠ 0 := by
      convert ht (n+j+1) using 1
      push_cast
      ring
    unfold slidingWindowKernel commonKernel
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_add, Nat.cast_one,
      show t + ((j : ℝ) + 1) - 1 = t + j by ring,
      show t + n + ((j : ℝ) + 1) = t+n+j+1 by ring, Nat.add_sub_cancel, mul_pow]
    rw [← mul_div_assoc (((n : ℝ)+1)^s), div_mul_div_comm, div_mul_eq_mul_div, div_mul_eq_mul_div]
    rw [div_eq_div_iff (by positivity) (by positivity)]
    calc
      _ = (((n : ℝ)+1)^s * (Nat.factorial n : ℝ)^s * (t+j)^a) *
          (risingFac t j ^ s * risingFac (t+j) (n+2) ^ s) := by ring
      _ = _ := by rw [risingFac_cross n s j a ha]; ring
  exact_mod_cast hreal

variable {n s H : ℕ}

/-- Orbit contribution in the factorial-window notation. The natural
indices j,a below start at zero and correspond to windows j+1,a+1. -/
def ProbeNumerators.factorialTerm (w : ProbeNumerators n s H) (j a b : ℕ)
    (θ : ℚ) (ν : ℕ) : ℂ :=
  let t := (ν : ℝ) + θ
  ((((w.P b).map (algebraMap ℚ ℝ)).eval (gridPoint n θ ν) : ℝ) : ℂ) *
    ((slidingWindowKernel n s (j+1) (a+1) t : ℂ) -
      (slidingWindowKernel n s (j+1) (a+1) (-t-n) : ℂ))

theorem ProbeNumerators.factorial_identity (w : ProbeNumerators n s H)
    (hn : Even n) (hs : Odd s) (j a : ℕ) (ha : a < s)
    (b : ℕ) (hb : b ∈ w.B) (θ : ℚ) (hθ : θ ∈ w.Θ b) (ν : ℕ) :
    ((n : ℂ)+1)^s * w.testTerm (slidingTest n s (j*s+a)) b θ ν =
      w.factorialTerm j a b θ ν := by
  let t := (ν : ℝ) + θ
  have ht : 0 < (θ : ℝ) := by exact_mod_cast (w.range b hb θ hθ).1
  have ht' : (θ : ℝ) < 1 := by exact_mod_cast (w.range b hb θ hθ).2
  have hpos (l : ℕ) : t + l ≠ 0 := by unfold t; positivity
  have hneg (l : ℕ) : -t - n + l ≠ 0 := by
    unfold t
    by_cases h : l ≤ ν+n
    · have hl : (l : ℝ) ≤ (ν : ℝ)+n := by exact_mod_cast h
      linarith
    · have hl : (ν : ℝ)+n+1 ≤ (l : ℝ) := by exact_mod_cast (show ν+n+1 ≤ l by omega)
      linarith
  have hk : commonKernel n s (-t-n) = -commonKernel n s t := by
    have h := centeredKernel_neg hn hs (t + n/2)
    unfold centeredKernel at h
    rwa [show -(t + n/2) - n/2 = -t-n by ring, add_sub_cancel_right] at h
  have hp := slidingTest_kernel n s j a ha t hpos
  have hm := slidingTest_kernel n s j a ha (-t-n) hneg
  rw [hk, Complex.ofReal_neg, Complex.ofReal_sub, Complex.ofReal_neg, Complex.ofReal_natCast,
    show -(t : ℂ) - n + (n : ℂ)/2 = -(t + (n : ℂ)/2) by ring] at hm
  have hx : (gridPoint n θ ν : ℂ) = (t : ℂ) + (n : ℂ)/2 := by
    unfold gridPoint t
    push_cast
    rfl
  change ((n : ℂ)+1)^s * (gridWeight n s (w.P b) θ ν *
      (slidingTest n s (j*s+a) (gridPoint n θ ν) +
       slidingTest n s (j*s+a) (-(gridPoint n θ ν : ℂ)))) =
    ((((w.P b).map (algebraMap ℚ ℝ)).eval (gridPoint n θ ν) : ℝ) : ℂ) *
      ((slidingWindowKernel n s (j+1) (a+1) t : ℂ) -
       (slidingWindowKernel n s (j+1) (a+1) (-t-n) : ℂ))
  rw [hx, ← hp, ← hm, gridWeight, Complex.ofReal_mul]
  unfold t
  ring

/-- The integer matrix obtained from the paired fixed-span factorial
windows is injective, provided each nonzero coefficient vector yields
the prescribed numerator data and ordinary convergent row sums. -/
theorem factorial_probe_injective {m p : ℕ} (T : Matrix (Fin p) (Fin m) ℤ)
    (hn : Even n) (hn0 : 0 < n) (hs : Odd s) (hs2 : 2 ≤ s)
    (hrows : ∀ v : Fin m → ℤ, v ≠ 0 → ∃ w : ProbeNumerators n s H,
      ∀ j < H, ∀ a < s, ∃ (r : Fin p) (u : ℂ) (L : ℕ → ℚ → ℂ), u ≠ 0 ∧
        (∀ b ∈ w.B, ∀ θ ∈ w.Θ b, HasSum (w.factorialTerm j a b θ) (L b θ)) ∧
        ((T.mulVec v r : ℤ) : ℂ) = u * ∑ b ∈ w.B, ∑ θ ∈ w.Θ b, L b θ) :
    Function.Injective T.mulVec := by
  refine sliding_probe_injective (H := H) T hn hn0 hs hs2 ?_
  intro v hv
  obtain ⟨w, hw⟩ := hrows v hv
  refine ⟨w, ?_⟩
  intro i hi
  have hs0 : 0 < s := by omega
  have hj : i / s < H := (Nat.div_lt_iff_lt_mul hs0).mpr hi
  have ha : i % s < s := Nat.mod_lt _ hs0
  obtain ⟨r, u, L, hu, hL, he⟩ := hw _ hj _ ha
  let z := ((n : ℂ)+1)^s
  have hz : z ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Nat.succ_ne_zero n))
  refine ⟨r, u*z, z⁻¹ * (∑ b ∈ w.B, ∑ θ ∈ w.Θ b, L b θ), mul_ne_zero hu hz, ?_, ?_⟩
  · refine ⟨fun b θ => z⁻¹ * L b θ, ?_, by simp_rw [Finset.mul_sum]⟩
    intro b hb θ hθ
    have hterm : w.testTerm (slidingTest n s i) b θ =
        (fun ν => z⁻¹ * w.factorialTerm (i/s) (i%s) b θ ν) := by
      funext ν
      have hi' : i/s*s + i%s = i := by rw [Nat.mul_comm, Nat.div_add_mod]
      rw [← w.factorial_identity hn hs _ _ ha b hb θ hθ ν, hi']
      exact (inv_mul_cancel_left₀ hz _).symm
    rw [hterm]
    exact (hL b hb θ hθ).mul_left _
  · rw [he, mul_assoc u, mul_inv_cancel_left₀ hz]

end OddZetaCount.FixedSpan

#print axioms OddZetaCount.FixedSpan.slidingTest_kernel
#print axioms OddZetaCount.FixedSpan.ProbeNumerators.factorial_identity
#print axioms OddZetaCount.FixedSpan.factorial_probe_injective
