import OddZetaCount.ProbeMatrix
import OddZetaCount.WindowBasis

/-!
# Injectivity for the actual paired sliding fractions

The row identity is stated by sums over phases, using HasSum to record
ordinary convergence. No triangularity or independence assumption on
these fractions is needed.
-/

noncomputable section
set_option autoImplicit false
namespace OddZetaCount.FixedSpan
open Filter

variable {n s H : ℕ}

def ProbeNumerators.testTerm (w : ProbeNumerators n s H) (f : ℂ → ℂ)
    (b : ℕ) (θ : ℚ) (ν : ℕ) : ℂ :=
  let x := (gridPoint n θ ν : ℂ)
  gridWeight n s (w.P b) θ ν * (f x + f (-x))

/-- The value of a paired rational row on this numerator tuple. -/
def ProbeNumerators.HasValue (w : ProbeNumerators n s H) (f : ℂ → ℂ) (z : ℂ) : Prop :=
  ∃ L : ℕ → ℚ → ℂ, (∀ b ∈ w.B, ∀ θ ∈ w.Θ b, HasSum (w.testTerm f b θ) (L b θ)) ∧
    (∑ b ∈ w.B, ∑ θ ∈ w.Θ b, L b θ) = z

private lemma grid_avoids_poles (n s : ℕ) (θ : ℚ) (hθ : 0 < θ ∧ θ < 1) (ν : ℕ) :
    (∀ i, (gridPoint n θ ν : ℂ) ≠ slidingPole n s i) ∧
    (∀ i, -(gridPoint n θ ν : ℂ) ≠ slidingPole n s i) := by
  have ht : 0 < (θ : ℝ) := by exact_mod_cast hθ.1
  have ht' : (θ : ℝ) < 1 := by exact_mod_cast hθ.2
  have he (i : ℕ) : slidingPole n s i =
      ((-((n : ℝ)/2 + ((i/s : ℕ) : ℝ) + 1) : ℝ) : ℂ) := by
    unfold slidingPole
    push_cast
    rfl
  constructor
  · intro i h
    rw [he, Complex.ofReal_inj] at h
    unfold gridPoint at h
    linarith [Nat.cast_nonneg (α := ℝ) ν, Nat.cast_nonneg (α := ℝ) n,
      Nat.cast_nonneg (α := ℝ) (i/s)]
  · intro i h
    rw [he, ← Complex.ofReal_neg, Complex.ofReal_inj] at h
    unfold gridPoint at h
    by_cases hν : ν ≤ i/s
    · linarith [show (ν : ℝ) ≤ ((i/s : ℕ) : ℝ) by exact_mod_cast hν]
    · have h' : ((i/s : ℕ) : ℝ) + 1 ≤ ν := by
        exact_mod_cast (show i/s + 1 ≤ ν by omega)
      linarith

lemma ProbeNumerators.value_zero (w : ProbeNumerators n s H) :
    w.HasValue (fun _ => 0) 0 := by
  refine ⟨fun _ _ => 0, ?_, by simp⟩
  intro b hb θ hθ
  have he : w.testTerm (fun _ => 0) b θ = (fun _ => 0) := by
    funext i
    simp [ProbeNumerators.testTerm]
  rw [he]
  exact hasSum_zero

lemma ProbeNumerators.value_linear (w : ProbeNumerators n s H)
    (f g h : ℂ → ℂ) (hf : w.HasValue f 0) (hg : w.HasValue g 0) (c : ℂ)
    (he : ∀ z : ℂ, (∀ i, z ≠ slidingPole n s i) → h z = c * f z + g z) :
    w.HasValue h 0 := by
  obtain ⟨L, hl, hL⟩ := hf
  obtain ⟨R, hr, hR⟩ := hg
  refine ⟨fun b θ => c * L b θ + R b θ, ?_, ?_⟩
  · intro b hb θ hθ
    have ht := ((hl b hb θ hθ).mul_left c).add (hr b hb θ hθ)
    have ht' : w.testTerm h b θ = (fun i => c * w.testTerm f b θ i) + w.testTerm g b θ := by
      funext ν
      obtain ⟨hx, hx'⟩ := grid_avoids_poles n s θ (w.range b hb θ hθ) ν
      simp only [Pi.add_apply, testTerm, he _ hx, he _ hx']
      ring
    rw [ht']
    exact ht
  · simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hL, hR, mul_zero, add_zero]

lemma ProbeNumerators.zero_jet_of_principal (w : ProbeNumerators n s H) (j d : ℕ)
    (h : w.HasValue (fun z => 1 / (z + ((n : ℂ)/2 + j))^(d+1)) 0) :
    w.jet j d = 0 := by
  obtain ⟨L, hL, hzero⟩ := h
  have hp (b : ℕ) (hb : b ∈ w.B) (θ : ℚ) (ht : θ ∈ w.Θ b) :
      orbitJet (gridWeight n s (w.P b) θ) (gridPoint n θ) ((n : ℝ)/2 + j) d 0 =
        (-1 : ℂ)^d * L b θ := by
    rw [← (hL b hb θ ht).tsum_eq, ← tsum_mul_left]
    unfold orbitJet
    apply tsum_congr
    intro i
    rw [pairedTerm_principal_part]
    unfold testTerm
    push_cast
    ring
  unfold jet gridJet
  rw [← mul_zero ((-1 : ℂ)^d), ← hzero, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun θ ht => hp b hb θ ht

/-- The paired sliding fractions detect every numerator tuple meeting
the finite constraints. In this theorem no probe matrix occurs. -/
theorem ProbeNumerators.sliding_nonvanishing (w : ProbeNumerators n s H)
    (hn : Even n) (hn0 : 0 < n) (hs : Odd s) (hs2 : 2 ≤ s) :
    ∃ i < H*s, ¬ w.HasValue (slidingTest n s i) 0 := by
  by_contra! hzero
  obtain ⟨j, hj, d, hd, hne⟩ := w.exists_nonzero_jet hn hn0 hs hs2
  exact hne (w.zero_jet_of_principal j d
    (sliding_span (fun f => w.HasValue f 0) w.value_zero w.value_linear hzero hj hd))

/-- The matrix identity uses the actual paired sliding fractions, up to
nonzero row scalings. Its injectivity now follows from the numerator
constraints without any other hypothesis on its rank. -/
theorem sliding_probe_injective {m p : ℕ} (T : Matrix (Fin p) (Fin m) ℤ)
    (hn : Even n) (hn0 : 0 < n) (hs : Odd s) (hs2 : 2 ≤ s)
    (hrows : ∀ v : Fin m → ℤ, v ≠ 0 → ∃ w : ProbeNumerators n s H,
      ∀ i < H*s, ∃ (r : Fin p) (u z : ℂ), u ≠ 0 ∧
        w.HasValue (slidingTest n s i) z ∧ ((T.mulVec v r : ℤ) : ℂ) = u * z) :
    Function.Injective T.mulVec := by
  intro x y hxy
  by_contra hne
  obtain ⟨w, hw⟩ := hrows (x-y) (sub_ne_zero.mpr hne)
  obtain ⟨i, hi, hbad⟩ := w.sliding_nonvanishing hn hn0 hs hs2
  obtain ⟨r, u, z, hu, hz, he⟩ := hw i hi
  rw [Matrix.mulVec_sub, hxy, sub_self, Pi.zero_apply, Int.cast_zero] at he
  exact hbad (((mul_eq_zero.mp he.symm).resolve_left hu) ▸ hz)

end OddZetaCount.FixedSpan

#print axioms OddZetaCount.FixedSpan.ProbeNumerators.sliding_nonvanishing
#print axioms OddZetaCount.FixedSpan.sliding_probe_injective
