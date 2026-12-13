import OddZetaCount.ProbeZero

/-!
# The prefix basis for the sliding factorial windows

Use the centered variable x=t+n/2 without dividing by n. Each pole and
each numerator node is repeated s times. The proper fractions in this
basis span the paired principal parts needed by the Cauchy jets, even
when a later numerator node coincides with an earlier pole.
-/

noncomputable section
set_option autoImplicit false
namespace OddZetaCount.FixedSpan
open Polynomial

def nodeProduct (p : ℕ → ℂ) (i : ℕ) : ℂ[X] :=
  ∏ j ∈ Finset.range i, (X - C (p j))

lemma nodeProduct_succ (p : ℕ → ℂ) (i : ℕ) :
    nodeProduct p (i+1) = nodeProduct p i * (X - C (p i)) :=
  Finset.prod_range_succ _ _

lemma nodeProduct_degree (p : ℕ → ℂ) (i : ℕ) :
    (nodeProduct p i).natDegree = i := by
  unfold nodeProduct
  rw [natDegree_prod_of_monic (s := Finset.range i)
    (f := fun j => X - C (p j)) (fun _ _ => monic_X_sub_C _)]
  simp

lemma nodeProduct_nonzero (p : ℕ → ℂ) (i : ℕ) (z : ℂ)
    (hz : ∀ j < i, z ≠ p j) :
    (nodeProduct p i).eval z ≠ 0 := by
  unfold nodeProduct
  change evalRingHom z _ ≠ 0
  rw [map_prod]
  refine Finset.prod_ne_zero_iff.mpr ?_
  intro j hj
  change (X - C (p j)).eval z ≠ 0
  rw [eval_sub, eval_X, eval_C]
  exact sub_ne_zero.mpr (hz j (Finset.mem_range.mp hj))

def windowFraction (p q : ℕ → ℂ) (i : ℕ) (z : ℂ) : ℂ :=
  (nodeProduct q i).eval z / (nodeProduct p (i+1)).eval z

/-- Extract the newest pole by evaluating the numerator at that pole.
One linear factor cancels and the remaining fraction is proper. -/
lemma strip_window_pole (p q : ℕ → ℂ) (i : ℕ)
    (hsep : ∀ j < i, p i ≠ q j)
    (A : ℂ[X]) (hA : A.natDegree ≤ i) :
    ∃ (c : ℂ) (B : ℂ[X]), (B = 0 ∨ B.natDegree < i) ∧
      ∀ z : ℂ, z ≠ p i →
        A.eval z / (nodeProduct p (i+1)).eval z =
          c * windowFraction p q i z + B.eval z / (nodeProduct p i).eval z := by
  let c := A.eval (p i) / (nodeProduct q i).eval (p i)
  have hc : (A - C c * nodeProduct q i).eval (p i) = 0 := by
    rw [eval_sub, eval_mul, eval_C, div_mul_cancel₀ _ (nodeProduct_nonzero q i (p i) hsep),
      sub_self]
  obtain ⟨B, hB⟩ := (Polynomial.dvd_iff_isRoot.mpr hc :
    X - C (p i) ∣ A - C c * nodeProduct q i)
  refine ⟨c, B, ?_, ?_⟩
  · by_cases h : B = 0
    · exact Or.inl h
    have hd : (A - C c * nodeProduct q i).natDegree ≤ i :=
      (natDegree_sub_le _ _).trans (max_le hA
        ((natDegree_C_mul_le _ _).trans (nodeProduct_degree q i).le))
    rw [hB, natDegree_mul (monic_X_sub_C _).ne_zero h, natDegree_X_sub_C] at hd
    exact Or.inr (by omega)
  · intro z hz
    have he := congrArg (fun T : ℂ[X] => T.eval z) hB
    simp only [eval_sub, eval_mul, eval_X, eval_C] at he
    unfold windowFraction
    rw [sub_eq_iff_eq_add.mp he, add_div, mul_div_assoc c, add_comm,
      nodeProduct_succ, eval_mul, eval_sub, eval_X, eval_C]
    rw [mul_comm _ (z - p i), mul_div_mul_left _ _ (sub_ne_zero.mpr hz)]

/-- An annihilation property closed under linear combinations on points
away from the poles extends from the rows to every proper fraction. -/
theorem window_fraction_span (p q : ℕ → ℂ)
    (hsep : ∀ i, ∀ j < i, p i ≠ q j)
    (W : (ℂ → ℂ) → Prop) (hz : W (fun _ => 0))
    (hlin : ∀ f g h : ℂ → ℂ, W f → W g → ∀ c : ℂ,
      (∀ z : ℂ, (∀ i, z ≠ p i) → h z = c * f z + g z) → W h)
    (l : ℕ) (hrows : ∀ i < l, W (windowFraction p q i)) :
    ∀ A : ℂ[X], A = 0 ∨ A.natDegree < l →
      W (fun z => A.eval z / (nodeProduct p l).eval z) := by
  induction l with
  | zero =>
    intro A hA
    have : A = 0 := hA.resolve_right (Nat.not_lt_zero _)
    simpa [this] using hz
  | succ i ih =>
    intro A hA
    have hdeg : A.natDegree ≤ i := by
      rcases hA with rfl | h
      · simp
      · omega
    obtain ⟨c, B, hB, he⟩ := strip_window_pole p q i (hsep i) A hdeg
    exact hlin _ _ _ (hrows i (Nat.lt_succ_self i))
      (ih (fun j hj => hrows j (by omega)) B hB) c (fun z h => he z (h i))

def slidingPole (n s i : ℕ) : ℂ := -((n : ℂ)/2 + ((i / s : ℕ) : ℂ) + 1)

def slidingNode (n s i : ℕ) : ℂ := (n : ℂ)/2 - ((i / s : ℕ) : ℂ)

def slidingTest (n s i : ℕ) : ℂ → ℂ :=
  windowFraction (slidingPole n s) (slidingNode n s) i

lemma sliding_separation (n s i j : ℕ) (hji : j < i) :
    slidingPole n s i ≠ slidingNode n s j := by
  intro he
  have h := congrArg Complex.re he
  have hle : ((j / s : ℕ) : ℝ) ≤ ((i / s : ℕ) : ℝ) := by
    exact_mod_cast Nat.div_le_div_right hji.le
  simp [slidingPole, slidingNode, div_eq_mul_inv] at h
  linarith [Nat.cast_nonneg (α := ℝ) n]

lemma sliding_block (n s j a : ℕ) (ha : a ≤ s) (z : ℂ) :
    (nodeProduct (slidingPole n s) (j*s + a)).eval z =
    (nodeProduct (slidingPole n s) (j*s)).eval z *
      (z + ((n : ℂ)/2 + ((j+1 : ℕ) : ℂ)))^a := by
  induction a with
  | zero => simp
  | succ a ih =>
    have has : a < s := ha
    have hdiv : (j*s + a) / s = j := by
      rw [add_comm, Nat.add_mul_div_right _ _ (by omega : 0 < s), Nat.div_eq_of_lt has, zero_add]
    rw [← add_assoc, nodeProduct_succ, eval_mul, eval_sub, eval_X, eval_C,
      ih has.le, pow_succ, ← mul_assoc]
    simp [slidingPole, hdiv, add_assoc]
    left
    ring

/-- A functional vanishing on all s*H sliding rows vanishes on every
principal part at the H distinct poles, including repeated orders. -/
theorem sliding_span {n s H : ℕ}
    (W : (ℂ → ℂ) → Prop) (hz : W (fun _ => 0))
    (hlin : ∀ f g h : ℂ → ℂ, W f → W g → ∀ c : ℂ,
      (∀ z : ℂ, (∀ i, z ≠ slidingPole n s i) → h z = c * f z + g z) → W h)
    (hrows : ∀ i < H*s, W (slidingTest n s i))
    {j d : ℕ} (hj : j ∈ Finset.Icc 1 H) (hd : d < s) :
    W (fun z => 1 / (z + ((n : ℂ)/2 + j))^(d+1)) := by
  obtain ⟨hj1, hjH⟩ := Finset.mem_Icc.mp hj
  obtain _ | j := j
  · omega
  have hle : j*s + (d+1) ≤ H*s := by
    have he := Nat.mul_le_mul_right s hjH
    rw [Nat.succ_mul] at he
    omega
  have hw := window_fraction_span (slidingPole n s) (slidingNode n s)
    (sliding_separation n s) W hz hlin (j*s + (d+1))
    (fun i hi => hrows i (hi.trans_le hle))
    (nodeProduct (slidingPole n s) (j*s)) (Or.inr (by rw [nodeProduct_degree]; omega))
  refine hlin _ _ _ hw hz 1 ?_
  intro z hz'
  have hn := nodeProduct_nonzero (slidingPole n s) (j*s) z (fun i _ => hz' i)
  rw [one_mul, add_zero, sliding_block n s j (d+1) hd]
  exact (mul_div_mul_left 1 _ hn).symm.trans (by rw [mul_one])

end OddZetaCount.FixedSpan

#print axioms OddZetaCount.FixedSpan.window_fraction_span
#print axioms OddZetaCount.FixedSpan.sliding_span
