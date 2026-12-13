import OddZetaCount.ProbeZero
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-!
# Discrete partial fractions give the vertical jets of the Cauchy transform

An exact resolvent recurrence and a summable majorant suffice for every
order. The real poles of the measure are separated from the probe nodes
when every phase lies strictly between zero and one.
-/

noncomputable section
set_option autoImplicit false
namespace OddZetaCount.FixedSpan

open Polynomial Filter Topology

def poleTerm (a x : ℝ) (d : ℕ) (y : ℝ) : ℂ :=
  1 / (((x : ℂ) - a)^d * ((a : ℂ) + Complex.I * y - x))

private lemma gap_le_norm (a x y : ℝ) :
    |x - a| ≤ ‖(a : ℂ) + Complex.I * y - x‖ := by
  rw [abs_sub_comm]
  simpa using Complex.abs_re_le_norm ((a : ℂ) + Complex.I * y - x)

private lemma poleTerm_bound {a x δ : ℝ} (hδ : 0 < δ) (hx : δ ≤ |x-a|) (d : ℕ) (y : ℝ) :
    ‖poleTerm a x d y‖ ≤ 1 / (δ^d * δ) := by
  unfold poleTerm
  rw [norm_div, norm_one, norm_mul, norm_pow, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs]
  exact one_div_le_one_div_of_le (by positivity)
    (mul_le_mul (pow_le_pow_left₀ hδ.le hx d) (hx.trans (gap_le_norm a x y))
      hδ.le (by positivity))

private lemma poleTerm_cont {a x δ : ℝ} (hδ : 0 < δ) (hx : δ ≤ |x-a|) (d : ℕ) :
    Continuous (poleTerm a x d) := by
  have hn : (x : ℂ) - a ≠ 0 := by
    rw [← Complex.ofReal_sub]
    exact Complex.ofReal_ne_zero.mpr (abs_pos.mp (hδ.trans_le hx))
  exact continuous_const.div
    (continuous_const.mul ((continuous_const.add
      (continuous_const.mul Complex.continuous_ofReal)).sub continuous_const))
    (fun y => mul_ne_zero (pow_ne_zero _ hn)
      (norm_pos_iff.mp (hδ.trans_le (hx.trans (gap_le_norm a x y)))))

private lemma poleTerm_step {a x δ : ℝ} (hδ : 0 < δ) (hx : δ ≤ |x-a|) (d : ℕ) (y : ℝ) :
    poleTerm a x d y = poleTerm a x d 0 + Complex.I * y * poleTerm a x (d+1) y := by
  have h1 : (x : ℂ) - a ≠ 0 := by
    rw [← Complex.ofReal_sub]
    exact Complex.ofReal_ne_zero.mpr (abs_pos.mp (hδ.trans_le hx))
  have h2 : (a : ℂ) + Complex.I * y - x ≠ 0 :=
    norm_pos_iff.mp (hδ.trans_le (hx.trans (gap_le_norm a x y)))
  unfold poleTerm
  rw [Complex.ofReal_zero, mul_zero, add_zero, show (a : ℂ) - x = -((x : ℂ)-a) by ring]
  field_simp
  ring

def pairedTerm (w : ℂ) (a x : ℝ) (d : ℕ) (y : ℝ) : ℂ :=
  w * (poleTerm a x d y + poleTerm a (-x) d y)

def orbitJet (w : ℕ → ℂ) (x : ℕ → ℝ) (a : ℝ) (d : ℕ) (y : ℝ) : ℂ :=
  ∑' i, pairedTerm (w i) a (x i) d y

private lemma orbitJet_spec {w : ℕ → ℂ} {x : ℕ → ℝ} {a δ : ℝ}
    (hw : Summable (fun i => ‖w i‖)) (hδ : 0 < δ)
    (hx : ∀ i, δ ≤ |x i-a| ∧ δ ≤ |-x i-a|) (d : ℕ) :
    Continuous (orbitJet w x a d) ∧ ∀ y : ℝ, orbitJet w x a d y =
      orbitJet w x a d 0 + Complex.I * y * orbitJet w x a (d+1) y := by
  have hb (k i : ℕ) (y : ℝ) :
      ‖pairedTerm (w i) a (x i) k y‖ ≤ ‖w i‖ * (1 / (δ^k * δ) + 1 / (δ^k * δ)) := by
    unfold pairedTerm
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
      (add_le_add (poleTerm_bound hδ (hx i).1 k y) (poleTerm_bound hδ (hx i).2 k y)))
      (norm_nonneg _)
  have hs (k : ℕ) (y : ℝ) : Summable (fun i => pairedTerm (w i) a (x i) k y) :=
    .of_norm_bounded (hw.mul_right _) (fun i => hb k i y)
  constructor
  · exact continuous_tsum (fun i => continuous_const.mul
      ((poleTerm_cont hδ (hx i).1 d).add (poleTerm_cont hδ (hx i).2 d)))
      (hw.mul_right _) (hb d)
  · intro y
    unfold orbitJet
    rw [← tsum_mul_left, ← (hs d 0).tsum_add ((hs (d+1) y).mul_left _)]
    apply tsum_congr
    intro i
    unfold pairedTerm
    rw [poleTerm_step hδ (hx i).1 d y, poleTerm_step hδ (hx i).2 d y]
    ring

def gridPoint (n : ℕ) (θ : ℚ) (i : ℕ) : ℝ := i + (θ : ℝ) + (n : ℝ)/2

def gridWeight (n s : ℕ) (P : ℚ[X]) (θ : ℚ) (i : ℕ) : ℂ :=
  ((commonKernel n s ((i : ℝ) + θ) *
    (P.map (algebraMap ℚ ℝ)).eval (gridPoint n θ i) : ℝ) : ℂ)

/-- At y = 0 these are discrete paired partial fractions of order d+1. -/
def gridJet (n s : ℕ) (B : Finset ℕ) (Θ : ℕ → Finset ℚ) (P : ℕ → ℚ[X])
    (a : ℝ) (d : ℕ) (y : ℝ) : ℂ :=
  ∑ b ∈ B, ∑ θ ∈ Θ b, orbitJet (gridWeight n s (P b) θ) (gridPoint n θ) a d y

lemma gridJet_zero (n s : ℕ) (B : Finset ℕ) (Θ : ℕ → Finset ℚ) (P : ℕ → ℚ[X])
    (a y : ℝ) :
    gridJet n s B Θ P a 0 y = cauchyF n s B Θ P (a + Complex.I * y) := by
  simp only [gridJet, orbitJet, pairedTerm, poleTerm, pow_zero, one_mul,
    Complex.ofReal_neg, sub_neg_eq_add, gridWeight, gridPoint, cauchyF]

private lemma grid_gap (n j : ℕ) {θ : ℚ} (h0 : (0 : ℚ) < θ) (h1 : θ < 1)
    {a : ℝ} (ha : a = (n : ℝ)/2 + j ∨ a = -((n : ℝ)/2 + j)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i, δ ≤ |gridPoint n θ i - a| ∧ δ ≤ |-gridPoint n θ i - a| := by
  have h0' : (0 : ℝ) < θ := by exact_mod_cast h0
  have h1' : (θ : ℝ) < 1 := by exact_mod_cast h1
  let δ := min (θ : ℝ) (1 - θ)
  refine ⟨δ, lt_min h0' (by linarith), ?_⟩
  intro i
  have hd0 : δ ≤ (θ : ℝ) := min_le_left _ _
  have hd1 : δ ≤ 1 - (θ : ℝ) := min_le_right _ _
  have g : δ ≤ |gridPoint n θ i - ((n : ℝ)/2 + j)| := by
    unfold gridPoint
    by_cases h : j ≤ i
    · have hij : (j : ℝ) ≤ i := by exact_mod_cast h
      exact le_trans (by linarith) (le_abs_self _)
    · have hij : (i : ℝ) + 1 ≤ j := by exact_mod_cast (show i+1 ≤ j by omega)
      exact le_trans (by linarith) (neg_le_abs _)
  have g' : δ ≤ |gridPoint n θ i + ((n : ℝ)/2 + j)| := by
    unfold gridPoint
    refine le_trans ?_ (le_abs_self _)
    linarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) i, Nat.cast_nonneg (α := ℝ) j]
  rcases ha with rfl | rfl
  · refine ⟨g, ?_⟩
    rw [show -gridPoint n θ i - ((n : ℝ)/2 + j) =
        -(gridPoint n θ i + ((n : ℝ)/2 + j)) by ring, abs_neg]
    exact g'
  · refine ⟨by rwa [sub_neg_eq_add], ?_⟩
    rwa [neg_sub_neg, abs_sub_comm]

private lemma grid_weight_summable {n s D : ℕ} {P : ℚ[X]} {θ : ℚ}
    (hP : P.natDegree ≤ D) (hdeg : D + 2 ≤ (n+1)*s) (hθ : 0 < θ) :
    Summable (fun i => ‖gridWeight n s P θ i‖) := by
  have ht : (0 : ℝ) < θ := by exact_mod_cast hθ
  have hs := summable_kernel_poly_pow (m := 0) (n := n) (s := s) hP (by simpa using hdeg) ht
  refine hs.congr (fun i => ?_)
  have hk := (commonKernel_le_pow_inv n s (by positivity : 0 < (i : ℝ) + θ)).1
  rw [pow_zero, mul_one]
  unfold gridWeight gridPoint
  rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hk]

/-- Exact discrete vanishing implies vanishing to order s along the
imaginary direction. In particular the argument does not exchange a
derivative with a conditionally convergent sum. -/
theorem verticalZero_of_gridJet {n s D j : ℕ}
    (B : Finset ℕ) (Θ : ℕ → Finset ℚ) (P : ℕ → ℚ[X])
    (hθ : ∀ b ∈ B, ∀ θ ∈ Θ b, 0 < θ ∧ θ < 1)
    (hP : ∀ b ∈ B, (P b).natDegree ≤ D) (hdeg : D + 2 ≤ (n+1)*s)
    {a : ℝ} (ha : a = (n : ℝ)/2 + j ∨ a = -((n : ℝ)/2 + j))
    (hz : ∀ d < s, gridJet n s B Θ P a d 0 = 0) :
    verticalZero (cauchyF n s B Θ P) a s := by
  let G := gridJet n s B Θ P a
  have ho (b : ℕ) (hb : b ∈ B) (θ : ℚ) (ht : θ ∈ Θ b) (d : ℕ) :=
    let gap := grid_gap n j (hθ b hb θ ht).1 (hθ b hb θ ht).2 ha
    orbitJet_spec (grid_weight_summable (hP b hb) hdeg (hθ b hb θ ht).1)
      gap.choose_spec.1 gap.choose_spec.2 d
  have hc (d : ℕ) : Continuous (G d) :=
    continuous_finsetSum _ (fun b hb => continuous_finsetSum _ (fun θ ht => (ho b hb θ ht d).1))
  have step (d : ℕ) (hd : d < s) (y : ℝ) : G d y = Complex.I * y * G (d+1) y := by
    have he : G d y = G d 0 + Complex.I * y * G (d+1) y := by
      unfold G gridJet
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun b hb => Finset.sum_congr rfl
        (fun θ ht => (ho b hb θ ht d).2 y))
    rw [show G d 0 = 0 from hz d hd, zero_add] at he
    exact he
  have hpow (d : ℕ) (hd : d ≤ s) (y : ℝ) :
      G 0 y = (Complex.I * y)^d * G d y := by
    induction d with
    | zero => simp
    | succ d ih => rw [ih (by omega), step d hd y, pow_succ, ← mul_assoc]
  intro d hd
  have ht := ((hc d).tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  rw [show G d 0 = 0 from hz d hd] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hy' : (0 : ℝ) < y := hy
  have hiy : Complex.I * (y : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (by exact_mod_cast hy'.ne')
  rw [← gridJet_zero, show gridJet n s B Θ P a 0 y = _ from hpow d hd.le y,
    mul_div_cancel_left₀ _ (pow_ne_zero _ hiy)]

private lemma poleTerm_reflect (a x : ℝ) (d : ℕ) :
    poleTerm (-a) (-x) d 0 = (-1 : ℂ)^(d+1) * poleTerm a x d 0 := by
  unfold poleTerm
  simp only [Complex.ofReal_neg, Complex.ofReal_zero, mul_zero, add_zero]
  rw [show -(x : ℂ) - -a = -1 * ((x : ℂ)-a) by ring,
    show -(a : ℂ) - -x = -1 * ((a : ℂ)-x) by ring, mul_pow, pow_succ]
  simp only [div_eq_mul_inv, mul_inv, ← inv_pow, inv_neg, inv_one]
  ring

lemma gridJet_reflect (n s : ℕ) (B : Finset ℕ) (Θ : ℕ → Finset ℚ) (P : ℕ → ℚ[X])
    (a : ℝ) (d : ℕ) : gridJet n s B Θ P (-a) d 0 =
      (-1 : ℂ)^(d+1) * gridJet n s B Θ P a d 0 := by
  unfold gridJet orbitJet
  simp_rw [Finset.mul_sum, ← tsum_mul_left]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun θ _ => tsum_congr fun i => ?_
  let x := gridPoint n θ i
  have h := poleTerm_reflect a (-x) d
  rw [neg_neg] at h
  unfold pairedTerm
  rw [poleTerm_reflect, h]
  ring

/-- Input for a single nonzero vector of the lattice. All constraints
here are finite polynomial, phase, degree and common-root conditions. -/
structure ProbeNumerators (n s H : ℕ) where
  B : Finset ℕ
  Θ : ℕ → Finset ℚ
  P : ℕ → ℚ[X]
  D : ℕ
  k : ℕ
  S : Fin k → ℚ[X]
  R : Finset ℚ
  θ₀ : ℚ
  range : ∀ b ∈ B, ∀ θ ∈ Θ b, 0 < θ ∧ θ < 1
  sym : ∀ b ∈ B, ∀ θ ∈ Θ b, 1 - θ ∈ Θ b
  degree : ∀ b ∈ B, (P b).natDegree ≤ D
  evenP : ∀ b ∈ B, (P b).comp (-X) = P b
  lin : LinearIndependent ℚ S
  basisDegree : ∀ i, (S i).natDegree ≤ D
  span : ∀ b ∈ B, ∃ c : Fin k → ℚ, P b = ∑ i : Fin k, C (c i) * S i
  roots : ∀ x ∈ R, ∃ c : Fin k → ℚ, c ≠ 0 ∧ ∀ r : Fin (k+1),
    (∑ i : Fin k, C (c i) * S i).eval (x + (r.val : ℚ)) = 0
  mem : θ₀ ∈ B.biUnion Θ
  active : aggregatePoly B Θ P θ₀ ≠ 0
  summable : D + 2 ≤ (n+1) * s
  window : k * D - R.card + k * (2*s + 2 * (B.biUnion Θ).card) ≤ 2*s*(H-k)

variable {n s H : ℕ}

/-- The (i,d) entry is a sum of paired fractions at the i-th center
with denominator powers d+1. -/
def ProbeNumerators.jet (w : ProbeNumerators n s H) (i d : ℕ) : ℂ :=
  gridJet n s w.B w.Θ w.P ((n : ℝ)/2 + i) d 0

theorem ProbeNumerators.exists_nonzero_jet (w : ProbeNumerators n s H)
    (hn : Even n) (hn0 : 0 < n) (hs : Odd s) (hs2 : 2 ≤ s) :
    ∃ i ∈ Finset.Icc 1 H, ∃ d < s, w.jet i d ≠ 0 := by
  obtain ⟨i, hi, hne⟩ := cauchy_window_nonzero hn hn0 hs hs2 w.B w.Θ w.P
    (fun b hb t ht => ⟨(w.range b hb t ht).1, (w.range b hb t ht).2.le⟩)
    (fun b hb t ht _ => w.sym b hb t ht) w.degree w.evenP w.S w.lin w.basisDegree w.span
    w.R w.roots w.mem w.active w.summable w.window
  refine ⟨i, hi, ?_⟩
  by_contra! hzero
  apply hne
  constructor
  · exact verticalZero_of_gridJet (j := i) w.B w.Θ w.P w.range w.degree w.summable
      (Or.inl rfl) hzero
  · refine verticalZero_of_gridJet (j := i) w.B w.Θ w.P w.range w.degree w.summable
      (Or.inr rfl) (fun d hd => ?_)
    rw [gridJet_reflect, show gridJet n s w.B w.Θ w.P ((n : ℝ)/2 + i) d 0 = 0 from hzero d hd,
      mul_zero]

end OddZetaCount.FixedSpan

#print axioms OddZetaCount.FixedSpan.verticalZero_of_gridJet
#print axioms OddZetaCount.FixedSpan.ProbeNumerators.exists_nonzero_jet
