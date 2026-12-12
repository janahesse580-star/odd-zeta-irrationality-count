import OddZetaCount.ProbeBudget
import OddZetaCount.WindowLimit
import OddZetaCount.CountingTransfer

/-!
# From integer probes to the two numerical counting targets

The construction hypothesis concerns actual finite matrices. It requires a
height bound, small costs for the extra rows, and a bound on the sum of
the row exponents. The cutoff k is chosen after fixing the finite window
and the error tolerance. The matrix dimensions may depend on all of them.
-/

noncomputable section
set_option autoImplicit false
namespace OddZetaCount.FixedSpan

open Matrix Real Filter

/-- Finite determinant data, with the probe map kept separate from the
lattice basis. Injectivity is tested in the proof of the obstruction. -/
structure Probe where
  p : ℕ
  m : ℕ
  d : ℕ
  T : Matrix (Fin p) (Fin m) ℤ
  U : Matrix (Fin p) (Fin p) ℝ
  B : Matrix (Fin m) (Fin d) ℝ
  L : ℝ
  H : ℝ
  E : Fin p → ℝ
  detU : |U.det| = 1
  gram : (B * Bᵀ).det ≠ 0
  volume : √((B * Bᵀ).det) ≤ exp H
  change : ∀ i j, |U i j| ≤ exp L
  row : ∀ (i : Fin p) (z : Fin m → ℝ),
    (∑ j, (∑ k, z k * B k j) ^ 2) = 1 →
    |∑ k, (U * T.map (Int.castRingHom ℝ)) i k * z k| ≤ exp (E i)

def Probe.extra (w : Probe) : ℝ :=
  2 * w.L * ((w.p - w.m : ℕ) : ℝ) + log (Nat.factorial w.p : ℝ)

def Probe.rows (w : Probe) : ℝ :=
  ∑ i, (log 2 + max (w.E i) (-w.L))

/-- The scale a is the common positive normalization for all exponents. -/
def Probe.estimates (w : Probe) (cost gain ε : ℝ) : Prop :=
  ∃ a : ℝ, 0 < a ∧ w.H ≤ a * (cost + ε) ∧ w.extra ≤ a * ε ∧ w.rows ≤ a * (ε - gain)

theorem Probe.not_injective (w : Probe) {cost gain ε : ℝ}
    (hgap : cost + 3 * ε < gain) (hb : w.estimates cost gain ε) :
    ¬ Function.Injective w.T.mulVec := by
  intro hi
  have h := probe_budget_exp w.T w.U w.B w.L w.H w.E hi w.detU w.gram w.volume w.change w.row
  obtain ⟨a, ha, hH, hX, hR⟩ := hb
  have hsum : 0 ≤ w.H + w.extra + w.rows := by
    unfold Probe.extra Probe.rows
    linarith only [h]
  have hneg := mul_lt_mul_of_pos_left hgap ha
  linarith only [hsum, hH, hX, hR, hneg]

/-- This is the construction still needed from the original argument.
For a deficient count, produce an injective integer matrix satisfying
the three exponent estimates at each sufficiently large fixed window. -/
def ProbeConstruction (S : ℕ → Finset ℕ) (γ V : ℝ) : Prop :=
  ∀ r β : ℝ, 0 < r → r < 1 → 0 < β →
    ∀ᶠ τ : ℕ in atTop, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ k : ℕ in atTop, ¬ FiniteBound S γ (cutoff β k) k →
        ∃ w : Probe, Function.Injective w.T.mulVec ∧
          w.estimates (spanCost V β τ) (spanGain r τ) ε

theorem ProbeConstruction.feasible {S : ℕ → Finset ℕ} {γ V : ℝ}
    (hc : ProbeConstruction S γ V) : FeasibleBound S γ V := by
  intro r β hr hr' hb hF
  obtain ⟨τ, hτ, ht⟩ := ((eventual_span hr hr' hF).and (hc r β hr hr' hb)).exists
  let ε := (spanGain r τ - spanCost V β τ) / 4
  have he : 0 < ε := by unfold ε; linarith
  have hgap : spanCost V β τ + 3 * ε < spanGain r τ := by unfold ε; linarith
  filter_upwards [ht ε he] with k hk
  by_contra hbad
  obtain ⟨w, hi, hest⟩ := hk hbad
  exact w.not_injective hgap hest hi

theorem counting15_of_probes
    (hc : ProbeConstruction (capScales capPrimes15 capVal15) (gammaVal15 : ℝ)
      (Z15 ^ 2 / (gammaVal15 : ℝ) - W15Actual)) :
    MainCountingStatement (172553601 / 100000000 : ℝ) :=
  fifteenPrime_counting_of_feasibleBound hc.feasible

open Round50 in
theorem counting8_of_probes
    (hc : ProbeConstruction (capScales capPrimes8 capVal8) (gammaVal8 : ℝ)
      (Z8 ^ 2 / (gammaVal8 : ℝ) - W8Actual)) :
    MainCountingStatement (1730833924012 / 1000000000000 : ℝ) :=
  counting_of_feasibleBound hc.feasible

end OddZetaCount.FixedSpan
