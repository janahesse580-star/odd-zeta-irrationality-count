import OddZetaCount.CapParameters
import OddZetaCount.NodeInterpolation
import OddZetaCount.CutoffSize
import OddZetaCount.ExceptionPadding
import OddZetaCount.ProbeTransfer

/-!
# Full-grid reduction with the actual exceptional indices

The rank dimension and the slope are no longer inputs. We extend only
the actual irrational indices, within the permitted odd range. After
Möbius inversion and interpolation, the remaining inputs concern the
aggregate prices and the realization of the integer probes.
-/

noncomputable section
set_option autoImplicit false
namespace OddZetaCount.Round50

open Filter Finset Polynomial FixedSpan RankAllocation

def scales (B : ℕ) := capScales capPrimes8 capVal8 B
def dim (B : ℕ) := retained (gammaVal8 : ℝ) B
def removed (B : ℕ) := (scales B).card - dim B
def variance : ℝ := Z8 ^ 2 / (gammaVal8 : ℝ) - W8Actual

/-- The three finite inequalities used in the rank-loss proof. -/
def PriceBounds (B : ℕ) (δ : ℝ) : Prop :=
  let S := scales B
  let w := fun m => (Nat.totient m : ℝ) / B
  0 ≤ δ ∧
  (∑ m ∈ S, w m) / 2 - δ ≤ ∑ m ∈ S, round50GreedyPrice B m ∧
  (1 - 1 / (3 : ℝ)) * ∑ m ∈ S, w m - δ ≤
    ∑ m ∈ S, capDirectPrice capPrimes8 capVal8 B 3 m ∧
  ∀ q : ℕ, 4 ≤ q → ∑ m ∈ S,
    max (w m - discount S capVal8 q m) 0 ≤ (∑ m ∈ S, w m) / q + δ

def LossBound (B : ℕ) (δ : ℝ) (idx : Fin (removed B) → ℕ) : Prop :=
  let S := scales B
  let Z := ∑ m ∈ S, (Nat.totient m : ℝ)
  ∀ R : ℕ → ℚ[X], Eliminates S idx R → (∃ m ∈ S, R m ≠ 0) →
    let J := S.filter (fun m => combinedPoly S R m ≠ 0)
    Z - ∑ d ∈ J, (Nat.totient d : ℝ) ≤
      Z / dim B * ((dim B : ℝ) - polynomialRank S R + 1) + B * δ

theorem eventual_loss :
    ∀ᶠ B : ℕ in atTop, ∀ δ : ℝ, PriceBounds B δ →
      ∀ idx : Fin (removed B) → ℕ, StrictMono idx → (∀ i, 0 < idx i) →
        LossBound B δ idx := by
  filter_upwards [eightPrime_scale_parameters.eventually_feasible, eventually_gt_atTop 0]
    with B hparam hB
  intro δ hprice idx hidx hexp
  obtain ⟨hu, hcard, hD⟩ := hparam
  obtain ⟨hδ, htwo, hthree, hhigh⟩ := hprice
  exact round50_rank_loss hB hu hδ hidx hexp
    (Nat.sub_add_cancel hcard) hD htwo hthree hhigh

/-- Data supplied to a fixed-span probe construction. -/
def Covers (k B : ℕ) (idx : Fin (removed B) → ℕ) : Prop :=
  StrictMono idx ∧ (∀ i, idx i ∈ oddIndicesUpTo (2*k+3)) ∧
    (∀ m ∈ oddIndicesUpTo (2*k+3), Irrational (riemannZeta (m : ℂ)).re → ∃ i, idx i = m) ∧
    ∃ D : ℕ, 0 < D ∧ ∀ m ∈ oddIndicesUpTo (2*k+3), m ∉ Set.range idx →
      ∃ z : ℤ, (D : ℝ) * (riemannZeta (m : ℂ)).re = z

theorem eventual_cover {β : ℝ} (hβ : 0 < β) :
    ∀ᶠ k : ℕ in atTop, ¬ FiniteBound scales (gammaVal8 : ℝ) (cutoff β k) k →
      ∃ idx : Fin (removed (cutoff β k)) → ℕ, Covers k (cutoff β k) idx := by
  filter_upwards [eventual_cutoff_le hβ] with k hk
  intro hbad
  have hsz : (scales (cutoff β k)).card ≤ k + 1 :=
    (capScales_card_le _ _ _).trans hk
  have he : oddZetaIrrationalCount (2 * k + 3) ≤ removed (cutoff β k) := by
    unfold FiniteBound at hbad
    unfold removed dim retained
    omega
  have hr : removed (cutoff β k) ≤ k + 1 := (Nat.sub_le _ _).trans hsz
  obtain ⟨idx, D, hmono, hidx, hcov, hD, hclear⟩ := exists_exception_padding_denominator he hr
  exact ⟨idx, hmono, hidx, hcov, D, hD, hclear⟩

/-- The outstanding analytic construction is separated from the finite
price inequalities and the exceptional-index count. -/
def RealizesProbes (err : ℕ → ℝ) : Prop :=
  ∀ r β : ℝ, 0 < r → r < 1 → 0 < β →
    ∀ᶠ τ : ℕ in atTop, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ k : ℕ in atTop,
        let B := cutoff β k
        ∀ idx : Fin (removed B) → ℕ, Covers k B idx → LossBound B (err B) idx →
          ∃ w : Probe, Function.Injective w.T.mulVec ∧
            w.estimates (spanCost variance β τ) (spanGain r τ) ε

theorem construction_of_prices {err : ℕ → ℝ}
    (hp : ∀ᶠ B : ℕ in atTop, PriceBounds B (err B))
    (hc : RealizesProbes err) :
    ProbeConstruction scales (gammaVal8 : ℝ) variance := by
  intro r β hr hr' hb
  filter_upwards [hc r β hr hr' hb] with τ ht
  intro ε he
  filter_upwards [ht ε he, eventual_cover hb, (cutoff_tendsto hb).eventually hp,
      (cutoff_tendsto hb).eventually eventual_loss] with k hk hcov hprice hl
  intro hbad
  obtain ⟨idx, hi⟩ := hcov hbad
  have hexp : ∀ i, 0 < idx i := by
    intro i
    have hm := (mem_oddIndicesUpTo.mp (hi.2.1 i)).1
    omega
  exact hk idx hi (hl _ hprice idx hi.1 hexp)

theorem counting_of_prices_and_probes {err : ℕ → ℝ}
    (hp : ∀ᶠ B : ℕ in atTop, PriceBounds B (err B))
    (hc : RealizesProbes err) :
    MainCountingStatement (1730833924012 / 1000000000000 : ℝ) :=
  counting8_of_probes (construction_of_prices hp hc)

end OddZetaCount.Round50
