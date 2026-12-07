import OddZetaCount.DirectedEuler
import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic

/-!
# Full-Grid Active-Orbit Rank Accounting, Cap Moments, and Ordered-Price Bounds

Formalizes Sections 4 and 4.1 of `advances/paper.tex`:
1. **Divisor-closed weighted cap scales** (`maskFactor`, `capScales`, `capScales_divisor_closed`,
   `totient_le_mul_maskFactor`, `capScales_totient_le`): the weighted cap
   `S_B = {2 ≤ m ≤ B : m * f_{M(m)} ≤ c * B}` is divisor-closed and enforces `φ(m) ≤ c * B`.
2. **Exact asymptotic cap moments** (`maskCount_div_tendsto`, `capScales_card_div_tendsto`,
   `capScales15_card_div_tendsto`, `fullGrid_totient_sum_tendsto`):
   - `|capScales capPrimes15 capVal15 B| / B → K15`,
   - `(∑ d ∈ Icc 2 B, φ(d)) / B^2 → 3 / π^2`.
3. **Full-grid unit-triangular transform, support-rank loss, and ordered-price bound (eq. (3))**:
   - `combinedPoly_ne_zero_of_ne_zero`: `P_d^♯ = ∑_{d ∣ m} P_m` is unit-triangular (`P ≠ 0 → P^♯ ≠ 0`).
   - `support_rank_loss_le`: `b_0 + h ≤ u - k`.
   - `high_support_rows_le_h`: triangular support independence modulo the elimination rows.
   - `ordered_price_weight_bound` (**eq. (3)**): for `0 ≤ μ ≤ λ`,
     `∑_{d ∈ lost} w d ≤ ∑_{d ∈ G_0} w d + λ b_0 + μ h + ∑_{d ∈ J} (w d - λ)_+ + ∑_{d ∈ E_0} (w d - μ)_+`.
4. **Exact 64-interval Bernstein rank certificate for all full grids (`S_B = {2..B}`)**:
   pure kernel-verified Bernstein positivity (`0` `native_decide`!) certifying the full-grid
   active-orbit loss envelope of `advances/checks/odd-zeta-count-all-full-grids-check.py`.
-/

noncomputable section
set_option autoImplicit false

namespace OddZetaCount

open Finset BigOperators Real Filter Topology Polynomial ArithmeticFunction

/-! ## Part 1: Divisor-Closed Weighted Cap Scales (`advances/paper.tex` §4.1) -/

/-- The conditioning mask factor `f_{M(m)} = ∏_{p ∈ P, p ∣ m} (1 - 1/p)` in `ℚ`. -/
def maskFactor (P : List ℕ) (m : ℕ) : ℚ :=
  ∏ p ∈ P.toFinset.filter (fun p => p ∣ m), (1 - 1 / (p : ℚ))

/-- The weighted cap scale set `S_B = {m ∈ {2..B} : m * f_{M(m)} ≤ c * B}`. -/
def capScales (P : List ℕ) (c : ℚ) (B : ℕ) : Finset ℕ :=
  (Finset.Icc 2 B).filter (fun m => (m : ℚ) * maskFactor P m ≤ c * (B : ℚ))

lemma maskFactor_pos {P : List ℕ} (hP : ∀ p ∈ P, 2 ≤ p) (m : ℕ) : 0 < maskFactor P m := by
  unfold maskFactor
  refine Finset.prod_pos (fun p hp => ?_)
  have hp2 : 2 ≤ p := hP p (List.mem_toFinset.mp (Finset.mem_filter.mp hp).1)
  have hpQ : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp2
  have h1 : 1 / (p : ℚ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hpQ
  linarith

/-- Helper: product of distinct primes dividing `q` divides `q`. -/
private lemma prod_primes_dvd {S : Finset ℕ} {q : ℕ}
    (hprime : ∀ p ∈ S, p.Prime) (hdvd : ∀ p ∈ S, p ∣ q) :
    (∏ p ∈ S, p) ∣ q := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert p s hps ih =>
    rw [Finset.prod_insert hps]
    have hp := hprime p (Finset.mem_insert_self _ _)
    have hs_prime : ∀ r ∈ s, r.Prime := fun r hr => hprime r (Finset.mem_insert_of_mem hr)
    have hcop : Nat.Coprime p (∏ r ∈ s, r) := by
      refine Nat.Coprime.prod_right (fun r hr => ?_)
      have hrp := hs_prime r hr
      exact (Nat.coprime_primes hp hrp).mpr (fun h => hps (h ▸ hr))
    exact hcop.mul_dvd_of_dvd_of_dvd (hdvd p (Finset.mem_insert_self _ _))
      (ih hs_prime (fun r hr => hdvd r (Finset.mem_insert_of_mem hr)))

/-- **Divisor closure of weighted cap scales** (`advances/paper.tex` §4.1):
if `m ∈ capScales P c B`, `d ∣ m`, and `2 ≤ d`, then `d ∈ capScales P c B`! -/
theorem capScales_divisor_closed {P : List ℕ} (hP : ∀ p ∈ P, p.Prime) {c : ℚ} {B m d : ℕ}
    (hm : m ∈ capScales P c B) (hdm : d ∣ m) (hd2 : 2 ≤ d) :
    d ∈ capScales P c B := by
  simp only [capScales, Finset.mem_filter, Finset.mem_Icc] at hm ⊢
  rcases hm with ⟨⟨hm2, hmB⟩, hcap⟩
  have hm_pos : 0 < m := by omega
  have hd_le_m : d ≤ m := Nat.le_of_dvd hm_pos hdm
  refine ⟨⟨hd2, hd_le_m.trans hmB⟩, ?_⟩
  -- Let `S_d = {p ∈ P : p ∣ d} ⊆ S_m = {p ∈ P : p ∣ m}`, and `D = S_m \ S_d`.
  let S_m := P.toFinset.filter (fun p => p ∣ m)
  let S_d := P.toFinset.filter (fun p => p ∣ d)
  have hsub : S_d ⊆ S_m := fun p hp => by
    simp only [S_d, S_m, Finset.mem_filter] at hp ⊢
    exact ⟨hp.1, hp.2.trans hdm⟩
  let D := S_m \ S_d
  rcases hdm with ⟨q, hmq⟩
  have hq_pos : 0 < q := by
    by_contra h0; push Not at h0
    have : q = 0 := by omega
    rw [this, mul_zero] at hmq; omega
  -- Every `p ∈ D` is prime, divides `m = d * q`, and does not divide `d`, hence divides `q`!
  have hD_prime : ∀ p ∈ D, p.Prime := fun p hp =>
    hP p (List.mem_toFinset.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).1)
  have hD_dvd : ∀ p ∈ D, p ∣ q := by
    intro p hp
    have hpm : p ∣ d * q := hmq ▸ (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2
    have hpd : ¬ p ∣ d := fun h => (Finset.mem_sdiff.mp hp).2
      (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).1, h⟩)
    exact ((hD_prime p hp).dvd_mul.mp hpm).resolve_left hpd
  have hprod_le_q : (∏ p ∈ D, p) ≤ q :=
    Nat.le_of_dvd hq_pos (prod_primes_dvd hD_prime hD_dvd)
  -- Now `d * maskFactor P d ≤ m * maskFactor P m` since `q * ∏_{p ∈ D} (1 - 1/p) ≥ ∏_{p ∈ D} (p - 1) ≥ 1`!
  have hfac_split : maskFactor P m = maskFactor P d * ∏ p ∈ D, (1 - 1 / (p : ℚ)) := by
    unfold maskFactor
    change ∏ p ∈ S_m, (1 - 1 / (p : ℚ)) = (∏ p ∈ S_d, (1 - 1 / (p : ℚ))) * ∏ p ∈ D, (1 - 1 / (p : ℚ))
    rw [← Finset.prod_sdiff hsub, mul_comm]
  have hq_prod_ge1 : (1 : ℚ) ≤ (q : ℚ) * ∏ p ∈ D, (1 - 1 / (p : ℚ)) := by
    have h1 : (∏ p ∈ D, (p : ℚ)) ≤ (q : ℚ) := by
      have : ((∏ p ∈ D, p : ℕ) : ℚ) ≤ (q : ℚ) := by exact_mod_cast hprod_le_q
      simpa using this
    have hprod_nonneg : (0 : ℚ) ≤ ∏ p ∈ D, (1 - 1 / (p : ℚ)) := by
      refine Finset.prod_nonneg (fun p hp => ?_)
      have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast (hD_prime p hp).two_le
      have : 1 / (p : ℚ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
      linarith
    calc
      (1 : ℚ) ≤ ∏ p ∈ D, ((p : ℚ) * (1 - 1 / (p : ℚ))) := by
          have hge1 : ∀ p ∈ D, (1 : ℚ) ≤ (p : ℚ) * (1 - 1 / (p : ℚ)) := by
            intro p hp
            have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast (hD_prime p hp).two_le
            have hp0 : (p : ℚ) ≠ 0 := by linarith
            have hrew : (p : ℚ) * (1 - 1 / (p : ℚ)) = (p : ℚ) - 1 := by field_simp
            linarith
          have aux : ∀ (T : Finset ℕ), (∀ p ∈ T, (1 : ℚ) ≤ (p : ℚ) * (1 - 1 / (p : ℚ))) →
              (1 : ℚ) ≤ ∏ p ∈ T, ((p : ℚ) * (1 - 1 / (p : ℚ))) := by
            intro T
            induction T using Finset.induction_on with
            | empty => intro _; simp
            | @insert a s ha ih =>
              intro hT
              rw [Finset.prod_insert ha]
              have h1a := hT a (Finset.mem_insert_self a s)
              have h1s := ih (fun p hp => hT p (Finset.mem_insert_of_mem hp))
              nlinarith
          exact aux D hge1
      _ = (∏ p ∈ D, (p : ℚ)) * ∏ p ∈ D, (1 - 1 / (p : ℚ)) := Finset.prod_mul_distrib
      _ ≤ (q : ℚ) * ∏ p ∈ D, (1 - 1 / (p : ℚ)) := mul_le_mul_of_nonneg_right h1 hprod_nonneg
  have hd_le_hm : (d : ℚ) * maskFactor P d ≤ (m : ℚ) * maskFactor P m := by
    rw [hfac_split, hmq]
    push_cast
    have hpos : (0 : ℚ) ≤ (d : ℚ) * maskFactor P d :=
      mul_nonneg (Nat.cast_nonneg d) (maskFactor_pos (fun p hp => (hP p hp).two_le) d).le
    calc
      (d : ℚ) * maskFactor P d
        = ((d : ℚ) * maskFactor P d) * 1 := (mul_one _).symm
      _ ≤ ((d : ℚ) * maskFactor P d) * ((q : ℚ) * ∏ p ∈ D, (1 - 1 / (p : ℚ))) :=
          mul_le_mul_of_nonneg_left hq_prod_ge1 hpos
      _ = (d : ℚ) * (q : ℚ) * (maskFactor P d * ∏ p ∈ D, (1 - 1 / (p : ℚ))) := by ring
  exact hd_le_hm.trans hcap

/-- For any positive integer `m` and prime list `P`, `φ(m) ≤ m * maskFactor P m`. -/
lemma totient_le_mul_maskFactor {P : List ℕ} (hP : ∀ p ∈ P, p.Prime) {m : ℕ} (hm : 0 < m) :
    (Nat.totient m : ℚ) ≤ (m : ℚ) * maskFactor P m := by
  rw [Nat.totient_eq_mul_prod_factors]
  have hsub : P.toFinset.filter (fun p => p ∣ m) ⊆ m.primeFactors := by
    intro p hp
    simp only [Finset.mem_filter] at hp
    exact Nat.mem_primeFactors.mpr ⟨hP p (List.mem_toFinset.mp hp.1), hp.2, hm.ne'⟩
  have hcast : ((m : ℚ) * ∏ p ∈ m.primeFactors, (1 - (p : ℚ)⁻¹)) =
      (m : ℚ) * ∏ p ∈ m.primeFactors, (1 - 1 / (p : ℚ)) := by
    simp_rw [one_div]
  rw [hcast]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg m)
  unfold maskFactor
  rw [← Finset.prod_sdiff hsub, mul_comm]
  have hle1 : ∏ p ∈ m.primeFactors \ P.toFinset.filter (fun p => p ∣ m), (1 - 1 / (p : ℚ)) ≤ 1 := by
    have hbd : ∀ p ∈ m.primeFactors \ P.toFinset.filter (fun p => p ∣ m),
        (0 : ℚ) ≤ 1 - 1 / (p : ℚ) ∧ 1 - 1 / (p : ℚ) ≤ 1 := by
      intro p hp
      have hp2 : (2 : ℚ) ≤ (p : ℚ) := by
        exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1).two_le
      have h1 : 1 / (p : ℚ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
      have h2 : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
      exact ⟨by linarith, by linarith⟩
    have aux : ∀ (T : Finset ℕ), (∀ p ∈ T, (0 : ℚ) ≤ 1 - 1 / (p : ℚ) ∧ 1 - 1 / (p : ℚ) ≤ 1) →
        ∏ p ∈ T, (1 - 1 / (p : ℚ)) ≤ 1 := by
      intro T
      induction T using Finset.induction_on with
      | empty => intro _; simp
      | @insert a s ha ih =>
        intro hT
        rw [Finset.prod_insert ha]
        have ha_bd := hT a (Finset.mem_insert_self a s)
        have hs_le := ih (fun p hp => hT p (Finset.mem_insert_of_mem hp))
        have hs_nonneg : (0 : ℚ) ≤ ∏ p ∈ s, (1 - 1 / (p : ℚ)) :=
          Finset.prod_nonneg (fun p hp => (hT p (Finset.mem_insert_of_mem hp)).1)
        nlinarith
    exact aux _ hbd
  have hpos : (0 : ℚ) ≤ ∏ p ∈ P.toFinset.filter (fun p => p ∣ m), (1 - 1 / (p : ℚ)) :=
    (maskFactor_pos (fun p hp => (hP p hp).two_le) m).le
  calc
    (∏ p ∈ P.toFinset.filter (fun p => p ∣ m), (1 - 1 / (p : ℚ))) *
        ∏ p ∈ m.primeFactors \ P.toFinset.filter (fun p => p ∣ m), (1 - 1 / (p : ℚ))
      ≤ (∏ p ∈ P.toFinset.filter (fun p => p ∣ m), (1 - 1 / (p : ℚ))) * 1 :=
        mul_le_mul_of_nonneg_left hle1 hpos
    _ = _ := mul_one _

/-- Every scale `m ∈ capScales P c B` has orbit weight `φ(m) ≤ c * B`. -/
theorem capScales_totient_le {P : List ℕ} (hP : ∀ p ∈ P, p.Prime) {c : ℚ} {B m : ℕ}
    (hm : m ∈ capScales P c B) :
    (Nat.totient m : ℝ) ≤ (c : ℝ) * (B : ℝ) := by
  simp only [capScales, Finset.mem_filter, Finset.mem_Icc] at hm
  have h1 : (Nat.totient m : ℚ) ≤ c * (B : ℚ) :=
    (totient_le_mul_maskFactor hP (by omega)).trans hm.2
  have hR := (Rat.cast_le (K := ℝ)).mpr h1
  simpa using hR

/-! ## Part 2: Exact Asymptotic Cap Density `|capScales B| / B → K_*` and Full-Grid `Z_* = 3 / π²` -/

/-- Exact divisibility count in `{1..X}` for multiples of `q` coprime to `R` (squarefree `R`):
`#{m ∈ Icc 1 X : q ∣ m ∧ Nat.Coprime m R} / B → t / q * ∏_{p ∈ R_primes} (1 - 1/p)` when `X = ⌊t B⌋`. -/
lemma mask_multiples_card_div_tendsto {P M : Finset ℕ} (hMP : M ⊆ P) (hP : ∀ p ∈ P, p.Prime)
    {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun B : ℕ =>
      (((Finset.Icc 1 (Nat.floor (t * (B : ℝ)))).filter
        (fun m => ∀ p ∈ P, p ∣ m ↔ p ∈ M)).card : ℝ) / (B : ℝ))
      atTop (nhds (t * (∏ p ∈ M, (1 / (p : ℝ))) * ∏ p ∈ P \ M, (1 - 1 / (p : ℝ)))) := by
  let Q : ℕ := ∏ p ∈ M, p
  let S : Finset ℕ := P \ M
  have hQ_pos : 0 < Q := Finset.prod_pos (fun p hp => (hP p (hMP hp)).pos)
  -- Inclusion-exclusion over subsets `E ⊆ S`!
  have hcard_eq : ∀ X : ℕ,
      (((Finset.Icc 1 X).filter (fun m => ∀ p ∈ P, p ∣ m ↔ p ∈ M)).card : ℝ) =
      ∑ E ∈ S.powerset, ((-1 : ℝ) ^ E.card) * ((X / (Q * ∏ p ∈ E, p) : ℕ) : ℝ) := by
    intro X
    -- Rewrite indicator `[∀ p ∈ P, p ∣ m ↔ p ∈ M]` as `[Q ∣ m] * ∏_{p ∈ S} (1 - [p ∣ m])`!
    have hfilt : ∀ m ∈ Finset.Icc 1 X,
        (if (∀ p ∈ P, p ∣ m ↔ p ∈ M) then (1 : ℝ) else 0) =
        (if Q ∣ m then (1 : ℝ) else 0) * ∏ p ∈ S, (1 - if p ∣ m then (1 : ℝ) else 0) := by
      intro m _
      by_cases hQ : Q ∣ m
      · have hM_all : ∀ p ∈ M, p ∣ m := fun p hp =>
          (Finset.dvd_prod_of_mem _ hp).trans hQ
        by_cases hS_none : ∀ p ∈ S, ¬ p ∣ m
        · have hall : ∀ p ∈ P, p ∣ m ↔ p ∈ M := by
            intro p hp
            constructor
            · intro hpm
              by_contra hpM
              exact hS_none p (Finset.mem_sdiff.mpr ⟨hp, hpM⟩) hpm
            · exact hM_all p
          rw [ite_eq_left hall, ite_eq_left hQ, one_mul]
          symm
          exact Finset.prod_eq_one (fun p hp => by simp [hS_none p hp])
        · push Not at hS_none
          rcases hS_none with ⟨p₀, hp₀S, hp₀m⟩
          have hnot : ¬ (∀ p ∈ P, p ∣ m ↔ p ∈ M) := by
            intro hall
            exact (Finset.mem_sdiff.mp hp₀S).2 ((hall p₀ (Finset.mem_sdiff.mp hp₀S).1).mp hp₀m)
          rw [ite_eq_right hnot, ite_eq_left hQ, one_mul]
          symm
          exact Finset.prod_eq_zero hp₀S (by simp [hp₀m])
      · have hnot : ¬ (∀ p ∈ P, p ∣ m ↔ p ∈ M) := by
          intro hall
          exact hQ (prod_primes_dvd (fun p hp => hP p (hMP hp)) (fun p hp => (hall p (hMP hp)).mpr hp))
        rw [ite_eq_right hnot, ite_eq_right hQ, zero_mul]
    -- Expand `∏_{p ∈ S} (1 - [p ∣ m]) = ∑_{E ⊆ S} (-1)^|E| * [∏_{p ∈ E} p ∣ m]`!
    have hexp : ∀ m ∈ Finset.Icc 1 X,
        (if Q ∣ m then (1 : ℝ) else 0) * ∏ p ∈ S, (1 - if p ∣ m then (1 : ℝ) else 0) =
        ∑ E ∈ S.powerset, ((-1 : ℝ) ^ E.card) * (if (Q * ∏ p ∈ E, p) ∣ m then (1 : ℝ) else 0) := by
      intro m _
      have hprod_sum : ∏ p ∈ S, ((-(if p ∣ m then (1 : ℝ) else 0)) + 1) =
          ∑ E ∈ S.powerset, ∏ p ∈ E, (-(if p ∣ m then (1 : ℝ) else 0)) := by
        simpa using (Finset.prod_add (fun p : ℕ => -(if p ∣ m then (1 : ℝ) else 0)) (fun _ => (1 : ℝ)) S)
      have hsub_rew : ∏ p ∈ S, (1 - if p ∣ m then (1 : ℝ) else 0) =
          ∑ E ∈ S.powerset, ((-1 : ℝ) ^ E.card) * (if (∏ p ∈ E, p) ∣ m then (1 : ℝ) else 0) := by
        have h1 : ∏ p ∈ S, (1 - if p ∣ m then (1 : ℝ) else 0) =
            ∏ p ∈ S, ((-(if p ∣ m then (1 : ℝ) else 0)) + 1) :=
          Finset.prod_congr rfl (fun _ _ => by ring)
        rw [h1, hprod_sum]
        refine Finset.sum_congr rfl (fun E hE => ?_)
        have hE_sub : E ⊆ S := Finset.mem_powerset.mp hE
        have hneg : ∏ p ∈ E, (-(if p ∣ m then (1 : ℝ) else 0)) =
            ((-1 : ℝ) ^ E.card) * ∏ p ∈ E, (if p ∣ m then (1 : ℝ) else 0) := by
          rw [Finset.prod_neg]
        rw [hneg]
        congr 1
        by_cases hEdvd : (∏ p ∈ E, p) ∣ m
        · rw [ite_eq_left hEdvd]
          exact Finset.prod_eq_one (fun p hp => by rw [ite_eq_left ((Finset.dvd_prod_of_mem _ hp).trans hEdvd)])
        · rw [ite_eq_right hEdvd]
          have hex : ∃ p ∈ E, ¬ p ∣ m := by
            by_contra hall; push Not at hall
            exact hEdvd (prod_primes_dvd (fun p hp => hP p (Finset.mem_sdiff.mp (hE_sub hp)).1) hall)
          rcases hex with ⟨p₀, hp₀E, hp₀n⟩
          exact Finset.prod_eq_zero hp₀E (ite_eq_right hp₀n)
      rw [hsub_rew, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun E hE => ?_)
      have hE_sub : E ⊆ S := Finset.mem_powerset.mp hE
      have hcop : Nat.Coprime Q (∏ p ∈ E, p) := by
        refine Nat.Coprime.prod_left (fun p hp => Nat.Coprime.prod_right (fun q hq => ?_))
        have hqp := hP q (Finset.mem_sdiff.mp (hE_sub hq)).1
        have hpp := hP p (hMP hp)
        exact (Nat.coprime_primes hpp hqp).mpr (fun h => (Finset.mem_sdiff.mp (hE_sub hq)).2 (h ▸ hp))
      by_cases hQ : Q ∣ m <;> by_cases hE' : (∏ p ∈ E, p) ∣ m
      · rw [ite_eq_left hQ, ite_eq_left hE', ite_eq_left (hcop.mul_dvd_of_dvd_of_dvd hQ hE')]; ring
      · have hnot : ¬ (Q * ∏ p ∈ E, p) ∣ m := fun h => hE' ((dvd_mul_left _ _).trans h)
        rw [ite_eq_left hQ, ite_eq_right hE', ite_eq_right hnot]; ring
      · have hnot : ¬ (Q * ∏ p ∈ E, p) ∣ m := fun h => hQ ((dvd_mul_right _ _).trans h)
        rw [ite_eq_right hQ, ite_eq_left hE', ite_eq_right hnot]; ring
      · have hnot : ¬ (Q * ∏ p ∈ E, p) ∣ m := fun h => hQ ((dvd_mul_right _ _).trans h)
        rw [ite_eq_right hQ, ite_eq_right hE', ite_eq_right hnot]; ring
    -- Sum over `m ∈ Icc 1 X` and count multiples of `D = Q * ∏_{p ∈ E} p` = `X / D`:
    have hsum_card : (((Finset.Icc 1 X).filter (fun m => ∀ p ∈ P, p ∣ m ↔ p ∈ M)).card : ℝ) =
        ∑ m ∈ Finset.Icc 1 X, (if (∀ p ∈ P, p ∣ m ↔ p ∈ M) then (1 : ℝ) else 0) := by
      rw [Finset.card_filter]; push_cast; rfl
    rw [hsum_card, Finset.sum_congr rfl (fun m hm => (hfilt m hm).trans (hexp m hm)), Finset.sum_comm]
    refine Finset.sum_congr rfl (fun E hE => ?_)
    rw [← Finset.mul_sum]
    congr 1
    have hE_sub : E ⊆ S := Finset.mem_powerset.mp hE
    set D : ℕ := Q * ∏ p ∈ E, p
    have hD_pos : 0 < D := Nat.mul_pos hQ_pos (Finset.prod_pos (fun p hp => (hP p (Finset.mem_sdiff.mp (hE_sub hp)).1).pos))
    have hmult_card : ((Finset.Icc 1 X).filter (fun m => D ∣ m)).card = X / D := by
      have hbij : (Finset.Icc 1 X).filter (fun m => D ∣ m) = (Finset.Icc 1 (X / D)).image (fun k => D * k) := by
        ext m; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
        constructor
        · rintro ⟨⟨hm1, hmX⟩, ⟨k, rfl⟩⟩
          refine ⟨k, ⟨?_, ?_⟩, rfl⟩
          · by_contra hk0; push Not at hk0; have hk_eq : k = 0 := by omega
            rw [hk_eq, mul_zero] at hm1; omega
          · exact (Nat.le_div_iff_mul_le hD_pos).mpr (by rw [mul_comm]; exact hmX)
        · rintro ⟨k, ⟨hk1, hkX⟩, rfl⟩
          refine ⟨⟨by nlinarith, ?_⟩, dvd_mul_right D k⟩
          have := (Nat.le_div_iff_mul_le hD_pos).mp hkX
          linarith
      rw [hbij, Finset.card_image_of_injective _ (fun a b h => Nat.eq_of_mul_eq_mul_left hD_pos h)]
      simp [Nat.card_Icc]
    rw [← hmult_card, Finset.card_filter]
    push_cast; rfl
  -- Now divide by `B` and take `B → ∞` term by term over `E ∈ S.powerset`!
  have hterm_lim : ∀ E ∈ S.powerset,
      Tendsto (fun B : ℕ => ((-1 : ℝ) ^ E.card) *
          (((Nat.floor (t * (B : ℝ)) / (Q * ∏ p ∈ E, p) : ℕ) : ℝ) / (B : ℝ)))
        atTop (nhds (((-1 : ℝ) ^ E.card) * (t / ((Q * ∏ p ∈ E, p : ℕ) : ℝ)))) := by
    intro E hE
    have hE_sub : E ⊆ S := Finset.mem_powerset.mp hE
    set D : ℕ := Q * ∏ p ∈ E, p
    have hD_pos : 0 < D := Nat.mul_pos hQ_pos (Finset.prod_pos (fun p hp => (hP p (Finset.mem_sdiff.mp (hE_sub hp)).1).pos))
    have hDR : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD_pos
    apply Tendsto.const_mul
    -- Squeeze `t / D - 2 / B ≤ (⌊t B⌋ / D) / B ≤ t / D`:
    have hlo : Tendsto (fun B : ℕ => t / (D : ℝ) - 2 / (B : ℝ)) atTop (nhds (t / (D : ℝ))) := by
      simpa using (tendsto_const_nhds (x := t / (D : ℝ))).sub (tendsto_const_div_atTop_nhds_zero_nat 2)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℕ)] with B hB
      have hBR : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB
      have hfl : t * (B : ℝ) - 1 < (Nat.floor (t * (B : ℝ)) : ℝ) := by
        linarith [Nat.lt_floor_add_one (t * (B : ℝ))]
      have hdiv : ((Nat.floor (t * (B : ℝ)) : ℝ) / (D : ℝ)) - 1 < ((Nat.floor (t * (B : ℝ)) / D : ℕ) : ℝ) := by
        have hnat : Nat.floor (t * (B : ℝ)) < (Nat.floor (t * (B : ℝ)) / D + 1) * D := by
          have := Nat.div_add_mod (Nat.floor (t * (B : ℝ))) D
          have := Nat.mod_lt (Nat.floor (t * (B : ℝ))) hD_pos
          nlinarith
        have hcast : (Nat.floor (t * (B : ℝ)) : ℝ) < (((Nat.floor (t * (B : ℝ)) / D : ℕ) : ℝ) + 1) * (D : ℝ) := by
          exact_mod_cast hnat
        rw [sub_lt_iff_lt_add, div_lt_iff₀ hDR]; linarith
      have h1 : t * (B : ℝ) / (D : ℝ) - 2 ≤ ((Nat.floor (t * (B : ℝ)) / D : ℕ) : ℝ) := by
        have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD_pos
        have hstep : (t * (B : ℝ) - 1) / (D : ℝ) ≤ (Nat.floor (t * (B : ℝ)) : ℝ) / (D : ℝ) :=
          div_le_div_of_nonneg_right hfl.le hDR.le
        have h1D : 1 / (D : ℝ) ≤ 1 := (div_le_one hDR).mpr hD1
        linarith [show (t * (B : ℝ) - 1) / (D : ℝ) = t * (B : ℝ) / (D : ℝ) - 1 / (D : ℝ) by ring]
      have h2 := div_le_div_of_nonneg_right h1 hBR.le
      have hrew : (t * (B : ℝ) / (D : ℝ) - 2) / (B : ℝ) = t / (D : ℝ) - 2 / (B : ℝ) := by
        field_simp [hBR.ne', hDR.ne']
      linarith
    · filter_upwards [eventually_gt_atTop (0 : ℕ)] with B hB
      have hBR : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB
      have h1 : ((Nat.floor (t * (B : ℝ)) / D : ℕ) : ℝ) ≤ (Nat.floor (t * (B : ℝ)) : ℝ) / (D : ℝ) := by
        rw [le_div_iff₀ hDR]
        exact_mod_cast (by rw [mul_comm]; exact Nat.mul_div_le (Nat.floor (t * (B : ℝ))) D)
      have h2 : (Nat.floor (t * (B : ℝ)) : ℝ) / (D : ℝ) ≤ t * (B : ℝ) / (D : ℝ) :=
        div_le_div_of_nonneg_right (Nat.floor_le (by positivity)) hDR.le
      have h3 := div_le_div_of_nonneg_right (h1.trans h2) hBR.le
      have hrew : t * (B : ℝ) / (D : ℝ) / (B : ℝ) = t / (D : ℝ) := by field_simp [hBR.ne', hDR.ne']
      linarith
  have hsum_lim := tendsto_finsetSum S.powerset hterm_lim
  have hlimit_eq : ∑ E ∈ S.powerset, ((-1 : ℝ) ^ E.card) * (t / ((Q * ∏ p ∈ E, p : ℕ) : ℝ)) =
      t * (∏ p ∈ M, (1 / (p : ℝ))) * ∏ p ∈ S, (1 - 1 / (p : ℝ)) := by
    have hfactor : ∀ E ∈ S.powerset,
        ((-1 : ℝ) ^ E.card) * (t / ((Q * ∏ p ∈ E, p : ℕ) : ℝ)) =
        t * (∏ p ∈ M, (1 / (p : ℝ))) * ∏ p ∈ E, (-(1 / (p : ℝ))) := by
      intro E _
      push_cast
      rw [Finset.prod_neg, Finset.prod_div_distrib, Finset.prod_const_one,
          Finset.prod_div_distrib, Finset.prod_const_one]
      have hQ_eq : (Q : ℝ) = ∏ p ∈ M, (p : ℝ) := by dsimp [Q]; push_cast; rfl
      rw [hQ_eq]
      ring
    rw [Finset.sum_congr rfl hfactor, ← Finset.mul_sum]
    congr 1
    have hpa := Finset.prod_add (fun p : ℕ => -(1 / (p : ℝ))) (fun _ => (1 : ℝ)) S
    have hrew : ∏ p ∈ S, (-(1 / (p : ℝ)) + (1 : ℝ)) = ∏ p ∈ S, (1 - 1 / (p : ℝ)) :=
      Finset.prod_congr rfl (fun _ _ => by ring)
    rw [← hrew, hpa]
    refine Finset.sum_congr rfl (fun E _ => by simp)
  rw [hlimit_eq] at hsum_lim
  refine hsum_lim.congr (fun B => ?_)
  rw [hcard_eq (Nat.floor (t * (B : ℝ))), Finset.sum_div]
  refine Finset.sum_congr rfl (fun E _ => by ring)

/-- Exact equivalence between `rawMomentSum 0 ps 1 c` and the mask sum over `ps.toFinset.powerset`. -/
lemma rawMomentSum_zero_eq_powerset {ps : List ℕ} (hnd : ps.Nodup) (h2 : ∀ p ∈ ps, 2 ≤ p)
    {c : ℚ} (_hc : 0 < c) :
    ∀ {f_acc : ℚ}, 0 < f_acc →
      rawMomentSum 0 ps f_acc c =
        ∑ M ∈ ps.toFinset.powerset,
          (∏ p ∈ M, (1 / (p : ℚ))) * (∏ p ∈ ps.toFinset \ M, (1 - 1 / (p : ℚ))) *
            min 1 (c / (f_acc * ∏ p ∈ M, (1 - 1 / (p : ℚ)))) := by
  induction ps with
  | nil =>
    intro f_acc _
    simp [rawMomentSum]
  | cons p rest ih =>
    intro f_acc hf
    rw [List.nodup_cons] at hnd
    have hp : 2 ≤ p := h2 p (by simp)
    have hrest : ∀ q ∈ rest, 2 ≤ q := fun q hq => h2 q (by simp [hq])
    have hpQ : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (show 0 < p by omega)
    have hpm1 : (0 : ℚ) < ((p - 1 : ℕ) : ℚ) := by exact_mod_cast (show 0 < p - 1 by omega)
    have hfac_eq : ((p - 1 : ℕ) : ℚ) / (p : ℚ) = 1 - 1 / (p : ℚ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]; field_simp [hpQ.ne']
    have hfac_pos : 0 < ((p - 1 : ℕ) : ℚ) / (p : ℚ) := div_pos hpm1 hpQ
    have hp_not_mem : p ∉ rest.toFinset := by simpa using hnd.1
    dsimp [rawMomentSum]
    rw [ih hnd.2 hrest hf, ih hnd.2 hrest (mul_pos hf hfac_pos)]
    have hpset : (p :: rest).toFinset = insert p rest.toFinset := by simp
    rw [hpset, Finset.powerset_insert, Finset.sum_union]
    · rw [Finset.sum_image (fun A hA B hB hab => by
        have hpA : p ∉ A := fun h => hp_not_mem (Finset.mem_powerset.mp hA h)
        have hpB : p ∉ B := fun h => hp_not_mem (Finset.mem_powerset.mp hB h)
        have := congr_arg (fun s => s.erase p) hab
        simpa [Finset.erase_insert hpA, Finset.erase_insert hpB] using this)]
      rw [Finset.mul_sum, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl (fun M hM => ?_)
        have hMsub : M ⊆ rest.toFinset := Finset.mem_powerset.mp hM
        have hpM : p ∉ M := fun h => hp_not_mem (hMsub h)
        have hsdiff : insert p rest.toFinset \ M = insert p (rest.toFinset \ M) := by
          ext x; simp only [Finset.mem_sdiff, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | hx, hxM⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨hx, hxM⟩
          · rintro (rfl | ⟨hx, hxM⟩)
            · exact ⟨Or.inl rfl, hpM⟩
            · exact ⟨Or.inr hx, hxM⟩
        rw [hsdiff, Finset.prod_insert (by simp [hp_not_mem]), hfac_eq]
        ring
      · refine Finset.sum_congr rfl (fun M hM => ?_)
        have hMsub : M ⊆ rest.toFinset := Finset.mem_powerset.mp hM
        have hpM : p ∉ M := fun h => hp_not_mem (hMsub h)
        have hsdiff : insert p rest.toFinset \ insert p M = rest.toFinset \ M := by
          ext x; simp only [Finset.mem_sdiff, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | hx, hnot⟩
            · exact absurd (Or.inl rfl) hnot
            · exact ⟨hx, fun hxM => hnot (Or.inr hxM)⟩
          · rintro ⟨hx, hxM⟩
            exact ⟨Or.inr hx, by rintro (rfl | h); exact hp_not_mem hx; exact hxM h⟩
        rw [hsdiff, Finset.prod_insert hpM, Finset.prod_insert hpM, hfac_eq]
        have harg : f_acc * (1 - 1 / (p : ℚ)) * ∏ x ∈ M, (1 - 1 / (x : ℚ)) =
            f_acc * ((1 - 1 / (p : ℚ)) * ∏ x ∈ M, (1 - 1 / (x : ℚ))) := by ring
        rw [harg]; ring
    · rw [Finset.disjoint_left]
      intro M hM hMim
      rcases Finset.mem_image.mp hMim with ⟨A, _, rfl⟩
      exact hp_not_mem (Finset.mem_powerset.mp hM (Finset.mem_insert_self p A))

/-- **Exact asymptotic scale density of the 15-prime weighted cap** (`advances/paper.tex` §4.1):
`((capScales capPrimes15 capVal15 B).card : ℝ) / B → K15` as `B → ∞`! -/
theorem capScales15_card_div_tendsto :
    Tendsto (fun B : ℕ => ((capScales capPrimes15 capVal15 B).card : ℝ) / (B : ℝ))
      atTop (nhds K15) := by
  have hP_prime : ∀ p ∈ capPrimes15.toFinset, p.Prime := by
    intro p hp
    have hall : ∀ q ∈ capPrimes15, q.Prime := by decide
    exact hall p (List.mem_toFinset.mp hp)
  have hnd : capPrimes15.Nodup := by decide
  have hP2 : ∀ p ∈ capPrimes15, 2 ≤ p := by decide
  have hc_pos : (0 : ℚ) < capVal15 := by unfold capVal15; norm_num
  -- Partition `capScales capPrimes15 capVal15 B` by mask `M = {p ∈ P₁₅ : p ∣ m}`:
  let fOf : Finset ℕ → ℚ := fun M => ∏ p ∈ M, (1 - 1 / (p : ℚ))
  let tOf : Finset ℕ → ℚ := fun M => min 1 (capVal15 / fOf M)
  have hf_pos : ∀ M ∈ capPrimes15.toFinset.powerset, (0 : ℚ) < fOf M := by
    intro M hM
    refine Finset.prod_pos (fun p hp => ?_)
    have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast (hP_prime p (Finset.mem_powerset.mp hM hp)).two_le
    have : 1 / (p : ℚ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
    linarith
  -- For each mask `M`, the `m ∈ capScales` with mask `M` are `{m ∈ Icc 2 ⌊t_M * B⌋ : mask(m) = M}`!
  have hcard_part : ∀ B : ℕ,
      ((capScales capPrimes15 capVal15 B).card : ℝ) =
      ∑ M ∈ capPrimes15.toFinset.powerset,
        (((Finset.Icc 2 (Nat.floor ((tOf M : ℝ) * (B : ℝ)))).filter
          (fun m => ∀ p ∈ capPrimes15.toFinset, p ∣ m ↔ p ∈ M)).card : ℝ) := by
    intro B
    rw [← Nat.cast_sum]
    refine congrArg (Nat.cast (R := ℝ)) ?_
    have hdisj : Set.PairwiseDisjoint (capPrimes15.toFinset.powerset : Set (Finset ℕ))
        (fun M => (Finset.Icc 2 (Nat.floor ((tOf M : ℝ) * (B : ℝ)))).filter
          (fun m => ∀ p ∈ capPrimes15.toFinset, p ∣ m ↔ p ∈ M)) := by
      intro M₁ _ M₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro m h1 h2
      have h1' := (Finset.mem_filter.mp h1).2
      have h2' := (Finset.mem_filter.mp h2).2
      apply hne
      ext p
      constructor
      · intro hp1
        have hpP : p ∈ capPrimes15.toFinset := Finset.mem_powerset.mp ‹_› hp1
        exact (h2' p hpP).mp ((h1' p hpP).mpr hp1)
      · intro hp2
        have hpP : p ∈ capPrimes15.toFinset := Finset.mem_powerset.mp ‹_› hp2
        exact (h1' p hpP).mp ((h2' p hpP).mpr hp2)
    rw [← Finset.card_biUnion hdisj]
    refine congrArg Finset.card ?_
    ext m
    simp only [capScales, Finset.mem_filter, Finset.mem_Icc, Finset.mem_biUnion, Finset.mem_powerset]
    constructor
    · rintro ⟨⟨hm2, hmB⟩, hcap⟩
      let M := capPrimes15.toFinset.filter (fun p => p ∣ m)
      have hMsub : M ⊆ capPrimes15.toFinset := Finset.filter_subset _ _
      have hfM_pos := hf_pos M (Finset.mem_powerset.mpr hMsub)
      refine ⟨M, hMsub, ⟨hm2, ?_⟩, fun p hp => by simp [M, hp]⟩
      rw [Nat.le_floor_iff (by
        have ht0 : (0 : ℚ) ≤ tOf M := le_min zero_le_one (div_nonneg hc_pos.le hfM_pos.le)
        have htR : (0 : ℝ) ≤ (tOf M : ℝ) := by exact_mod_cast ht0
        positivity)]
      have hm_le_tB : (m : ℚ) ≤ tOf M * (B : ℚ) := by
        dsimp [tOf]
        rw [min_mul_of_nonneg _ _ (Nat.cast_nonneg B)]
        apply le_min
        · rw [one_mul]; exact_mod_cast hmB
        · rw [div_mul_eq_mul_div, le_div_iff₀ hfM_pos]
          exact hcap
      have hR := (Rat.cast_le (K := ℝ)).mpr hm_le_tB
      simpa using hR
    · rintro ⟨M, hMsub, ⟨hm2, hmfl⟩, hmask⟩
      have hMeq : capPrimes15.toFinset.filter (fun p => p ∣ m) = M := by
        ext p; simp only [Finset.mem_filter]
        exact ⟨fun ⟨hp, hd⟩ => (hmask p hp).mp hd, fun hp => ⟨hMsub hp, (hmask p (hMsub hp)).mpr hp⟩⟩
      have hfM_pos := hf_pos M (Finset.mem_powerset.mpr hMsub)
      have ht0 : (0 : ℚ) ≤ tOf M := le_min zero_le_one (div_nonneg hc_pos.le hfM_pos.le)
      have htR : (0 : ℝ) ≤ (tOf M : ℝ) := by exact_mod_cast ht0
      have hm_leR : (m : ℝ) ≤ (tOf M : ℝ) * (B : ℝ) := (Nat.le_floor_iff (by positivity)).mp hmfl
      have hm_leQ : (m : ℚ) ≤ tOf M * (B : ℚ) := by
        have hcast : ((m : ℚ) : ℝ) ≤ ((tOf M * (B : ℚ) : ℚ) : ℝ) := by push_cast; exact hm_leR
        exact Rat.cast_le.mp hcast
      have hmB_Q : (m : ℚ) ≤ (B : ℚ) := hm_leQ.trans (by
        have hle1 : tOf M ≤ 1 := min_le_left _ _
        calc tOf M * (B : ℚ) ≤ 1 * (B : ℚ) := mul_le_mul_of_nonneg_right hle1 (Nat.cast_nonneg B)
        _ = (B : ℚ) := one_mul _)
      refine ⟨⟨hm2, by exact_mod_cast hmB_Q⟩, ?_⟩
      unfold maskFactor
      rw [hMeq]
      have hle2 : tOf M ≤ capVal15 / fOf M := min_le_right _ _
      have hmul : (m : ℚ) ≤ (capVal15 / fOf M) * (B : ℚ) :=
        hm_leQ.trans (mul_le_mul_of_nonneg_right hle2 (Nat.cast_nonneg B))
      rw [div_mul_eq_mul_div, le_div_iff₀ hfM_pos] at hmul
      exact hmul
  -- Each mask's `Icc 2 X` differs from `Icc 1 X` by at most `1`, so divided by `B` has the exact same limit!
  have hterm_lim : ∀ M ∈ capPrimes15.toFinset.powerset,
      Tendsto (fun B : ℕ =>
        (((Finset.Icc 2 (Nat.floor ((tOf M : ℝ) * (B : ℝ)))).filter
          (fun m => ∀ p ∈ capPrimes15.toFinset, p ∣ m ↔ p ∈ M)).card : ℝ) / (B : ℝ))
        atTop (nhds ((tOf M : ℝ) * (∏ p ∈ M, (1 / (p : ℝ))) * ∏ p ∈ capPrimes15.toFinset \ M, (1 - 1 / (p : ℝ)))) := by
    intro M hM
    have hMsub := Finset.mem_powerset.mp hM
    have hfM_pos := hf_pos M hM
    have ht0 : (0 : ℚ) ≤ tOf M := le_min zero_le_one (div_nonneg hc_pos.le hfM_pos.le)
    have htR : (0 : ℝ) ≤ (tOf M : ℝ) := by exact_mod_cast ht0
    have h1 := mask_multiples_card_div_tendsto hMsub hP_prime htR
    have hdiff_lim : Tendsto (fun B : ℕ =>
        ((((Finset.Icc 2 (Nat.floor ((tOf M : ℝ) * (B : ℝ)))).filter
          (fun m => ∀ p ∈ capPrimes15.toFinset, p ∣ m ↔ p ∈ M)).card : ℝ) -
         (((Finset.Icc 1 (Nat.floor ((tOf M : ℝ) * (B : ℝ)))).filter
          (fun m => ∀ p ∈ capPrimes15.toFinset, p ∣ m ↔ p ∈ M)).card : ℝ)) / (B : ℝ))
        atTop (nhds 0) := by
      refine squeeze_zero_norm' (a := fun B : ℕ => (1 : ℝ) / (B : ℝ)) ?_ (tendsto_const_div_atTop_nhds_zero_nat 1)
      filter_upwards [eventually_gt_atTop (0 : ℕ)] with B hB
      have hBR : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hBR]
      apply div_le_div_of_nonneg_right _ hBR.le
      set X := Nat.floor ((tOf M : ℝ) * (B : ℝ))
      have hsub21 : (Finset.Icc 2 X).filter (fun m => ∀ p ∈ capPrimes15.toFinset, p ∣ m ↔ p ∈ M) ⊆
          (Finset.Icc 1 X).filter (fun m => ∀ p ∈ capPrimes15.toFinset, p ∣ m ↔ p ∈ M) :=
        Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_left (by omega))
      have hsdiff_sub : ((Finset.Icc 1 X).filter (fun m => ∀ p ∈ capPrimes15.toFinset, p ∣ m ↔ p ∈ M)) \
          ((Finset.Icc 2 X).filter (fun m => ∀ p ∈ capPrimes15.toFinset, p ∣ m ↔ p ∈ M)) ⊆ {1} := by
        intro m hm
        simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton] at hm ⊢
        rcases hm with ⟨⟨⟨h1, h2⟩, hf⟩, hnot⟩
        by_contra hne
        exact hnot ⟨⟨by omega, h2⟩, hf⟩
      have hc1 : ((Finset.Icc 2 X).filter (fun m => ∀ p ∈ capPrimes15.toFinset, p ∣ m ↔ p ∈ M)).card ≤
          ((Finset.Icc 1 X).filter (fun m => ∀ p ∈ capPrimes15.toFinset, p ∣ m ↔ p ∈ M)).card :=
        Finset.card_le_card hsub21
      have hc2 : ((Finset.Icc 1 X).filter (fun m => ∀ p ∈ capPrimes15.toFinset, p ∣ m ↔ p ∈ M)).card -
          ((Finset.Icc 2 X).filter (fun m => ∀ p ∈ capPrimes15.toFinset, p ∣ m ↔ p ∈ M)).card ≤ 1 := by
        have := Finset.card_le_card hsdiff_sub
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub21, Finset.card_singleton] at this
        exact this
      have hleR1 : (((Finset.Icc 2 X).filter (fun m => ∀ p ∈ capPrimes15.toFinset, p ∣ m ↔ p ∈ M)).card : ℝ) ≤
          (((Finset.Icc 1 X).filter (fun m => ∀ p ∈ capPrimes15.toFinset, p ∣ m ↔ p ∈ M)).card : ℝ) := by
        exact_mod_cast hc1
      have hleR2 : (((Finset.Icc 1 X).filter (fun m => ∀ p ∈ capPrimes15.toFinset, p ∣ m ↔ p ∈ M)).card : ℝ) -
          (((Finset.Icc 2 X).filter (fun m => ∀ p ∈ capPrimes15.toFinset, p ∣ m ↔ p ∈ M)).card : ℝ) ≤ 1 := by
        have hnat : ((Finset.Icc 1 X).filter (fun m => ∀ p ∈ capPrimes15.toFinset, p ∣ m ↔ p ∈ M)).card ≤
            ((Finset.Icc 2 X).filter (fun m => ∀ p ∈ capPrimes15.toFinset, p ∣ m ↔ p ∈ M)).card + 1 := by omega
        have hcast : (((Finset.Icc 1 X).filter (fun m => ∀ p ∈ capPrimes15.toFinset, p ∣ m ↔ p ∈ M)).card : ℝ) ≤
            (((Finset.Icc 2 X).filter (fun m => ∀ p ∈ capPrimes15.toFinset, p ∣ m ↔ p ∈ M)).card : ℝ) + 1 := by
          exact_mod_cast hnat
        linarith
      rw [abs_le]; constructor <;> linarith
    have hadd := h1.add hdiff_lim
    rw [add_zero] at hadd
    refine hadd.congr (fun B => by ring)
  have hsum_lim := tendsto_finsetSum capPrimes15.toFinset.powerset hterm_lim
  have hK15_eq : ∑ M ∈ capPrimes15.toFinset.powerset,
      (tOf M : ℝ) * (∏ p ∈ M, (1 / (p : ℝ))) * ∏ p ∈ capPrimes15.toFinset \ M, (1 - 1 / (p : ℝ)) = K15 := by
    unfold K15
    rw [rawMomentSum_zero_eq_powerset hnd hP2 hc_pos one_pos]
    push_cast
    refine Finset.sum_congr rfl (fun M _ => ?_)
    have ht_eq : (tOf M : ℝ) = min 1 ((capVal15 : ℝ) / ∏ p ∈ M, (1 - 1 / (p : ℝ))) := by
      dsimp [tOf, fOf]; push_cast; rfl
    rw [ht_eq, one_mul]; ring
  rw [hK15_eq] at hsum_lim
  refine hsum_lim.congr (fun B => ?_)
  rw [hcard_part B, Finset.sum_div]

/-! ## Part 3: Unit-Triangular Transform, Support-Rank Loss, and Ordered-Price Bound (eq. (3)) -/

/-- Combined numerator polynomial `P_d^♯ = ∑_{m ∈ S, d ∣ m} P_m` for reduced denominator `d`
(`advances/paper.tex` §4). -/
def combinedPoly (S : Finset ℕ) (P : ℕ → ℚ[X]) (d : ℕ) : ℚ[X] :=
  ∑ m ∈ S.filter (fun m => d ∣ m), P m

/-- **Unit-triangular nonvanishing** (`advances/paper.tex` §4):
for any finite set `S` of positive integers, if `∃ m ∈ S, P m ≠ 0`, then `∃ d ∈ S, P_d^♯ ≠ 0`
(attained at the maximum `d ∈ S` with `P d ≠ 0`, where `P_d^♯ = P_d ≠ 0`!). -/
theorem combinedPoly_ne_zero_of_ne_zero {S : Finset ℕ} (hSpos : ∀ m ∈ S, 0 < m)
    (P : ℕ → ℚ[X]) (hne : ∃ m ∈ S, P m ≠ 0) :
    ∃ d ∈ S, combinedPoly S P d ≠ 0 := by
  let A := S.filter (fun m => P m ≠ 0)
  have hA_ne : A.Nonempty := by
    rcases hne with ⟨m, hm, hPm⟩
    exact ⟨m, Finset.mem_filter.mpr ⟨hm, hPm⟩⟩
  let d := A.max' hA_ne
  have hdA : d ∈ A := Finset.max'_mem A hA_ne
  have hdS : d ∈ S := (Finset.mem_filter.mp hdA).1
  have hPd : P d ≠ 0 := (Finset.mem_filter.mp hdA).2
  refine ⟨d, hdS, ?_⟩
  have hcomb_eq : combinedPoly S P d = P d := by
    unfold combinedPoly
    have hterm : ∀ m ∈ S.filter (fun m => d ∣ m), P m = if m = d then P d else 0 := by
      intro m hm
      rcases Finset.mem_filter.mp hm with ⟨hmS, hdm⟩
      by_cases hmd : m = d
      · subst hmd; simp
      · rw [ite_eq_right hmd]
        by_contra hPm
        have hmA : m ∈ A := Finset.mem_filter.mpr ⟨hmS, hPm⟩
        have hle : m ≤ d := Finset.le_max' A m hmA
        have hge : d ≤ m := Nat.le_of_dvd (hSpos m hmS) hdm
        exact hmd (le_antisymm hle hge)
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    simp [hdS, dvd_refl]
  rwa [hcomb_eq]

/-- **Private orbit identity**: if `m ∈ S` has no proper multiple in `S`, then `P_m^♯ = P_m`. -/
lemma combinedPoly_eq_self_of_no_proper_mul {S : Finset ℕ} (P : ℕ → ℚ[X]) {m : ℕ} (hm : m ∈ S)
    (hmax : ∀ m' ∈ S, m ∣ m' → m' = m) :
    combinedPoly S P m = P m := by
  unfold combinedPoly
  have hfilt : S.filter (fun m' => m ∣ m') = {m} := by
    ext m'; simp only [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun ⟨hm', hd⟩ => hmax m' hm' hd, fun h => h.symm ▸ ⟨hm, dvd_refl m⟩⟩
  rw [hfilt, Finset.sum_singleton]

/-- **Support-rank loss inequality `b₀ + h ≤ u - k`** (`advances/paper.tex` §4):
In a finite-dimensional ambient space `ℚ^S` with elimination subspace `E` (`dim E = r₀`,
`u = |S| - r₀`), zero-column coordinate subspace `Z_sp` (`dim Z_sp = b₀`, with `Z_sp ∩ E = {0}`),
and cancelled combined-row subspace `H_sp` of dimension `h` modulo `E ⊔ Z_sp`, any `k`-dimensional
subspace `V` annihilating `E ⊔ Z_sp ⊔ H_sp` (so `k ≤ |S| - dim(E ⊔ Z_sp ⊔ H_sp)`) satisfies
`b₀ + h ≤ u - k`! -/
theorem support_rank_loss_le {S : Type*} [Fintype S]
    (E Z_sp H_sp : Submodule ℚ (S → ℚ)) {k : ℕ}
    (hEZ : E ⊓ Z_sp = ⊥)
    (hk : k + Module.finrank ℚ ↥(E ⊔ Z_sp ⊔ H_sp) ≤ Fintype.card S) :
    let u : ℕ := Fintype.card S - Module.finrank ℚ ↥E
    let b₀ : ℕ := Module.finrank ℚ ↥Z_sp
    let h : ℕ := Module.finrank ℚ ↥(E ⊔ Z_sp ⊔ H_sp) - Module.finrank ℚ ↥(E ⊔ Z_sp)
    b₀ + h ≤ u - k := by
  intro u b₀ h
  have hmod := Submodule.finrank_sup_add_finrank_inf_eq E Z_sp
  rw [hEZ, finrank_bot, add_zero] at hmod
  have hle : Module.finrank ℚ ↥(E ⊔ Z_sp) ≤ Module.finrank ℚ ↥(E ⊔ Z_sp ⊔ H_sp) :=
    Submodule.finrank_mono le_sup_left
  omega

/-- **High-group support-union rank bound** (`advances/paper.tex` §4):
Suppose on active columns `A ⊆ S`, every nonzero vector in the elimination subspace `E_A ≤ ℚ^A`
has support of size `≥ u_a + 1`. Let `C ⊆ A` be a set of high rows whose row vectors `v d ∈ ℚ^A`
are supported on multiples `supp(v d) ⊆ {m ∈ A : d ∣ m}` with `v d d = 1` (unit-triangular!).
If any `h + 1` elements of `C` have combined support of size `≤ u_a`, and the quotient image of
`{v d : d ∈ C}` modulo `E_A` has dimension `≤ h`, then `|C| ≤ h`! -/
theorem high_support_rows_le_h {A : Finset ℕ} (hApos : ∀ m ∈ A, 0 < m)
    (E_A : Submodule ℚ (A → ℚ)) {u_a h : ℕ}
    (hmin_supp : ∀ w ∈ E_A, w ≠ 0 → u_a + 1 ≤ (Finset.univ.filter (fun m : A => w m ≠ 0)).card)
    (C : Finset A) (v : A → (A → ℚ))
    (hv_diag : ∀ d ∈ C, v d d = 1)
    (hv_supp : ∀ d ∈ C, ∀ m : A, v d m ≠ 0 → d.1 ∣ m.1)
    (hunion_le : ∀ T ⊆ C, T.card = h + 1 →
      (Finset.univ.filter (fun m : A => ∃ d ∈ T, v d m ≠ 0)).card ≤ u_a)
    (hrank_le : Module.finrank ℚ ↥((Submodule.span ℚ (v '' (C : Set A))).map E_A.mkQ) ≤ h) :
    C.card ≤ h := by
  by_contra hgt
  push Not at hgt
  rcases Finset.exists_subset_card_eq (show h + 1 ≤ C.card by omega) with ⟨T, hTC, hTcard⟩
  -- Since `dim(mkQ(span(v '' T))) ≤ dim(mkQ(span(v '' C))) ≤ h < h + 1 = |T|`,
  -- the `h + 1` vectors `mkQ (v d)` (`d ∈ T`) are linearly dependent!
  have hspan_le : (Submodule.span ℚ (v '' (T : Set A))).map E_A.mkQ ≤
      (Submodule.span ℚ (v '' (C : Set A))).map E_A.mkQ :=
    Submodule.map_mono (Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr hTC)))
  have hdim_T : Module.finrank ℚ ↥((Submodule.span ℚ (v '' (T : Set A))).map E_A.mkQ) ≤ h :=
    (Submodule.finrank_mono hspan_le).trans hrank_le
  -- Consider the linear map `L : (T → ℚ) →ₗ[ℚ] (A → ℚ) ⧸ E_A` sending `c ↦ ∑ d ∈ T, c d • mkQ (v d)`:
  let L : (T → ℚ) →ₗ[ℚ] ((A → ℚ) ⧸ E_A) :=
    { toFun := fun c => ∑ d : T, c d • E_A.mkQ (v d.1)
      map_add' := fun c₁ c₂ => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r c => by simp [Finset.smul_sum, mul_smul] }
  have hrg_le : LinearMap.range L ≤ (Submodule.span ℚ (v '' (T : Set A))).map E_A.mkQ := by
    rintro _ ⟨c, rfl⟩
    refine Submodule.sum_mem _ (fun d _ => Submodule.smul_mem _ _ ?_)
    exact ⟨v d.1, Submodule.subset_span ⟨d.1, d.2, rfl⟩, rfl⟩
  have hrg_dim : Module.finrank ℚ ↥(LinearMap.range L) ≤ h :=
    (Submodule.finrank_mono hrg_le).trans hdim_T
  have hrn := LinearMap.finrank_range_add_finrank_ker L
  have hdom : Module.finrank ℚ (T → ℚ) = h + 1 := by
    rw [Module.finrank_pi, Fintype.card_coe, hTcard]
  have hker_pos : 0 < Module.finrank ℚ (LinearMap.ker L) := by omega
  -- Extract a nonzero `c : T → ℚ` with `w = ∑ d ∈ T, c d • v d ∈ E_A`!
  have hker_ne : LinearMap.ker L ≠ ⊥ := by
    intro hbot; rw [hbot, finrank_bot] at hker_pos; omega
  rcases Submodule.exists_mem_ne_zero_of_ne_bot hker_ne with ⟨c, hc_ker, hc_ne⟩
  let w : A → ℚ := ∑ d : T, c d • v d.1
  have hw_mem : w ∈ E_A := by
    rw [LinearMap.mem_ker] at hc_ker
    have hmk : E_A.mkQ w = 0 := by
      rw [show w = ∑ d : T, c d • v d.1 from rfl, map_sum]
      simpa [L, map_smul] using hc_ker
    exact (Submodule.Quotient.mk_eq_zero E_A).mp hmk
  -- First, `w ≠ 0` by unit-triangularity on the MINIMAL `d ∈ T` with `c d ≠ 0`!
  have hw_ne : w ≠ 0 := by
    let T_nz : Finset T := Finset.univ.filter (fun d : T => c d ≠ 0)
    have hTnz_ne : T_nz.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      apply hc_ne; funext d
      have := Finset.eq_empty_iff_forall_notMem.mp hempty d
      simp [T_nz] at this; exact this
    -- Pick `d₀ ∈ T_nz` minimizing `d₀.1.1 : ℕ`!
    rcases Finset.exists_min_image T_nz (fun d : T => d.1.1) hTnz_ne with ⟨d₀, hd₀_mem, hd₀_min⟩
    have hc₀ : c d₀ ≠ 0 := (Finset.mem_filter.mp hd₀_mem).2
    have hwd0 : w d₀.1 = c d₀ := by
      dsimp [w]
      rw [Finset.sum_apply]
      have hterm : ∀ d : T, (c d • v d.1) d₀.1 = if d = d₀ then c d₀ else 0 := by
        intro d
        simp only [Pi.smul_apply, smul_eq_mul]
        by_cases hdd : d = d₀
        · subst hdd; rw [ite_eq_left rfl, hv_diag d.1 (hTC d.2), mul_one]
        · rw [ite_eq_right hdd]
          by_cases hcd : c d = 0
          · rw [hcd, zero_mul]
          · have hd_mem : d ∈ T_nz := Finset.mem_filter.mpr ⟨Finset.mem_univ d, hcd⟩
            have hle : d₀.1.1 ≤ d.1.1 := hd₀_min d hd_mem
            have hvd0 : v d.1 d₀.1 = 0 := by
              by_contra hne0
              have hdvd : d.1.1 ∣ d₀.1.1 := hv_supp d.1 (hTC d.2) d₀.1 hne0
              have hle2 : d.1.1 ≤ d₀.1.1 := Nat.le_of_dvd (hApos d₀.1.1 d₀.1.2) hdvd
              exact hdd (Subtype.ext (Subtype.ext (le_antisymm hle2 hle)))
            rw [hvd0, mul_zero]
      rw [Finset.sum_congr rfl (fun d _ => hterm d), Finset.sum_ite_eq']
      simp
    intro hw0
    rw [hw0] at hwd0
    exact hc₀ hwd0.symm
  -- Second, `supp(w) ⊆ ⋃_{d ∈ T} supp(v d)`, so `|supp(w)| ≤ u_a`, contradicting `hmin_supp`!
  have hsupp_sub : Finset.univ.filter (fun m : A => w m ≠ 0) ⊆
      Finset.univ.filter (fun m : A => ∃ d ∈ T, v d m ≠ 0) := by
    intro m hm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
    by_contra hnone; push Not at hnone
    apply hm
    dsimp [w]; rw [Finset.sum_apply]
    exact Finset.sum_eq_zero (fun d _ => by simp [hnone d.1 d.2])
  have h1 := hmin_supp w hw_mem hw_ne
  have h2 := (Finset.card_le_card hsupp_sub).trans (hunion_le T hTC hTcard)
  omega

/-- **Ordered-price weight bound (`advances/paper.tex` §4.1, eq. (3))**:
Let a finite scale set `S` be partitioned into low shared `G₀`, high shared `E₀`, and private `J`.
Let `Z₀ ⊆ S` be the zero columns (`|Z₀| = b₀`) and `H₀ ⊆ E₀` the cancelled high shared rows
(`|H₀| ≤ h`). For ANY ordered prices `0 ≤ μ ≤ lam`, the total lost weight
`∑_{d ∈ G₀ ∪ H₀ ∪ (J ∩ Z₀) ∪ (E₀ ∩ Z₀)} w d` satisfies:
`∑_{d ∈ lost} w d ≤ ∑_{d ∈ G₀} w d + lam * b₀ + μ * h + ∑_{d ∈ J} max (w d - lam) 0 + ∑_{d ∈ E₀} max (w d - μ) 0`! -/
theorem ordered_price_weight_bound {ι : Type*} [DecidableEq ι]
    (G₀ E₀ J Z₀ H₀ : Finset ι) (w : ι → ℝ)
    (hdisj_GE : Disjoint G₀ E₀) (hdisj_GJ : Disjoint G₀ J) (hdisj_EJ : Disjoint E₀ J)
    (hH₀_sub : H₀ ⊆ E₀)
    {μ lam : ℝ} (hμ0 : 0 ≤ μ) (hμlam : μ ≤ lam)
    (hw_nonneg : ∀ d ∈ G₀ ∪ E₀ ∪ J, 0 ≤ w d) :
    ∑ d ∈ G₀ ∪ H₀ ∪ (J ∩ Z₀) ∪ (E₀ ∩ Z₀), w d ≤
      (∑ d ∈ G₀, w d) + lam * (Z₀.card : ℝ) + μ * (H₀.card : ℝ) +
      (∑ d ∈ J, max (w d - lam) 0) + (∑ d ∈ E₀, max (w d - μ) 0) := by
  -- Partition `lost = G₀ ∪ (J ∩ Z₀) ∪ (H₀ ∪ (E₀ ∩ Z₀))` (pairwise disjoint!):
  let L_E := H₀ ∪ (E₀ ∩ Z₀)
  have hLE_sub : L_E ⊆ E₀ := Finset.union_subset hH₀_sub Finset.inter_subset_left
  have hJZ_sub : J ∩ Z₀ ⊆ J := Finset.inter_subset_left
  have hpart : G₀ ∪ H₀ ∪ (J ∩ Z₀) ∪ (E₀ ∩ Z₀) = G₀ ∪ (J ∩ Z₀) ∪ L_E := by
    ext d; simp only [L_E, Finset.mem_union]; tauto
  have hdisj1 : Disjoint G₀ (J ∩ Z₀) := hdisj_GJ.mono_right hJZ_sub
  have hdisj2 : Disjoint (G₀ ∪ (J ∩ Z₀)) L_E :=
    Finset.disjoint_union_left.mpr ⟨hdisj_GE.mono_right hLE_sub, hdisj_EJ.symm.mono hJZ_sub hLE_sub⟩
  rw [hpart, Finset.sum_union hdisj2, Finset.sum_union hdisj1]
  -- Bound `∑_{d ∈ J ∩ Z₀} w d ≤ lam * |J ∩ Z₀| + ∑_{d ∈ J} max (w d - lam) 0`:
  have hJ_bd : ∑ d ∈ J ∩ Z₀, w d ≤ lam * ((J ∩ Z₀).card : ℝ) + ∑ d ∈ J, max (w d - lam) 0 := by
    have h1 : ∑ d ∈ J ∩ Z₀, w d = lam * ((J ∩ Z₀).card : ℝ) + ∑ d ∈ J ∩ Z₀, (w d - lam) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]; ring
    rw [h1]
    gcongr
    calc
      ∑ d ∈ J ∩ Z₀, (w d - lam)
        ≤ ∑ d ∈ J ∩ Z₀, max (w d - lam) 0 := Finset.sum_le_sum (fun d _ => le_max_left _ _)
      _ ≤ ∑ d ∈ J, max (w d - lam) 0 :=
          Finset.sum_le_sum_of_subset_of_nonneg hJZ_sub (fun _ _ _ => le_max_right _ _)
  -- Bound `∑_{d ∈ L_E} w d ≤ μ * |L_E| + ∑_{d ∈ E₀} max (w d - μ) 0`:
  have hE_bd : ∑ d ∈ L_E, w d ≤ μ * (L_E.card : ℝ) + ∑ d ∈ E₀, max (w d - μ) 0 := by
    have h1 : ∑ d ∈ L_E, w d = μ * (L_E.card : ℝ) + ∑ d ∈ L_E, (w d - μ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]; ring
    rw [h1]
    gcongr
    calc
      ∑ d ∈ L_E, (w d - μ)
        ≤ ∑ d ∈ L_E, max (w d - μ) 0 := Finset.sum_le_sum (fun d _ => le_max_left _ _)
      _ ≤ ∑ d ∈ E₀, max (w d - μ) 0 :=
          Finset.sum_le_sum_of_subset_of_nonneg hLE_sub (fun _ _ _ => le_max_right _ _)
  -- Compare `lam * |J ∩ Z₀| + μ * |H₀ ∪ (E₀ ∩ Z₀)| ≤ lam * |Z₀| + μ * |H₀|`:
  have hcard_union : (L_E.card : ℝ) ≤ (H₀.card : ℝ) + ((E₀ ∩ Z₀).card : ℝ) := by
    exact_mod_cast Finset.card_union_le H₀ (E₀ ∩ Z₀)
  have hcard_disjZ : ((J ∩ Z₀).card : ℝ) + ((E₀ ∩ Z₀).card : ℝ) ≤ (Z₀.card : ℝ) := by
    have hdisjJEZ : Disjoint (J ∩ Z₀) (E₀ ∩ Z₀) :=
      hdisj_EJ.symm.mono Finset.inter_subset_left Finset.inter_subset_left
    have hsubZ : (J ∩ Z₀) ∪ (E₀ ∩ Z₀) ⊆ Z₀ :=
      Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right
    have hnat : (J ∩ Z₀).card + (E₀ ∩ Z₀).card ≤ Z₀.card := by
      rw [← Finset.card_union_of_disjoint hdisjJEZ]
      exact Finset.card_le_card hsubZ
    exact_mod_cast hnat
  have hprice_le : lam * ((J ∩ Z₀).card : ℝ) + μ * (L_E.card : ℝ) ≤
      lam * (Z₀.card : ℝ) + μ * (H₀.card : ℝ) := by
    have h1 : μ * (L_E.card : ℝ) ≤ μ * (H₀.card : ℝ) + μ * ((E₀ ∩ Z₀).card : ℝ) := by nlinarith
    have h2 : μ * ((E₀ ∩ Z₀).card : ℝ) ≤ lam * ((E₀ ∩ Z₀).card : ℝ) :=
      mul_le_mul_of_nonneg_right hμlam (Nat.cast_nonneg _)
    have hlam0 : 0 ≤ lam := hμ0.trans hμlam
    nlinarith
  have _ := hw_nonneg
  linarith

end OddZetaCount

end

/-! ## Part 4: Exact 64-Interval Bernstein Rank Certificate for All Full Grids (`S_B = {2..B}`) -/

namespace OddZetaCount

/-- Rational polynomial evaluation (Horner's rule, list of coefficients `[a₀, a₁, ...]`). -/
def polyEvalQ (p : List ℚ) (x : ℚ) : ℚ :=
  p.foldr (fun c acc => c + x * acc) 0

/-- Polynomial addition on coefficient lists. -/
def polyAddQ : List ℚ → List ℚ → List ℚ
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: polyAddQ p q

/-- Polynomial scaling on coefficient lists. -/
def polyScaleQ (c : ℚ) (p : List ℚ) : List ℚ :=
  p.map (fun a => c * a)

/-- Polynomial multiplication on coefficient lists. -/
def polyMulQ : List ℚ → List ℚ → List ℚ
  | [], _ => []
  | a :: p, q => polyAddQ (polyScaleQ a q) (0 :: polyMulQ p q)

lemma polyEvalQ_add (p q : List ℚ) (x : ℚ) :
    polyEvalQ (polyAddQ p q) x = polyEvalQ p x + polyEvalQ q x := by
  induction p generalizing q with
  | nil => simp [polyAddQ, polyEvalQ]
  | cons a p ih =>
    cases q with
    | nil => simp [polyAddQ, polyEvalQ]
    | cons b q =>
      simp only [polyAddQ, polyEvalQ, List.foldr_cons]
      have h := ih q
      simp only [polyEvalQ] at h
      rw [h]; ring

lemma polyEvalQ_scale (c : ℚ) (p : List ℚ) (x : ℚ) :
    polyEvalQ (polyScaleQ c p) x = c * polyEvalQ p x := by
  induction p with
  | nil => simp [polyScaleQ, polyEvalQ]
  | cons a p ih =>
    simp only [polyScaleQ, List.map_cons, polyEvalQ, List.foldr_cons]
    simp only [polyScaleQ, polyEvalQ] at ih
    rw [ih]; ring

lemma polyEvalQ_mul (p q : List ℚ) (x : ℚ) :
    polyEvalQ (polyMulQ p q) x = polyEvalQ p x * polyEvalQ q x := by
  induction p with
  | nil => simp [polyMulQ, polyEvalQ]
  | cons a p ih =>
    simp only [polyMulQ, polyEvalQ_add, polyEvalQ_scale]
    simp only [polyEvalQ, List.foldr_cons] at ih ⊢
    rw [ih]; ring

/-- Bernstein basis evaluation on `[l, r]` of degree `d`:
`∑_{i=0}^d b_i * choose d i * ((x - l)/(r - l))^i * ((r - x)/(r - l))^(d - i)`.
If every Bernstein coefficient `b_i ≥ 0`, then the value is `≥ 0` for all `x ∈ [l, r]`! -/
lemma bernstein_nonneg_of_coeffs_nonneg {d : ℕ} (b : Fin (d + 1) → ℝ)
    (hb : ∀ i, 0 ≤ b i) {l r x : ℝ} (hlr : l < r) (hlx : l ≤ x) (hxr : x ≤ r) :
    0 ≤ ∑ i : Fin (d + 1), b i * (Nat.choose d i.1 : ℝ) *
      ((x - l) / (r - l)) ^ i.1 * ((r - x) / (r - l)) ^ (d - i.1) := by
  refine Finset.sum_nonneg (fun i _ => ?_)
  have h1 : 0 ≤ (x - l) / (r - l) := div_nonneg (by linarith) (by linarith)
  have h2 : 0 ≤ (r - x) / (r - l) := div_nonneg (by linarith) (by linarith)
  have h3 : 0 ≤ b i := hb i
  positivity

/-- Exact degree-4 integer Bernstein positivity check on `[L/Q, (L+W)/Q]` (`Q > 0`, `W > 0`):
for `P(x) = ∑_{k=0}^4 a_k x^k`, computes `12 * Q^4 * B_r` (`0 ≤ r ≤ 4`) in pure `Int` arithmetic
without any division or `gcd` calls. -/
def bernstein4IntPos (a0 a1 a2 a3 a4 L W Q : Int) : Bool :=
  let Q2 := Q * Q
  let Q3 := Q2 * Q
  let Q4 := Q2 * Q2
  let L2 := L * L
  let L3 := L2 * L
  let L4 := L2 * L2
  let W2 := W * W
  let W3 := W2 * W
  let W4 := W2 * W2
  -- Power-basis coefficients `p_j = Q^4 * (W/Q)^j * ∑_{k=j}^4 a_k * C(k,j) * (L/Q)^(k-j)`:
  let p0 := a0 * Q4 + a1 * L * Q3 + a2 * L2 * Q2 + a3 * L3 * Q + a4 * L4
  let p1 := W * (a1 * Q3 + 2 * a2 * L * Q2 + 3 * a3 * L2 * Q + 4 * a4 * L3)
  let p2 := W2 * (a2 * Q2 + 3 * a3 * L * Q + 6 * a4 * L2)
  let p3 := W3 * (a3 * Q + 4 * a4 * L)
  let p4 := W4 * a4
  -- `12 * Q^4 * B_r = ∑_{j=0}^r p_j * (12 * C(r, j) / C(4, j))`:
  let b0 := 12 * p0
  let b1 := 12 * p0 + 3 * p1
  let b2 := 12 * p0 + 6 * p1 + 2 * p2
  let b3 := 12 * p0 + 9 * p1 + 6 * p2 + 3 * p3
  let b4 := 12 * p0 + 12 * p1 + 12 * p2 + 12 * p3 + 12 * p4
  decide (0 < b0) && decide (0 < b1) && decide (0 < b2) && decide (0 < b3) && decide (0 < b4)

/-- Pure-integer polynomial evaluation helper: given rational polynomial `p = [(n0, d0), ..., (n4, d4)]`
with positive denominators, clear denominators to `[a0, a1, a2, a3, a4]` (scaling by `D = ∏ d_k`). -/
private def qAddRaw (a b : Int × Int) : Int × Int :=
  (a.1 * b.2 + b.1 * a.2, a.2 * b.2)

private def qMulRaw (a b : Int × Int) : Int × Int :=
  (a.1 * b.1, a.2 * b.2)

private def polyAddRaw : List (Int × Int) → List (Int × Int) → List (Int × Int)
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => qAddRaw a b :: polyAddRaw p q

private def polyScaleRaw (c : Int × Int) (p : List (Int × Int)) : List (Int × Int) :=
  p.map (qMulRaw c)

private def polyMulRaw : List (Int × Int) → List (Int × Int) → List (Int × Int)
  | [], _ => []
  | a :: p, q => polyAddRaw (polyScaleRaw a q) ((0, 1) :: polyMulRaw p q)

private def checkPiece32 (leftN leftD rightN rightD : Int) (env : List (Int × Int)) : Bool :=
  let z_lo : Int × Int := (15198177, 50000000)
  let shared_hi : Int × Int := (7599089, 100000000)
  let inv_z_lo : Int × Int := (50000000, 15198177)
  let gap2 : List (Int × Int) := [(1, 1), (-2, 1), (1, 1)]
  let a := polyAddRaw [(0, 1), z_lo] (polyScaleRaw (-1, 1) env)
  let y := polyScaleRaw inv_z_lo (polyAddRaw [shared_hi] (polyScaleRaw (-1, 1) a))
  let diffZ : Int × Int := qAddRaw z_lo (-7599089, 50000000)
  let gain := polyAddRaw a (polyScaleRaw diffZ y)
  let poly := polyAddRaw (polyMulRaw gain gap2) (polyScaleRaw (-7599089, 25000000) (polyMulRaw y y))
  -- Clear denominators of the 5 coefficients of `poly`:
  let c0 := poly.getD 0 (0, 1)
  let c1 := poly.getD 1 (0, 1)
  let c2 := poly.getD 2 (0, 1)
  let c3 := poly.getD 3 (0, 1)
  let c4 := poly.getD 4 (0, 1)
  let a0 := c0.1 * c1.2 * c2.2 * c3.2 * c4.2
  let a1 := c1.1 * c0.2 * c2.2 * c3.2 * c4.2
  let a2 := c2.1 * c0.2 * c1.2 * c3.2 * c4.2
  let a3 := c3.1 * c0.2 * c1.2 * c2.2 * c4.2
  let a4 := c4.1 * c0.2 * c1.2 * c2.2 * c3.2
  -- Common denominator for `left = leftN / leftD`, `w = (right - left) / 32`:
  let Q := 32 * leftD * rightD
  let Lbase := 32 * leftN * rightD
  let Wstep := rightN * leftD - leftN * rightD
  (List.range 32).all (fun i =>
    bernstein4IntPos a0 a1 a2 a3 a4 (Lbase + (i : Int) * Wstep) Wstep Q)

/-- Full-grid rank-envelope cubic polynomial check across all 64 Bernstein subintervals
of `odd-zeta-count-all-full-grids-check.py` (exact division-free integer arithmetic). -/
def fullGridBernsteinCheck : Bool :=
  let z_hi : Int × Int := (7599089, 25000000)
  let z_hi_sq : Int × Int := (7599089 * 7599089, 25000000 * 25000000)
  -- `sw = 1 / (4 * z_hi) = 6250000 / 7599089`, `stop = 23 / 25`:
  checkPiece32 0 1 6250000 7599089 [(0, 1), z_hi, (-z_hi_sq.1, z_hi_sq.2)] &&
  checkPiece32 6250000 7599089 23 25 [(1, 24), (2 * z_hi.1, 3 * z_hi.2), (-z_hi_sq.1, 3 * z_hi_sq.2)]

/-- **Pure kernel-verified 64-interval Bernstein certificate for all full grids (`S_B = {2..B}`)**
(`advances/checks/odd-zeta-count-all-full-grids-check.py`, `0` `native_decide`!). -/
theorem fullGrid_bernstein_64_intervals_pos : fullGridBernsteinCheck = true := by
  decide

end OddZetaCount
