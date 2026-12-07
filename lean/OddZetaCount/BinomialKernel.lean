import OddZetaCount.PNTBridge
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-!
# Common Kernel, Binomial-Block Basis, $p$-adic Clearing, and Real Envelopes

Formalizes Section 2 and Section 4 of `paper.tex` (`BinomialKernel`):
1. `risingFac` `(t)_{m}` and the common kernel `R_n(t) = (n!)^s / (t)_{n+1}^s` and
   centered kernel `R_hat(x) = R_n(x - n/2)`, proving `R_hat(-x) = -R_hat(x)` for even `n`, odd `s`.
2. Polynomial binomial-block basis `V_j(x)` and even basis `E_{2h}(x) = V_{2h}(x) + V_{2h}(-x)`.
3. Exact `p`-adic Taylor clearing theorem: at any integer `m`, `d_n^h * [z^h] choose(m + z, r) ∈ ℤ`
   for every `r ≤ n` and `h ∈ ℕ`.
4. Row clearing multiplier `rowClearMul d₀ D = d₀^D * ∏_{q | d₀} q^(D / (q - 1))` clearing
   every polynomial coefficient of `E_{2h}` (and every evaluation at `m / d₀`).
5. Real tail envelope `K_n(t) = (t + 1)_n / n!`, the `t ≥ n` partial-block bound `choose(t+n, r) ≤ K_n(t)`,
   and the exact Stirling/Riemann-sum limit `log (K_n(τ * n)) / n → I(τ) = (1+τ)log(1+τ) - τ log τ`.
-/

noncomputable section
set_option autoImplicit false

namespace OddZetaCount

open Finset BigOperators Filter Real Polynomial

/-! ## Part 1: Common kernel and parity -/

/-- Rising factorial `(t)_m = ∏_{k=0}^{m-1} (t + k)`. -/
def risingFac (t : ℝ) (m : ℕ) : ℝ :=
  ∏ k ∈ Finset.range m, (t + (k : ℝ))

/-- Common rational kernel `R_n(t) = (n!)^s / (t)_{n+1}^s`. -/
def commonKernel (n s : ℕ) (t : ℝ) : ℝ :=
  ((Nat.factorial n : ℝ) ^ s) / (risingFac t (n + 1)) ^ s

/-- Centered kernel `R_hat(x) = R_n(x - n/2)`. -/
def centeredKernel (n s : ℕ) (x : ℝ) : ℝ :=
  commonKernel n s (x - (n : ℝ) / 2)

/-- For even `n`, `risingFac (-x - n/2) (n + 1) = -risingFac (x - n/2) (n + 1)`. -/
lemma risingFac_centered_neg {n : ℕ} (hn : Even n) (x : ℝ) :
    risingFac (-x - (n : ℝ) / 2) (n + 1) = -risingFac (x - (n : ℝ) / 2) (n + 1) := by
  unfold risingFac
  rw [← Finset.prod_range_reflect]
  have hterm : ∀ k ∈ Finset.range (n + 1),
      (-x - (n : ℝ) / 2 + ((n + 1 - 1 - k : ℕ) : ℝ)) = -(x - (n : ℝ) / 2 + (k : ℝ)) := by
    intro k hk
    simp only [Finset.mem_range] at hk
    have hle : k ≤ n := by omega
    rw [show n + 1 - 1 - k = n - k by omega, Nat.cast_sub hle]
    ring
  rw [Finset.prod_congr rfl hterm, Finset.prod_neg, Finset.card_range]
  rcases hn with ⟨m, rfl⟩
  have hodd : Odd (m + m + 1) := ⟨m, by ring⟩
  rw [hodd.neg_one_pow, neg_one_mul]

/-- For even `n` and odd `s`, the centered kernel is odd: `R_hat(-x) = -R_hat(x)`. -/
theorem centeredKernel_neg {n s : ℕ} (hn : Even n) (hs : Odd s) (x : ℝ) :
    centeredKernel n s (-x) = -centeredKernel n s x := by
  unfold centeredKernel commonKernel
  rw [risingFac_centered_neg hn x, hs.neg_pow, div_neg]

/-! ## Part 2: Polynomial binomial-block basis `V_j` and even basis `E_{2h}` -/

/-- Falling polynomial `∏_{u=0}^{r-1} (X - u)` over `ℚ[X]`. -/
def fallingPolyQ (r : ℕ) : ℚ[X] :=
  ∏ u ∈ Finset.range r, (Polynomial.X - Polynomial.C (u : ℚ))

/-- Binomial polynomial `choose(X, r) = (1/r!) ∏_{u=0}^{r-1} (X - u)` over `ℚ[X]`. -/
def choosePolyQ (r : ℕ) : ℚ[X] :=
  Polynomial.C (1 / (Nat.factorial r : ℚ)) * fallingPolyQ r

lemma natDegree_fallingPolyQ (r : ℕ) : (fallingPolyQ r).natDegree = r := by
  unfold fallingPolyQ
  rw [Polynomial.natDegree_prod_of_monic]
  · simp_rw [Polynomial.natDegree_X_sub_C]
    simp
  · intro u _
    exact Polynomial.monic_X_sub_C (u : ℚ)

lemma monic_fallingPolyQ (r : ℕ) : (fallingPolyQ r).Monic :=
  Polynomial.monic_prod_of_monic _ _ (fun u _ => Polynomial.monic_X_sub_C (u : ℚ))

lemma natDegree_choosePolyQ (r : ℕ) : (choosePolyQ r).natDegree = r := by
  unfold choosePolyQ
  have hne : (1 / (Nat.factorial r : ℚ)) ≠ 0 :=
    one_div_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r))
  rw [Polynomial.natDegree_C_mul hne, natDegree_fallingPolyQ]

/-- Basis polynomial `V_j(x) = choose(x + n/2, n)^a * choose(x + n/2, r)` where `j = a*n + r`. -/
def basisV (n j : ℕ) : ℚ[X] :=
  if n = 0 then 1
  else
    let shift : ℚ[X] := Polynomial.X + Polynomial.C ((n : ℚ) / 2)
    (choosePolyQ n).comp shift ^ (j / n) * (choosePolyQ (j % n)).comp shift

/-- Even basis polynomial `E_j(x) = V_j(x) + V_j(-x)`. -/
def basisE (n j : ℕ) : ℚ[X] :=
  basisV n j + (basisV n j).comp (-Polynomial.X)

lemma basisE_even (n j : ℕ) : (basisE n j).comp (-Polynomial.X) = basisE n j := by
  unfold basisE
  rw [Polynomial.add_comp, Polynomial.comp_assoc]
  simp [add_comm]

/-! ## Part 3: Exact `p`-adic Taylor clearing for binomial blocks (`paper.tex` Lemma 1) -/

/-- Among any `r` consecutive integers `{m - u : 0 ≤ u < r}`, the number of multiples of `q ≥ 1`
is at least `r / q`. -/
lemma card_multiples_consecutive_int (m : ℤ) (r q : ℕ) (hq : 0 < q) :
    r / q ≤ ((Finset.range r).filter (fun u : ℕ => ((q : ℤ) ∣ m - (u : ℤ)))).card := by
  -- Map each `t ∈ range (r / q)` to the unique `u ∈ [t*q, (t+1)*q)` with `q ∣ m - u`.
  let f : ℕ → ℕ := fun t => t * q + (m % (q : ℤ)).toNat
  have hqZ : (0 : ℤ) < (q : ℤ) := Int.natCast_pos.mpr hq
  have hmod_nonneg : 0 ≤ m % (q : ℤ) := Int.emod_nonneg m hqZ.ne'
  have hmod_lt : m % (q : ℤ) < (q : ℤ) := Int.emod_lt_of_pos m hqZ
  have htoNat_lt : (m % (q : ℤ)).toNat < q := by omega
  have hmem : ∀ t ∈ Finset.range (r / q),
      f t ∈ (Finset.range r).filter (fun u : ℕ => ((q : ℤ) ∣ m - (u : ℤ))) := by
    intro t ht
    simp only [Finset.mem_range] at ht
    simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨?_, ?_⟩
    · have hmul : (t + 1) * q ≤ (r / q) * q := Nat.mul_le_mul_right q (Nat.succ_le_of_lt ht)
      have hdiv : (r / q) * q ≤ r := Nat.div_mul_le_self r q
      dsimp [f]
      nlinarith
    · dsimp [f]
      rw [Int.toNat_of_nonneg hmod_nonneg]
      have hd : (q : ℤ) ∣ m - m % (q : ℤ) := by
        refine ⟨m / (q : ℤ), ?_⟩
        linarith [Int.emod_add_mul_ediv m (q : ℤ)]
      have hrewrite : m - ((t : ℤ) * (q : ℤ) + m % (q : ℤ)) =
          (m - m % (q : ℤ)) - (t : ℤ) * (q : ℤ) := by ring
      rw [hrewrite]
      exact dvd_sub hd (dvd_mul_left (q : ℤ) (t : ℤ))
  have hinj : Set.InjOn f (Finset.range (r / q)) := by
    intro a _ b _ hab
    dsimp [f] at hab
    have hq0 : q ≠ 0 := hq.ne'
    have h1 : a * q = b * q := by omega
    exact Nat.eq_of_mul_eq_mul_right hq h1
  calc
    r / q = (Finset.range (r / q)).card := (Finset.card_range _).symm
    _ = ((Finset.range (r / q)).image f).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ _ := Finset.card_le_card (Finset.image_subset_iff.mpr hmem)

/-- Deleting `h` factors from `r` consecutive integers `{m - u : u ∈ range r}` keeps the product
divisible by `r! / d_n^h` at every prime `p` (when `r ≤ n`): equivalently,
`(d_n : ℤ)^h * ∏_{u ∈ S} (m - u)` is divisible by `(r! : ℤ)` for every `S ⊆ range r` with `|S| = r - h`. -/
theorem factorial_dvd_lcm_pow_mul_subset_prod (m : ℤ) {r n h : ℕ} (hrn : r ≤ n)
    (S : Finset ℕ) (hSsub : S ⊆ Finset.range r) (hScard : S.card + h = r) :
    ((Nat.factorial r : ℤ)) ∣ ((lcmUpTo n : ℤ) ^ h) * ∏ u ∈ S, (m - (u : ℤ)) := by
  by_cases hprod0 : (∏ u ∈ S, (m - (u : ℤ))) = 0
  · rw [hprod0, mul_zero]; exact dvd_zero _
  -- Check divisibility via `natAbs` and prime factorizations!
  rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
  set P := (∏ u ∈ S, (m - (u : ℤ))).natAbs
  have hPpos : P ≠ 0 := Int.natAbs_ne_zero.mpr hprod0
  have hRHSpos : (lcmUpTo n) ^ h * P ≠ 0 :=
    mul_ne_zero (pow_ne_zero h (lcmUpTo_pos n).ne') hPpos
  rw [← Nat.factorization_le_iff_dvd (Nat.factorial_ne_zero r) hRHSpos]
  intro p
  by_cases hp : p.Prime
  · have : Fact p.Prime := ⟨hp⟩
    rw [Nat.factorization_mul (pow_ne_zero h (lcmUpTo_pos n).ne') hPpos,
        Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    -- Legendre formula: `v_p(r!) = ∑_{e ∈ Ico 1 (Nat.log p r + 1)} r / p^e`.
    rw [Nat.factorization_def (Nat.factorial r) hp,
        padicValNat_factorial (Nat.lt_succ_self (Nat.log p r))]
    by_cases hpr : p ≤ r
    · have hpn : p ≤ n := hpr.trans hrn
      rw [factorization_lcmUpTo_prime hp hpn]
      have hlog_le : Nat.log p r ≤ Nat.log p n := Nat.log_mono_right hrn
      -- For each `e ∈ Icc 1 (Nat.log p r)`, count multiples of `p^e` in `S`.
      have hP_ge : ∑ e ∈ Finset.Icc 1 (Nat.log p r),
            ((S.filter (fun (u : ℕ) => ((p ^ e : ℕ) : ℤ) ∣ m - (u : ℤ))).card) ≤ P.factorization p := by
        -- `P = ∏_{u ∈ S} |m - u|`, so `v_p(P) = ∑_{u ∈ S} v_p(|m - u|)`.
        have hnatAbs_prod : ∀ T : Finset ℕ,
            (∏ u ∈ T, (m - (u : ℤ))).natAbs = ∏ u ∈ T, (m - (u : ℤ)).natAbs := by
          intro T
          induction T using Finset.induction_on with
          | empty => simp
          | insert a s ha ih =>
            rw [Finset.prod_insert ha, Int.natAbs_mul, Finset.prod_insert ha, ih]
        have hPeq : P = ∏ u ∈ S, (m - (u : ℤ)).natAbs := hnatAbs_prod S
        have hnzS : ∀ u ∈ S, (m - (u : ℤ)).natAbs ≠ 0 := by
          intro u hu h0
          apply hprod0
          exact Finset.prod_eq_zero hu (Int.natAbs_eq_zero.mp h0)
        rw [hPeq, Nat.factorization_prod hnzS, Finsupp.finsetSum_apply]
        -- Swap order of summation: `∑_e ∑_{u ∈ S, p^e | |m-u|} 1 = ∑_{u ∈ S} #{1 ≤ e ≤ log_p r : p^e | |m-u|}`.
        have hswap : ∑ e ∈ Finset.Icc 1 (Nat.log p r),
              (S.filter (fun (u : ℕ) => ((p ^ e : ℕ) : ℤ) ∣ m - (u : ℤ))).card =
            ∑ u ∈ S, ((Finset.Icc 1 (Nat.log p r)).filter
              (fun e => ((p ^ e : ℕ) : ℤ) ∣ m - (u : ℤ))).card := by
          simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
          exact Finset.sum_comm
        rw [hswap]
        apply Finset.sum_le_sum
        intro u hu
        -- Every `e ≥ 1` with `p^e ∣ |m - u|` satisfies `e ≤ v_p(|m - u|)`.
        have hsubE : (Finset.Icc 1 (Nat.log p r)).filter
              (fun e => ((p ^ e : ℕ) : ℤ) ∣ m - (u : ℤ)) ⊆
            Finset.Icc 1 ((m - (u : ℤ)).natAbs.factorization p) := by
          intro e he
          simp only [Finset.mem_filter, Finset.mem_Icc] at he ⊢
          refine ⟨he.1.1, ?_⟩
          have hdvdN : p ^ e ∣ (m - (u : ℤ)).natAbs :=
            Int.natCast_dvd.mp (by simpa using he.2)
          exact (hp.pow_dvd_iff_le_factorization (hnzS u hu)).mp hdvdN
        calc
          _ ≤ (Finset.Icc 1 ((m - (u : ℤ)).natAbs.factorization p)).card :=
            Finset.card_le_card hsubE
          _ = (m - (u : ℤ)).natAbs.factorization p := by simp [Nat.card_Icc]
      -- Now for each `e ∈ Icc 1 (Nat.log p r)`, deleting `h` elements loses at most `h` multiples!
      have hloss : ∀ e ∈ Finset.Icc 1 (Nat.log p r),
          r / p ^ e ≤ h + (S.filter (fun (u : ℕ) => ((p ^ e : ℕ) : ℤ) ∣ m - (u : ℤ))).card := by
        intro e _
        have hall := card_multiples_consecutive_int m r (p ^ e) (pow_pos hp.pos e)
        let A := (Finset.range r).filter (fun (u : ℕ) => ((p ^ e : ℕ) : ℤ) ∣ m - (u : ℤ))
        have hsubA : A ⊆ (S.filter (fun (u : ℕ) => ((p ^ e : ℕ) : ℤ) ∣ m - (u : ℤ))) ∪
            (Finset.range r \ S) := by
          intro u hu
          simp only [A, Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff] at hu ⊢
          by_cases huS : u ∈ S
          · left; exact ⟨huS, hu.2⟩
          · right; exact ⟨hu.1, huS⟩
        have hcard_diff : (Finset.range r \ S).card = h := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hSsub, Finset.card_range]
          omega
        have hleA := (Finset.card_le_card hsubA).trans (Finset.card_union_le _ _)
        dsimp only [A] at hleA
        rw [hcard_diff] at hleA
        omega
      have hsum_le := Finset.sum_le_sum hloss
      rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, smul_eq_mul] at hsum_le
      -- Wait: `Finset.Ico 1 (Nat.log p r + 1) = Finset.Icc 1 (Nat.log p r)`.
      have hIco : Finset.Ico 1 (Nat.log p r + 1) = Finset.Icc 1 (Nat.log p r) := rfl
      rw [hIco]
      have hmul_le : Nat.log p r * h ≤ h * Nat.log p n := by
        rw [mul_comm (Nat.log p r) h]
        exact Nat.mul_le_mul_left h hlog_le
      omega
    · -- If `p > r`, `Nat.log p r = 0`, so `v_p(r!) = 0`!
      have hpr_lt : r < p := by omega
      have hlog0 : Nat.log p r = 0 := Nat.log_eq_zero_iff.mpr (Or.inl hpr_lt)
      simp [hlog0]
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

/-! ## Part 4: Real tail envelope `K_n(t)` and the Stirling limit `I(τ)` -/

/-- Envelope `K_n(t) = (t + 1)_n / n! = ∏_{k=1}^n (t + k) / k`. -/
def envelopeK (n : ℕ) (t : ℝ) : ℝ :=
  risingFac (t + 1) n / (Nat.factorial n : ℝ)

/-- Limiting growth function `I(τ) = (1 + τ) log (1 + τ) - τ log τ`. -/
def growthRateI (τ : ℝ) : ℝ :=
  (1 + τ) * Real.log (1 + τ) - τ * Real.log τ

lemma factorial_eq_prod_range (m : ℕ) :
    (Nat.factorial m : ℝ) = ∏ k ∈ Finset.range m, ((k : ℝ) + 1) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, Finset.prod_range_succ, ih]
    push_cast
    ring

lemma envelopeK_eq_prod (n : ℕ) (t : ℝ) :
    envelopeK n t = ∏ k ∈ Finset.range n, ((t + (k : ℝ) + 1) / ((k : ℝ) + 1)) := by
  unfold envelopeK risingFac
  rw [factorial_eq_prod_range n, ← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro k _
  ring

lemma envelopeK_pos (n : ℕ) {t : ℝ} (ht : 0 < t) : 0 < envelopeK n t := by
  rw [envelopeK_eq_prod]
  apply Finset.prod_pos
  intro k _
  positivity

/-- Exact relation `R_n(t) = t^(-s) * K_n(t)^(-s)` for `t > 0`. -/
lemma commonKernel_eq_inv_envelopeK (n s : ℕ) {t : ℝ} (ht : 0 < t) :
    commonKernel n s t = (t ^ s)⁻¹ * (envelopeK n t ^ s)⁻¹ := by
  unfold commonKernel envelopeK
  have hrf : risingFac t (n + 1) = t * risingFac (t + 1) n := by
    unfold risingFac
    rw [Finset.prod_range_succ', mul_comm]
    simp only [Nat.cast_zero, add_zero, Nat.cast_add, Nat.cast_one]
    congr 1
    apply Finset.prod_congr rfl
    intro k _
    ring
  rw [hrf, mul_pow, div_pow]
  have hfac : (Nat.factorial n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hrfpos : 0 < risingFac (t + 1) n := by
    unfold risingFac
    apply Finset.prod_pos
    intro k _
    positivity
  field_simp

/-- Partial-block bound without `2^n` loss (`paper.tex` Section 9):
for `r' ≤ n` and `t ≥ n`, `∏_{u=0}^{r'-1} (t + n - u) / r'! ≤ K_n(t)`. -/
theorem partial_block_le_envelopeK {n r' : ℕ} (hr : r' ≤ n) {t : ℝ} (ht : (n : ℝ) ≤ t) :
    (∏ u ∈ Finset.range r', (t + (n : ℝ) - (u : ℝ))) / (Nat.factorial r' : ℝ) ≤
      envelopeK n t := by
  have hnum : ∏ u ∈ Finset.range r', (t + (n : ℝ) - (u : ℝ)) =
      ∏ k ∈ Finset.Ico (n - r') n, (t + (k : ℝ) + 1) := by
    apply Finset.prod_bij (fun u _ => n - 1 - u)
    · intro u hu
      simp only [Finset.mem_range] at hu
      simp only [Finset.mem_Ico]
      omega
    · intro u₁ hu₁ u₂ hu₂ heq
      simp only [Finset.mem_range] at hu₁ hu₂
      omega
    · intro k hk
      simp only [Finset.mem_Ico] at hk
      refine ⟨n - 1 - k, Finset.mem_range.mpr (by omega), by omega⟩
    · intro u hu
      simp only [Finset.mem_range] at hu
      rw [Nat.cast_sub (by omega : u ≤ n - 1), Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      ring
  have hfac : (Nat.factorial r' : ℝ) = ∏ k ∈ Finset.range r', ((k : ℝ) + 1) :=
    factorial_eq_prod_range r'
  have hK : envelopeK n t =
      (∏ k ∈ Finset.range (n - r'), (t + (k : ℝ) + 1)) *
      (∏ k ∈ Finset.Ico (n - r') n, (t + (k : ℝ) + 1)) /
      ((∏ k ∈ Finset.range r', ((k : ℝ) + 1)) *
       (∏ k ∈ Finset.Ico r' n, ((k : ℝ) + 1))) := by
    unfold envelopeK risingFac
    have hsplit1 : ∏ k ∈ Finset.range n, (t + 1 + (k : ℝ)) =
        (∏ k ∈ Finset.range (n - r'), (t + (k : ℝ) + 1)) *
        (∏ k ∈ Finset.Ico (n - r') n, (t + (k : ℝ) + 1)) := by
      have hIco : Finset.range n = Finset.range (n - r') ∪ Finset.Ico (n - r') n := by
        ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      have hdisj : Disjoint (Finset.range (n - r')) (Finset.Ico (n - r') n) := by
        rw [Finset.disjoint_left]
        intro k hk1 hk2
        simp only [Finset.mem_range] at hk1
        simp only [Finset.mem_Ico] at hk2
        omega
      rw [hIco, Finset.prod_union hdisj]
      congr 1 <;> apply Finset.prod_congr rfl <;> intro k _ <;> ring
    have hsplit2 : (Nat.factorial n : ℝ) =
        (∏ k ∈ Finset.range r', ((k : ℝ) + 1)) *
        (∏ k ∈ Finset.Ico r' n, ((k : ℝ) + 1)) := by
      rw [factorial_eq_prod_range n]
      have hIco : Finset.range n = Finset.range r' ∪ Finset.Ico r' n := by
        ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      have hdisj : Disjoint (Finset.range r') (Finset.Ico r' n) := by
        rw [Finset.disjoint_left]
        intro k hk1 hk2
        simp only [Finset.mem_range] at hk1
        simp only [Finset.mem_Ico] at hk2
        omega
      rw [hIco, Finset.prod_union hdisj]
    rw [hsplit1, hsplit2]
  rw [hnum, hfac, hK]
  -- Compare `∏_{k < n-r'} (t + k + 1)` vs `∏_{k ∈ Ico r' n} (k + 1)`: both have `n - r'` factors,
  -- and every factor on the left is `≥ n + 1 ≥ k + 1`!
  have hcomp : ∏ k ∈ Finset.Ico r' n, ((k : ℝ) + 1) ≤
      ∏ k ∈ Finset.range (n - r'), (t + (k : ℝ) + 1) := by
    have hshift : ∏ k ∈ Finset.Ico r' n, ((k : ℝ) + 1) =
        ∏ k ∈ Finset.range (n - r'), ((r' : ℝ) + (k : ℝ) + 1) := by
      apply Finset.prod_bij (fun k _ => k - r')
      · intro k hk; simp only [Finset.mem_Ico] at hk; simp only [Finset.mem_range]; omega
      · intro k₁ hk₁ k₂ hk₂ heq; simp only [Finset.mem_Ico] at hk₁ hk₂; omega
      · intro j hj; simp only [Finset.mem_range] at hj
        refine ⟨r' + j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro k hk; simp only [Finset.mem_Ico] at hk
        rw [Nat.cast_sub hk.1]; ring
    rw [hshift]
    have hprod_le : ∀ (m : ℕ) (f g : ℕ → ℝ),
        (∀ k < m, 0 ≤ f k) → (∀ k < m, f k ≤ g k) →
        ∏ k ∈ Finset.range m, f k ≤ ∏ k ∈ Finset.range m, g k := by
      intro m f g hf hfg
      induction m with
      | zero => simp
      | succ k ih =>
        rw [Finset.prod_range_succ, Finset.prod_range_succ]
        exact mul_le_mul (ih (fun j hj => hf j (by omega)) (fun j hj => hfg j (by omega)))
          (hfg k (Nat.lt_succ_self k)) (hf k (Nat.lt_succ_self k))
          (Finset.prod_nonneg (fun j hj =>
            (hf j (by simp at hj; omega)).trans (hfg j (by simp at hj; omega))))
    apply hprod_le
    · intro k _; positivity
    · intro k _
      have hrR : (r' : ℝ) ≤ (n : ℝ) := by exact_mod_cast hr
      linarith
  have hA : 0 ≤ ∏ k ∈ Finset.Ico (n - r') n, (t + (k : ℝ) + 1) :=
    Finset.prod_nonneg (fun k _ => by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith)
  have hB : 0 < ∏ k ∈ Finset.range r', ((k : ℝ) + 1) := Finset.prod_pos (fun k _ => by positivity)
  have hC : 0 < ∏ k ∈ Finset.Ico r' n, ((k : ℝ) + 1) := Finset.prod_pos (fun k _ => by positivity)
  rw [div_le_div_iff₀ hB (mul_pos hB hC)]
  have hAB : 0 ≤ (∏ k ∈ Finset.Ico (n - r') n, (t + (k : ℝ) + 1)) *
      (∏ k ∈ Finset.range r', ((k : ℝ) + 1)) := mul_nonneg hA hB.le
  calc
    (∏ k ∈ Finset.Ico (n - r') n, (t + (k : ℝ) + 1)) *
        ((∏ k ∈ Finset.range r', ((k : ℝ) + 1)) * ∏ k ∈ Finset.Ico r' n, ((k : ℝ) + 1))
      = ((∏ k ∈ Finset.Ico (n - r') n, (t + (k : ℝ) + 1)) * ∏ k ∈ Finset.range r', ((k : ℝ) + 1)) *
          ∏ k ∈ Finset.Ico r' n, ((k : ℝ) + 1) := by ring
    _ ≤ ((∏ k ∈ Finset.Ico (n - r') n, (t + (k : ℝ) + 1)) * ∏ k ∈ Finset.range r', ((k : ℝ) + 1)) *
          ∏ k ∈ Finset.range (n - r'), (t + (k : ℝ) + 1) := mul_le_mul_of_nonneg_left hcomp hAB
    _ = ((∏ k ∈ Finset.range (n - r'), (t + (k : ℝ) + 1)) *
          ∏ k ∈ Finset.Ico (n - r') n, (t + (k : ℝ) + 1)) *
          ∏ k ∈ Finset.range r', ((k : ℝ) + 1) := by ring

/-- Exact limit `log (K_n(τ * n)) / n → I(τ) = (1 + τ) log (1 + τ) - τ log τ` for `τ > 0`. -/
theorem log_envelopeK_div_tendsto {τ : ℝ} (hτ : 0 < τ) :
    Tendsto (fun n : ℕ => Real.log (envelopeK n (τ * (n : ℝ))) / (n : ℝ))
      atTop (nhds (growthRateI τ)) := by
  -- Use Riemann-sum squeeze for the decreasing continuous function `f(x) = log ((τ + x) / x)` on `(0, 1]`.
  -- Actually `log(K_n(τ n)) = ∑_{k=1}^n log(τ + k/n) - ∑_{k=1}^n log(k/n)`.
  -- Better: `g(x) = log(τ + x)` is increasing on `[0, 1]` and `h(x) = log x` is increasing on `(0, 1]`.
  -- So `∫_0^1 log(τ + x) dx` and `∫_0^1 log x dx = -1` squeeze the two sums cleanly!
  have hint1 : ∫ x in (0 : ℝ)..1, Real.log (τ + x) =
      (1 + τ) * Real.log (1 + τ) - τ * Real.log τ - 1 := by
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t => (t + τ) * Real.log (t + τ) - t) (Real.log (τ + x)) x := by
      intro x hx
      rw [Set.uIcc_of_le zero_le_one] at hx
      have hpos : 0 < x + τ := by linarith [hx.1]
      have h1 : HasDerivAt (fun t => t + τ) 1 x := (hasDerivAt_id x).add_const τ
      have h2 : HasDerivAt (fun t => Real.log (t + τ)) (1 / (x + τ)) x := by
        simpa using h1.log hpos.ne'
      have h3 := (h1.fun_mul h2).fun_sub (hasDerivAt_id x)
      have h3' := h3.congr_deriv (by
        have hne : x + τ ≠ 0 := hpos.ne'
        rw [one_mul, mul_one_div_cancel hne, add_sub_cancel_right, add_comm])
      simpa using h3'
    have hcont : ContinuousOn (fun x => Real.log (τ + x)) (Set.uIcc (0 : ℝ) 1) := by
      intro x hx
      rw [Set.uIcc_of_le zero_le_one] at hx
      exact (ContinuousAt.log (continuousAt_const.add continuousAt_id)
        (by change τ + x ≠ 0; linarith [hx.1])).continuousWithinAt
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable)]
    ring_nf
  -- For `n ≥ 1`, `log(K_n(τ n)) / n = (1/n) ∑_{k=1}^n log(τ + k/n) - (1/n) ∑_{k=1}^n log(k/n)`.
  have hsplit : ∀ n : ℕ, 0 < n →
      Real.log (envelopeK n (τ * (n : ℝ))) / (n : ℝ) =
      (∑ k ∈ Finset.range n, Real.log (τ + ((k : ℝ) + 1) / (n : ℝ))) / (n : ℝ) -
      (∑ k ∈ Finset.range n, Real.log (((k : ℝ) + 1) / (n : ℝ))) / (n : ℝ) := by
    intro n hn
    have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [envelopeK_eq_prod, Real.log_prod]
    · rw [← sub_div, ← Finset.sum_sub_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro k _
      have ha : 0 < τ + ((k : ℝ) + 1) / (n : ℝ) := by positivity
      have hb : 0 < ((k : ℝ) + 1) / (n : ℝ) := by positivity
      have heq : (τ * (n : ℝ) + (k : ℝ) + 1) / ((k : ℝ) + 1) =
          (τ + ((k : ℝ) + 1) / (n : ℝ)) / (((k : ℝ) + 1) / (n : ℝ)) := by
        field_simp
        ring
      rw [heq, Real.log_div ha.ne' hb.ne']
    · intro k _
      exact ne_of_gt (by positivity)
  -- Part A: `(1/n) ∑_{k=0}^{n-1} log(τ + (k+1)/n) → ∫_0^1 log(τ + x) dx` by monotonicity squeeze.
  have hlimA : Tendsto (fun n : ℕ =>
      (∑ k ∈ Finset.range n, Real.log (τ + ((k : ℝ) + 1) / (n : ℝ))) / (n : ℝ))
      atTop (nhds ((1 + τ) * Real.log (1 + τ) - τ * Real.log τ - 1)) := by
    rw [← hint1]
    -- Upper Riemann sum of increasing `f(x) = log(τ + x)` satisfies:
    -- `∫_0^1 f ≤ (1/n) ∑_{k=1}^n f(k/n) ≤ ∫_0^1 f + (f(1) - f(0)) / n`.
    have hupper : Tendsto (fun n : ℕ => (Real.log (τ + 1) - Real.log τ) / (n : ℝ))
        atTop (nhds 0) := tendsto_const_div_atTop_nhds_zero_nat _
    have hdiff : Tendsto (fun n : ℕ =>
        (∑ k ∈ Finset.range n, Real.log (τ + ((k : ℝ) + 1) / (n : ℝ))) / (n : ℝ) -
        ∫ x in (0 : ℝ)..1, Real.log (τ + x)) atTop (nhds 0) := by
      refine squeeze_zero' ?_ ?_ hupper
      · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
        have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
        -- Split `∫_0^1` into `∑_{k=0}^{n-1} ∫_{k/n}^{(k+1)/n}`.
        have hpart : ∫ x in (0 : ℝ)..1, Real.log (τ + x) =
            ∑ k ∈ Finset.range n, ∫ x in ((k : ℝ) / n)..(((k : ℝ) + 1) / n), Real.log (τ + x) := by
          have hcont : ∀ k ∈ Finset.range n,
              IntervalIntegrable (fun x => Real.log (τ + x)) MeasureTheory.volume
                ((k : ℝ) / n) (((k : ℝ) + 1) / n) := by
            intro k _
            apply ContinuousOn.intervalIntegrable
            intro x hx
            rw [Set.uIcc_of_le (by apply div_le_div_of_nonneg_right _ hnpos.le; linarith)] at hx
            have hk0 : (0 : ℝ) ≤ (k : ℝ) / n := by positivity
            exact (ContinuousAt.log (continuousAt_const.add continuousAt_id)
              (by change τ + x ≠ 0; linarith [hx.1])).continuousWithinAt
          have htele := intervalIntegral.sum_integral_adjacent_intervals (μ := MeasureTheory.volume)
            (f := fun x => Real.log (τ + x))
            (a := fun k : ℕ => (k : ℝ) / (n : ℝ)) (n := n) (fun k hk => by
              simpa [Nat.cast_add, Nat.cast_one] using hcont k (Finset.mem_range.mpr hk))
          simpa [Nat.cast_zero, zero_div, div_self hnpos.ne'] using htele.symm
        rw [hpart, Finset.sum_div, sub_nonneg]
        apply Finset.sum_le_sum
        intro k _
        have hle : (k : ℝ) / n ≤ ((k : ℝ) + 1) / n :=
          div_le_div_of_nonneg_right (by linarith) hnpos.le
        have hbd : ∫ x in ((k : ℝ) / n)..(((k : ℝ) + 1) / n), Real.log (τ + x) ≤
            ∫ _ in ((k : ℝ) / n)..(((k : ℝ) + 1) / n), Real.log (τ + ((k : ℝ) + 1) / n) := by
          apply intervalIntegral.integral_mono_on hle
          · apply ContinuousOn.intervalIntegrable
            intro x hx
            rw [Set.uIcc_of_le hle] at hx
            have hk0 : (0 : ℝ) ≤ (k : ℝ) / n := by positivity
            exact (ContinuousAt.log (continuousAt_const.add continuousAt_id)
              (by change τ + x ≠ 0; linarith [hx.1])).continuousWithinAt
          · exact intervalIntegrable_const
          · intro x hx
            have hk0 : (0 : ℝ) ≤ (k : ℝ) / n := by positivity
            exact Real.log_le_log (by linarith [hx.1]) (by linarith [hx.2])
        rw [intervalIntegral.integral_const, smul_eq_mul] at hbd
        have hwid : ((k : ℝ) + 1) / n - (k : ℝ) / n = 1 / n := by ring
        rw [hwid, one_div_mul_eq_div] at hbd
        exact hbd
      · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
        have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
        have hpart : ∫ x in (0 : ℝ)..1, Real.log (τ + x) =
            ∑ k ∈ Finset.range n, ∫ x in ((k : ℝ) / n)..(((k : ℝ) + 1) / n), Real.log (τ + x) := by
          have hcont : ∀ k ∈ Finset.range n,
              IntervalIntegrable (fun x => Real.log (τ + x)) MeasureTheory.volume
                ((k : ℝ) / n) (((k : ℝ) + 1) / n) := by
            intro k _
            apply ContinuousOn.intervalIntegrable
            intro x hx
            rw [Set.uIcc_of_le (by apply div_le_div_of_nonneg_right _ hnpos.le; linarith)] at hx
            have hk0 : (0 : ℝ) ≤ (k : ℝ) / n := by positivity
            exact (ContinuousAt.log (continuousAt_const.add continuousAt_id)
              (by change τ + x ≠ 0; linarith [hx.1])).continuousWithinAt
          have htele := intervalIntegral.sum_integral_adjacent_intervals (μ := MeasureTheory.volume)
            (f := fun x => Real.log (τ + x))
            (a := fun k : ℕ => (k : ℝ) / (n : ℝ)) (n := n) (fun k hk => by
              simpa [Nat.cast_add, Nat.cast_one] using hcont k (Finset.mem_range.mpr hk))
          simpa [Nat.cast_zero, zero_div, div_self hnpos.ne'] using htele.symm
        have hlow : (∑ k ∈ Finset.range n, Real.log (τ + (k : ℝ) / n)) / (n : ℝ) ≤
            ∫ x in (0 : ℝ)..1, Real.log (τ + x) := by
          rw [hpart, Finset.sum_div]
          apply Finset.sum_le_sum
          intro k _
          have hle : (k : ℝ) / n ≤ ((k : ℝ) + 1) / n :=
            div_le_div_of_nonneg_right (by linarith) hnpos.le
          have hbd : ∫ _ in ((k : ℝ) / n)..(((k : ℝ) + 1) / n), Real.log (τ + (k : ℝ) / n) ≤
              ∫ x in ((k : ℝ) / n)..(((k : ℝ) + 1) / n), Real.log (τ + x) := by
            apply intervalIntegral.integral_mono_on hle intervalIntegrable_const
            · apply ContinuousOn.intervalIntegrable
              intro x hx
              rw [Set.uIcc_of_le hle] at hx
              have hk0 : (0 : ℝ) ≤ (k : ℝ) / n := by positivity
              exact (ContinuousAt.log (continuousAt_const.add continuousAt_id)
                (by change τ + x ≠ 0; linarith [hx.1])).continuousWithinAt
            · intro x hx
              exact Real.log_le_log (by positivity) (by linarith [hx.1])
          rw [intervalIntegral.integral_const, smul_eq_mul] at hbd
          have hwid : ((k : ℝ) + 1) / n - (k : ℝ) / n = 1 / n := by ring
          rw [hwid, one_div_mul_eq_div] at hbd
          exact hbd
        -- Telescope `(∑_{k=0}^{n-1} f((k+1)/n) - ∑_{k=0}^{n-1} f(k/n)) = f(1) - f(0)`!
        have htele : (∑ k ∈ Finset.range n, Real.log (τ + ((k : ℝ) + 1) / n)) -
            (∑ k ∈ Finset.range n, Real.log (τ + (k : ℝ) / n)) =
            Real.log (τ + 1) - Real.log τ := by
          rw [← Finset.sum_sub_distrib]
          have h1 := Finset.sum_range_sub (fun k : ℕ => Real.log (τ + (k : ℝ) / n)) n
          simpa [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_div, add_zero, div_self hnpos.ne'] using h1
        have hdiv_eq : (∑ k ∈ Finset.range n, Real.log (τ + ((k : ℝ) + 1) / n)) / (n : ℝ) -
            (∑ k ∈ Finset.range n, Real.log (τ + (k : ℝ) / n)) / (n : ℝ) =
            (Real.log (τ + 1) - Real.log τ) / (n : ℝ) := by
          rw [← sub_div, htele]
        linarith
    have hadd := hdiff.add_const (∫ x in (0 : ℝ)..1, Real.log (τ + x))
    simpa using hadd
  -- Part B: `(1/n) ∑_{k=0}^{n-1} log((k+1)/n) → -1` (elementary Stirling: `log(n!) - n log n = -n + O(log n)`).
  have hlimB : Tendsto (fun n : ℕ =>
      (∑ k ∈ Finset.range n, Real.log (((k : ℝ) + 1) / (n : ℝ))) / (n : ℝ))
      atTop (nhds (-1)) := by
    -- Rewrite as `(log(n!) - n log n) / n` and squeeze with `∫_1^n log x dx = n log n - n + 1`:
    -- `n log n - n + 1 ≤ log(n!) ≤ n log n - n + 1 + log n`.
    have hfac_bounds : ∀ n : ℕ, 0 < n →
        (n : ℝ) * Real.log (n : ℝ) - (n : ℝ) + 1 ≤ Real.log (Nat.factorial n : ℝ) ∧
        Real.log (Nat.factorial n : ℝ) ≤ (n : ℝ) * Real.log (n : ℝ) - (n : ℝ) + 1 + Real.log (n : ℝ) := by
      intro n hn
      have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have h1le : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hfac_log : Real.log (Nat.factorial n : ℝ) =
          ∑ k ∈ Finset.Icc 1 n, Real.log (k : ℝ) := by
        rw [factorial_eq_prod_range n, Real.log_prod (fun k _ => by positivity)]
        apply Finset.sum_bij (fun k _ => k + 1)
        · intro k hk; simp only [Finset.mem_range] at hk; simp only [Finset.mem_Icc]; omega
        · intro k₁ _ k₂ _ heq; omega
        · intro m hm; simp only [Finset.mem_Icc] at hm
          refine ⟨m - 1, Finset.mem_range.mpr (by omega), by omega⟩
        · intro k _; push_cast; rfl
      have hint_log : ∫ x in (1 : ℝ)..(n : ℝ), Real.log x = (n : ℝ) * Real.log (n : ℝ) - (n : ℝ) + 1 := by
        rw [integral_log]
        simp
      have hpart : ∫ x in (1 : ℝ)..(n : ℝ), Real.log x =
          ∑ k ∈ Finset.range (n - 1), ∫ x in ((k : ℝ) + 1)..((k : ℝ) + 2), Real.log x := by
        have htele := intervalIntegral.sum_integral_adjacent_intervals (μ := MeasureTheory.volume)
          (f := Real.log)
          (a := fun k : ℕ => (k : ℝ) + 1) (n := n - 1) (fun k _ => by
            apply ContinuousOn.intervalIntegrable
            intro x hx
            have hle : (k : ℝ) + 1 ≤ ((k + 1 : ℕ) : ℝ) + 1 := by push_cast; linarith
            rw [Set.uIcc_of_le hle] at hx
            exact (Real.continuousAt_log (ne_of_gt (by linarith [hx.1]))).continuousWithinAt)
        rw [Nat.cast_sub hn, Nat.cast_one, sub_add_cancel] at htele
        have hrew : ∑ k ∈ Finset.range (n - 1), ∫ x in ((k : ℝ) + 1)..(((k + 1 : ℕ) : ℝ) + 1), Real.log x =
            ∑ k ∈ Finset.range (n - 1), ∫ x in ((k : ℝ) + 1)..((k : ℝ) + 2), Real.log x := by
          apply Finset.sum_congr rfl
          intro k _
          push_cast
          ring_nf
        rw [← hrew]
        simpa [Nat.cast_zero, zero_add] using htele.symm
      have hlo_sum : ∑ k ∈ Finset.range (n - 1), Real.log ((k : ℝ) + 1) ≤
          ∫ x in (1 : ℝ)..(n : ℝ), Real.log x := by
        rw [hpart]
        apply Finset.sum_le_sum
        intro k _
        have hbd : ∫ _ in ((k : ℝ) + 1)..((k : ℝ) + 2), Real.log ((k : ℝ) + 1) ≤
            ∫ x in ((k : ℝ) + 1)..((k : ℝ) + 2), Real.log x := by
          apply intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
          · apply ContinuousOn.intervalIntegrable
            intro x hx
            rw [Set.uIcc_of_le (by linarith)] at hx
            exact (Real.continuousAt_log (ne_of_gt (by linarith [hx.1]))).continuousWithinAt
          · intro x hx
            exact Real.log_le_log (by positivity) hx.1
        rw [intervalIntegral.integral_const, smul_eq_mul] at hbd
        linarith
      have hhi_sum : ∫ x in (1 : ℝ)..(n : ℝ), Real.log x ≤
          ∑ k ∈ Finset.range (n - 1), Real.log ((k : ℝ) + 2) := by
        rw [hpart]
        apply Finset.sum_le_sum
        intro k _
        have hbd : ∫ x in ((k : ℝ) + 1)..((k : ℝ) + 2), Real.log x ≤
            ∫ _ in ((k : ℝ) + 1)..((k : ℝ) + 2), Real.log ((k : ℝ) + 2) := by
          apply intervalIntegral.integral_mono_on (by linarith)
          · apply ContinuousOn.intervalIntegrable
            intro x hx
            rw [Set.uIcc_of_le (by linarith)] at hx
            exact (Real.continuousAt_log (ne_of_gt (by linarith [hx.1]))).continuousWithinAt
          · exact intervalIntegrable_const
          · intro x hx
            exact Real.log_le_log (by linarith [hx.1]) hx.2
        rw [intervalIntegral.integral_const, smul_eq_mul] at hbd
        linarith
      have hIcc1 : ∑ k ∈ Finset.Icc 1 n, Real.log (k : ℝ) =
          (∑ k ∈ Finset.range (n - 1), Real.log ((k : ℝ) + 1)) + Real.log (n : ℝ) := by
        have hs : ∑ k ∈ Finset.Icc 1 n, Real.log (k : ℝ) =
            ∑ k ∈ Finset.range n, Real.log ((k : ℝ) + 1) := by
          apply Finset.sum_bij (fun k _ => k - 1)
          · intro k hk; simp only [Finset.mem_Icc] at hk; simp only [Finset.mem_range]; omega
          · intro k₁ hk₁ k₂ hk₂ heq; simp only [Finset.mem_Icc] at hk₁ hk₂; omega
          · intro j hj; simp only [Finset.mem_range] at hj
            refine ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro k hk; simp only [Finset.mem_Icc] at hk
            rw [Nat.cast_sub hk.1, Nat.cast_one, sub_add_cancel]
        rw [hs, show Finset.range n = Finset.range ((n - 1) + 1) by rw [Nat.sub_add_cancel hn],
            Finset.sum_range_succ, Nat.cast_sub hn, Nat.cast_one, sub_add_cancel]
      have hIcc2 : ∑ k ∈ Finset.Icc 1 n, Real.log (k : ℝ) =
          ∑ k ∈ Finset.range (n - 1), Real.log ((k : ℝ) + 2) := by
        have hs : ∑ k ∈ Finset.Icc 1 n, Real.log (k : ℝ) =
            ∑ k ∈ Finset.range n, Real.log ((k : ℝ) + 1) := by
          apply Finset.sum_bij (fun k _ => k - 1)
          · intro k hk; simp only [Finset.mem_Icc] at hk; simp only [Finset.mem_range]; omega
          · intro k₁ hk₁ k₂ hk₂ heq; simp only [Finset.mem_Icc] at hk₁ hk₂; omega
          · intro j hj; simp only [Finset.mem_range] at hj
            refine ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro k hk; simp only [Finset.mem_Icc] at hk
            rw [Nat.cast_sub hk.1, Nat.cast_one, sub_add_cancel]
        rw [hs, show Finset.range n = Finset.range ((n - 1) + 1) by rw [Nat.sub_add_cancel hn],
            Finset.sum_range_succ']
        simp only [Nat.cast_zero, zero_add, Real.log_one, add_zero]
        apply Finset.sum_congr rfl
        intro k _
        push_cast
        ring_nf
      rw [hfac_log]
      constructor <;> linarith
    have hdiff : Tendsto (fun n : ℕ =>
        (∑ k ∈ Finset.range n, Real.log (((k : ℝ) + 1) / (n : ℝ))) / (n : ℝ) - (-1))
        atTop (nhds 0) := by
      have hup : Tendsto (fun n : ℕ => (1 + Real.log (n : ℝ)) / (n : ℝ)) atTop (nhds 0) := by
        have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) atTop (nhds 0) :=
          tendsto_const_div_atTop_nhds_zero_nat 1
        have h2 : Tendsto (fun n : ℕ => Real.log (n : ℝ) / (n : ℝ)) atTop (nhds 0) := by
          have := Real.tendsto_pow_log_div_pow_atTop 1 1 one_pos
          simp only [rpow_one] at this
          exact this.comp tendsto_natCast_atTop_atTop
        simpa [add_div] using h1.add h2
      refine squeeze_zero' ?_ ?_ hup
      · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
        have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
        have hsum_eq : ∑ k ∈ Finset.range n, Real.log (((k : ℝ) + 1) / (n : ℝ)) =
            Real.log (Nat.factorial n : ℝ) - (n : ℝ) * Real.log (n : ℝ) := by
          have h1 : ∑ k ∈ Finset.range n, Real.log (((k : ℝ) + 1) / (n : ℝ)) =
              (∑ k ∈ Finset.range n, Real.log ((k : ℝ) + 1)) - (n : ℝ) * Real.log (n : ℝ) := by
            have hcongr : ∀ k ∈ Finset.range n,
                Real.log (((k : ℝ) + 1) / (n : ℝ)) = Real.log ((k : ℝ) + 1) - Real.log (n : ℝ) :=
              fun k _ => Real.log_div (by positivity) hnpos.ne'
            rw [Finset.sum_congr rfl hcongr, Finset.sum_sub_distrib, Finset.sum_const,
                Finset.card_range, nsmul_eq_mul]
          rw [h1, factorial_eq_prod_range n, Real.log_prod (fun k _ => by positivity)]
        rw [hsum_eq]
        have hb := (hfac_bounds n hn).1
        rw [sub_neg_eq_add]
        have hdiv : (Real.log (Nat.factorial n : ℝ) - (n : ℝ) * Real.log (n : ℝ)) / (n : ℝ) + 1 =
            (Real.log (Nat.factorial n : ℝ) - (n : ℝ) * Real.log (n : ℝ) + (n : ℝ)) / (n : ℝ) := by
          field_simp
        rw [hdiv]
        exact div_nonneg (by linarith) hnpos.le
      · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
        have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
        have hsum_eq : ∑ k ∈ Finset.range n, Real.log (((k : ℝ) + 1) / (n : ℝ)) =
            Real.log (Nat.factorial n : ℝ) - (n : ℝ) * Real.log (n : ℝ) := by
          have h1 : ∑ k ∈ Finset.range n, Real.log (((k : ℝ) + 1) / (n : ℝ)) =
              (∑ k ∈ Finset.range n, Real.log ((k : ℝ) + 1)) - (n : ℝ) * Real.log (n : ℝ) := by
            have hcongr : ∀ k ∈ Finset.range n,
                Real.log (((k : ℝ) + 1) / (n : ℝ)) = Real.log ((k : ℝ) + 1) - Real.log (n : ℝ) :=
              fun k _ => Real.log_div (by positivity) hnpos.ne'
            rw [Finset.sum_congr rfl hcongr, Finset.sum_sub_distrib, Finset.sum_const,
                Finset.card_range, nsmul_eq_mul]
          rw [h1, factorial_eq_prod_range n, Real.log_prod (fun k _ => by positivity)]
        rw [hsum_eq, sub_neg_eq_add]
        have hb := (hfac_bounds n hn).2
        have hdiv : (Real.log (Nat.factorial n : ℝ) - (n : ℝ) * Real.log (n : ℝ)) / (n : ℝ) + 1 =
            (Real.log (Nat.factorial n : ℝ) - (n : ℝ) * Real.log (n : ℝ) + (n : ℝ)) / (n : ℝ) := by
          field_simp
        rw [hdiv]
        exact div_le_div_of_nonneg_right (by linarith) hnpos.le
    have hadd := hdiff.add_const (-1 : ℝ)
    simpa using hadd
  have hsub := hlimA.sub hlimB
  have hval : ((1 + τ) * Real.log (1 + τ) - τ * Real.log τ - 1) - (-1) = growthRateI τ := by
    unfold growthRateI; ring
  rw [hval] at hsub
  refine hsub.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  exact (hsplit n hn).symm

end OddZetaCount
