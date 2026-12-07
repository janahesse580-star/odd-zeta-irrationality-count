import OddZetaCount.BinomialKernel
import OddZetaCount.Nonvanishing
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic

/-!
# Elementary Siegel Lemma, Denominator Row-Clearing, and Envelope Bounds

Reusable infrastructure shared by `FiniteCutoffs` (`paper.tex` Section 9) and
`MainCountingTheorem` (`advances/paper.tex`):
1. `siegel_pigeonhole_int`: elementary pigeonhole Siegel lemma over `ℤ` with explicit height bound.
2. `rowClearMul d₀ D = d₀^D * ∏_{q ∈ d₀.primeFactors} q^(D / (q - 1))` and exact clearing
   theorems `rowClearMul_clears_choosePolyQ`, `rowClearMul_clears_basisV`, `rowClearMul_clears_basisE`.
3. Uniform envelope bounds `abs_choosePolyQ_le_envelopeK`, `abs_basisV_le_envelopeK_pow`,
   and `abs_basisE_le_two_envelopeK_pow` for both root constraints (`|x| ≤ (τ + 1/2) n`)
   and real tail points (`t ≥ τ n`).
-/

noncomputable section
set_option autoImplicit false

namespace OddZetaCount

open Finset BigOperators Polynomial Real

/-! ## Part 1: Elementary Siegel Pigeonhole Lemma over `ℤ` -/

/-- Exact finite pigeonhole Siegel lemma: if `(M * H * B + 1) ^ R < (B + 1) ^ M`, any `R × M`
integer matrix `A` with `|A i j| ≤ H` has a nonzero integer kernel vector `x` with `|x j| ≤ B`. -/
theorem siegel_pigeonhole_int_explicit {R M H B : ℕ} (A : Fin R → Fin M → ℤ)
    (hA : ∀ i j, |A i j| ≤ (H : ℤ))
    (hcard : (M * H * B + 1) ^ R < (B + 1) ^ M) :
    ∃ x : Fin M → ℤ, x ≠ 0 ∧ (∀ j, |x j| ≤ (B : ℤ)) ∧ ∀ i, ∑ j : Fin M, A i j * x j = 0 := by
  let Nneg : Fin R → ℤ := fun i => ∑ j : Fin M, max (-(A i j)) 0
  let Ppos : Fin R → ℤ := fun i => ∑ j : Fin M, max (A i j) 0
  have hPN : ∀ i, Ppos i + Nneg i ≤ (M * H : ℤ) := by
    intro i
    dsimp [Ppos, Nneg]
    rw [← Finset.sum_add_distrib]
    calc
      ∑ j : Fin M, (max (A i j) 0 + max (-(A i j)) 0)
        = ∑ j : Fin M, |A i j| := by
            apply Finset.sum_congr rfl
            intro j _
            rcases le_or_gt 0 (A i j) with h | h
            · rw [max_eq_left h, max_eq_right (by omega), abs_of_nonneg h, add_zero]
            · rw [max_eq_right h.le, max_eq_left (by omega), abs_of_neg h, zero_add]
      _ ≤ ∑ _j : Fin M, (H : ℤ) := Finset.sum_le_sum (fun j _ => hA i j)
      _ = (M * H : ℤ) := by simp
  have hrange : ∀ (v : Fin M → Fin (B + 1)) (i : Fin R),
      0 ≤ (∑ j : Fin M, A i j * (v j : ℤ)) + (B : ℤ) * Nneg i ∧
      (∑ j : Fin M, A i j * (v j : ℤ)) + (B : ℤ) * Nneg i ≤ (M * H * B : ℤ) := by
    intro v i
    have hlo : -((B : ℤ) * Nneg i) ≤ ∑ j : Fin M, A i j * (v j : ℤ) := by
      dsimp [Nneg]
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      apply Finset.sum_le_sum
      intro j _
      have hv0 : (0 : ℤ) ≤ (v j : ℤ) := Nat.cast_nonneg _
      have hvB : (v j : ℤ) ≤ (B : ℤ) := by exact_mod_cast Nat.lt_succ_iff.mp (v j).2
      rcases le_or_gt 0 (A i j) with h | h
      · rw [max_eq_right (by omega)]; nlinarith
      · rw [max_eq_left (by omega)]; nlinarith
    have hhi : ∑ j : Fin M, A i j * (v j : ℤ) ≤ (B : ℤ) * Ppos i := by
      dsimp [Ppos]
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j _
      have hv0 : (0 : ℤ) ≤ (v j : ℤ) := Nat.cast_nonneg _
      have hvB : (v j : ℤ) ≤ (B : ℤ) := by exact_mod_cast Nat.lt_succ_iff.mp (v j).2
      rcases le_or_gt 0 (A i j) with h | h
      · rw [max_eq_left h]; nlinarith
      · rw [max_eq_right h.le]; nlinarith
    constructor
    · linarith
    · have h1 := hPN i
      have hB0 : (0 : ℤ) ≤ (B : ℤ) := Nat.cast_nonneg B
      nlinarith
  let F : (Fin M → Fin (B + 1)) → (Fin R → Fin (M * H * B + 1)) := fun v i =>
    ⟨((∑ j : Fin M, A i j * (v j : ℤ)) + (B : ℤ) * Nneg i).toNat, by
      have hr := hrange v i
      have hcast : ((M * H * B : ℕ) : ℤ) = (M : ℤ) * (H : ℤ) * (B : ℤ) := by push_cast; ring
      omega⟩
  have hlt : Fintype.card (Fin R → Fin (M * H * B + 1)) < Fintype.card (Fin M → Fin (B + 1)) := by
    simpa [Fintype.card_fun, Fintype.card_fin] using hcard
  rcases Fintype.exists_ne_map_eq_of_card_lt F hlt with ⟨v₁, v₂, hne, heq⟩
  refine ⟨fun j => (v₁ j : ℤ) - (v₂ j : ℤ), ?_, ?_, ?_⟩
  · intro h0
    apply hne
    funext j
    have hj : (v₁ j : ℤ) - (v₂ j : ℤ) = 0 := congr_fun h0 j
    exact Fin.ext (by omega)
  · intro j
    have h1 : (v₁ j : ℤ) ≤ B := by exact_mod_cast Nat.lt_succ_iff.mp (v₁ j).2
    have h2 : (v₂ j : ℤ) ≤ B := by exact_mod_cast Nat.lt_succ_iff.mp (v₂ j).2
    have h10 : (0 : ℤ) ≤ (v₁ j : ℤ) := Nat.cast_nonneg _
    have h20 : (0 : ℤ) ≤ (v₂ j : ℤ) := Nat.cast_nonneg _
    dsimp only
    rw [abs_le]; constructor <;> omega
  · intro i
    have hi : (F v₁ i).1 = (F v₂ i).1 := congr_arg Fin.val (congr_fun heq i)
    dsimp [F] at hi
    have hr1 := (hrange v₁ i).1
    have hr2 := (hrange v₂ i).1
    have hsum_eq : (∑ j : Fin M, A i j * (v₁ j : ℤ)) + (B : ℤ) * Nneg i =
        (∑ j : Fin M, A i j * (v₂ j : ℤ)) + (B : ℤ) * Nneg i := by omega
    have hsub : ∑ j : Fin M, A i j * (v₁ j : ℤ) - ∑ j : Fin M, A i j * (v₂ j : ℤ) = 0 := by omega
    rw [← Finset.sum_sub_distrib] at hsub
    simpa only [mul_sub] using hsub

/-- Real-exponent form of Siegel's lemma: for `R < M`, there is a nonzero integer kernel vector
`x` with `|x j| ≤ (M * H + 1) ^ (R / (M - R))`. -/
theorem siegel_pigeonhole_int {R M H : ℕ} (hRM : R < M) (A : Fin R → Fin M → ℤ)
    (hA : ∀ i j, |A i j| ≤ (H : ℤ)) :
    ∃ x : Fin M → ℤ, x ≠ 0 ∧
      (∀ j, (|x j| : ℝ) ≤ ((M * H + 1 : ℕ) : ℝ) ^ ((R : ℝ) / ((M - R : ℕ) : ℝ))) ∧
      ∀ i, ∑ j : Fin M, A i j * x j = 0 := by
  let Xr : ℝ := ((M * H + 1 : ℕ) : ℝ) ^ ((R : ℝ) / ((M - R : ℕ) : ℝ))
  let B : ℕ := Nat.floor Xr
  have hXpos : 0 < Xr := Real.rpow_pos_of_pos (by positivity) _
  have hBX : (B : ℝ) ≤ Xr := Nat.floor_le hXpos.le
  have hXlt : Xr < (B + 1 : ℝ) := Nat.lt_floor_add_one Xr
  have hMR : 0 < M - R := by omega
  have hpow_lt : ((M * H + 1 : ℕ) : ℝ) ^ R < ((B + 1 : ℕ) : ℝ) ^ (M - R) := by
    have h1 : Xr ^ (M - R) = ((M * H + 1 : ℕ) : ℝ) ^ R := by
      dsimp [Xr]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      have hne : ((M - R : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hMR.ne'
      rw [div_mul_cancel₀ _ hne, Real.rpow_natCast]
    rw [← h1]
    have hlt' : Xr < ((B + 1 : ℕ) : ℝ) := by push_cast; exact hXlt
    exact pow_lt_pow_left₀ hlt' hXpos.le hMR.ne'
  have hnat_lt : (M * H + 1) ^ R < (B + 1) ^ (M - R) := by exact_mod_cast hpow_lt
  have hcard : (M * H * B + 1) ^ R < (B + 1) ^ M := by
    have h1 : M * H * B + 1 ≤ (M * H + 1) * (B + 1) := by nlinarith
    calc
      (M * H * B + 1) ^ R ≤ ((M * H + 1) * (B + 1)) ^ R := Nat.pow_le_pow_left h1 R
      _ = (M * H + 1) ^ R * (B + 1) ^ R := mul_pow _ _ _
      _ < (B + 1) ^ (M - R) * (B + 1) ^ R :=
          Nat.mul_lt_mul_of_pos_right hnat_lt (Nat.pow_pos (Nat.succ_pos B))
      _ = (B + 1) ^ ((M - R) + R) := (pow_add _ _ _).symm
      _ = (B + 1) ^ M := by rw [Nat.sub_add_cancel hRM.le]
  rcases siegel_pigeonhole_int_explicit A hA hcard with ⟨x, hne, hbd, hker⟩
  refine ⟨x, hne, fun j => ?_, hker⟩
  have h1 : (|x j| : ℝ) ≤ (B : ℝ) := by exact_mod_cast hbd j
  exact h1.trans hBX

/-! ## Part 2: Exact Denominator Row-Clearing (`paper.tex` Section 4) -/

/-- Row clearing multiplier `d₀^D * ∏_{q ∣ d₀ prime} q^(D / (q - 1))`. -/
def rowClearMul (d₀ D : ℕ) : ℕ :=
  d₀ ^ D * ∏ q ∈ d₀.primeFactors, q ^ (D / (q - 1))

lemma rowClearMul_pos {d₀ : ℕ} (hd₀ : 0 < d₀) (D : ℕ) : 0 < rowClearMul d₀ D := by
  unfold rowClearMul
  apply Nat.mul_pos (Nat.pow_pos hd₀)
  exact Finset.prod_pos (fun q hq => Nat.pow_pos (Nat.prime_of_mem_primeFactors hq).pos)

lemma rowClearMul_prime {p : ℕ} (hp : p.Prime) (D : ℕ) :
    rowClearMul p D = p ^ D * p ^ (D / (p - 1)) := by
  unfold rowClearMul
  rw [hp.primeFactors, Finset.prod_singleton]

lemma rowClearMul_mul_dvd {d₀ D₁ D₂ : ℕ} :
    rowClearMul d₀ D₁ * rowClearMul d₀ D₂ ∣ rowClearMul d₀ (D₁ + D₂) := by
  unfold rowClearMul
  have h1 : d₀ ^ D₁ * (∏ q ∈ d₀.primeFactors, q ^ (D₁ / (q - 1))) *
      (d₀ ^ D₂ * ∏ q ∈ d₀.primeFactors, q ^ (D₂ / (q - 1))) =
      d₀ ^ (D₁ + D₂) * ∏ q ∈ d₀.primeFactors, q ^ (D₁ / (q - 1) + D₂ / (q - 1)) := by
    rw [mul_mul_mul_comm, ← pow_add, ← Finset.prod_mul_distrib]
    congr 1
    apply Finset.prod_congr rfl
    intro q _
    exact (pow_add _ _ _).symm
  rw [h1]
  apply Nat.mul_dvd_mul_left
  apply Finset.prod_dvd_prod_of_dvd
  intro q hq
  have hqpos : 0 < q - 1 := by
    have := (Nat.prime_of_mem_primeFactors hq).two_le; omega
  apply Nat.pow_dvd_pow q
  have hdiv : D₁ / (q - 1) + D₂ / (q - 1) ≤ (D₁ + D₂) / (q - 1) := by
    rw [Nat.le_div_iff_mul_le hqpos, add_mul]
    exact add_le_add (Nat.div_mul_le_self D₁ (q - 1)) (Nat.div_mul_le_self D₂ (q - 1))
  exact hdiv

lemma rowClearMul_dvd_of_le {d₀ D₁ D₂ : ℕ} (h : D₁ ≤ D₂) :
    rowClearMul d₀ D₁ ∣ rowClearMul d₀ D₂ := by
  have hsum : D₂ = D₁ + (D₂ - D₁) := by omega
  rw [hsum]
  exact dvd_trans (dvd_mul_right _ _) rowClearMul_mul_dvd

/-- Legendre's bound `v_q(r!) ≤ r / (q - 1)` for every prime `q`. -/
lemma factorization_factorial_le_div {q : ℕ} (hq : q.Prime) (r : ℕ) :
    (Nat.factorial r).factorization q ≤ r / (q - 1) := by
  have : Fact q.Prime := ⟨hq⟩
  rw [Nat.factorization_def _ hq, padicValNat_factorial (Nat.lt_succ_self _)]
  have hq1 : 0 < q - 1 := by have := hq.two_le; omega
  rw [Nat.le_div_iff_mul_le hq1]
  set L := Nat.log q r
  have hqL : 0 < q ^ L := Nat.pow_pos hq.pos
  suffices hmul : (∑ i ∈ Finset.Ico 1 (L + 1), r / q ^ i) * (q - 1) * q ^ L ≤ r * q ^ L from
    Nat.le_of_mul_le_mul_right hmul hqL
  have hgeo : ∑ i ∈ Finset.Ico 1 (L + 1), (q - 1) * q ^ (L - i) ≤ q ^ L := by
    have htele : ∀ n : ℕ, ∑ j ∈ Finset.range n, (q - 1) * q ^ j = q ^ n - 1 := by
      intro n
      induction n with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, ih]
        have h1 : 1 ≤ q ^ k := Nat.one_le_pow _ _ hq.pos
        have h2 : (q - 1) * q ^ k = q ^ (k + 1) - q ^ k := by
          rw [Nat.sub_mul, one_mul, pow_succ']
        rw [h2]
        have h3 : q ^ k ≤ q ^ (k + 1) := Nat.pow_le_pow_right hq.pos (Nat.le_succ k)
        omega
    have hbij : ∑ i ∈ Finset.Ico 1 (L + 1), (q - 1) * q ^ (L - i) =
        ∑ j ∈ Finset.range L, (q - 1) * q ^ j := by
      apply Finset.sum_bij (fun i _ => L - i)
      · intro i hi; simp only [Finset.mem_Ico] at hi; simp only [Finset.mem_range]; omega
      · intro i₁ hi₁ i₂ hi₂ heq; simp only [Finset.mem_Ico] at hi₁ hi₂; omega
      · intro j hj; simp only [Finset.mem_range] at hj
        exact ⟨L - j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro _ _; rfl
    rw [hbij, htele L]
    exact Nat.sub_le _ _
  calc
    (∑ i ∈ Finset.Ico 1 (L + 1), r / q ^ i) * (q - 1) * q ^ L
      = ∑ i ∈ Finset.Ico 1 (L + 1), (r / q ^ i) * q ^ i * ((q - 1) * q ^ (L - i)) := by
          rw [Finset.sum_mul, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro i hi
          simp only [Finset.mem_Ico] at hi
          have hpow : q ^ i * q ^ (L - i) = q ^ L := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
          calc
            r / q ^ i * (q - 1) * q ^ L
              = r / q ^ i * (q - 1) * (q ^ i * q ^ (L - i)) := by rw [hpow]
            _ = r / q ^ i * q ^ i * ((q - 1) * q ^ (L - i)) := by ring
    _ ≤ ∑ i ∈ Finset.Ico 1 (L + 1), r * ((q - 1) * q ^ (L - i)) := by
          apply Finset.sum_le_sum
          intro i _
          exact Nat.mul_le_mul_right _ (Nat.div_mul_le_self r (q ^ i))
    _ = r * ∑ i ∈ Finset.Ico 1 (L + 1), (q - 1) * q ^ (L - i) := by rw [← Finset.mul_sum]
    _ ≤ r * q ^ L := Nat.mul_le_mul_left r hgeo

/-- Among `r` terms `c - u * d₀` (`0 ≤ u < r`) with `gcd(m, d₀) = 1`, at least `r / m` are
divisible by `m`. -/
lemma card_multiples_arithProg_int (c : ℤ) (r d₀ m : ℕ) (hm : 0 < m) (hcop : Nat.Coprime m d₀) :
    r / m ≤ ((Finset.range r).filter (fun u : ℕ => ((m : ℤ) ∣ c - (u : ℤ) * (d₀ : ℤ)))).card := by
  have : NeZero m := ⟨hm.ne'⟩
  let uUnit : (ZMod m)ˣ := ZMod.unitOfCoprime d₀ hcop.symm
  let u₀ : ℕ := ((c : ZMod m) * (uUnit⁻¹ : (ZMod m)ˣ)).val
  have hu₀_lt : u₀ < m := ZMod.val_lt _
  let f : ℕ → ℕ := fun t => t * m + u₀
  have hf_inj : Set.InjOn f (Finset.range (r / m) : Set ℕ) := by
    intro t₁ _ t₂ _ heq
    dsimp [f] at heq
    exact Nat.eq_of_mul_eq_mul_right hm (by omega)
  have hf_maps : Set.MapsTo f (Finset.range (r / m) : Set ℕ)
      (((Finset.range r).filter (fun u : ℕ => ((m : ℤ) ∣ c - (u : ℤ) * (d₀ : ℤ)))) : Set ℕ) := by
    intro t ht
    simp only [Finset.mem_coe, Finset.mem_range] at ht
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
    refine ⟨?_, ?_⟩
    · have h1 : (t + 1) * m ≤ (r / m) * m := Nat.mul_le_mul_right m (Nat.succ_le_of_lt ht)
      have h2 : (r / m) * m ≤ r := Nat.div_mul_le_self r m
      dsimp [f]
      nlinarith
    · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      dsimp [f]
      push_cast
      have htm : ((t : ZMod m) * (m : ZMod m)) = 0 := by simp
      rw [htm, zero_add]
      have hu₀_cast : ((u₀ : ℕ) : ZMod m) = (c : ZMod m) * ((uUnit⁻¹ : (ZMod m)ˣ) : ZMod m) := by
        dsimp [u₀]; exact ZMod.natCast_zmod_val _
      rw [hu₀_cast]
      have hd₀_cast : ((d₀ : ℕ) : ZMod m) = (uUnit : ZMod m) :=
        (ZMod.coe_unitOfCoprime d₀ hcop.symm).symm
      rw [hd₀_cast, mul_assoc]
      have hinv : ((uUnit⁻¹ : (ZMod m)ˣ) : ZMod m) * (uUnit : ZMod m) = 1 := by
        rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
      rw [hinv, mul_one, sub_self]
  calc
    r / m = (Finset.range (r / m)).card := (Finset.card_range _).symm
    _ ≤ ((Finset.range r).filter (fun u : ℕ => ((m : ℤ) ∣ c - (u : ℤ) * (d₀ : ℤ)))).card :=
        Finset.card_le_card_of_injOn f hf_maps hf_inj

/-- Exact clearing of `choosePolyQ r` at any rational `c / d₀` (`d₀ ≥ 1`). -/
theorem rowClearMul_clears_choosePolyQ {d₀ : ℕ} (hd₀ : 0 < d₀) (r : ℕ) (c : ℤ) :
    ∃ z : ℤ, (rowClearMul d₀ r : ℚ) * (choosePolyQ r).eval ((c : ℚ) / (d₀ : ℚ)) = (z : ℚ) := by
  have hd₀Q : (d₀ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd₀.ne'
  have hfacQ : (Nat.factorial r : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  have heval : (choosePolyQ r).eval ((c : ℚ) / (d₀ : ℚ)) =
      (∏ u ∈ Finset.range r, ((c : ℚ) - (u : ℚ) * (d₀ : ℚ))) /
        ((Nat.factorial r : ℚ) * (d₀ : ℚ) ^ r) := by
    unfold choosePolyQ fallingPolyQ
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_sub,
      Polynomial.eval_X]
    have hprod : ∏ u ∈ Finset.range r, ((c : ℚ) / (d₀ : ℚ) - (u : ℚ)) =
        (∏ u ∈ Finset.range r, ((c : ℚ) - (u : ℚ) * (d₀ : ℚ))) / (d₀ : ℚ) ^ r := by
      have hden : (d₀ : ℚ) ^ r = ∏ _u ∈ Finset.range r, (d₀ : ℚ) := by simp
      rw [hden, ← Finset.prod_div_distrib]
      apply Finset.prod_congr rfl
      intro u _
      field_simp
    rw [hprod]
    field_simp
    apply Finset.prod_congr rfl; intro u _; ring
  let Pprod : ℤ := ∏ u ∈ Finset.range r, (c - (u : ℤ) * (d₀ : ℤ))
  let Fclear : ℕ := ∏ q ∈ d₀.primeFactors, q ^ (r / (q - 1))
  suffices hdvd : (Nat.factorial r : ℤ) ∣ (Fclear : ℤ) * Pprod by
    rcases hdvd with ⟨z, hz⟩
    refine ⟨z, ?_⟩
    rw [heval]
    unfold rowClearMul
    have hnum : (∏ u ∈ Finset.range r, ((c : ℚ) - (u : ℚ) * (d₀ : ℚ))) = (Pprod : ℚ) := by
      dsimp [Pprod]; push_cast; rfl
    rw [hnum]
    have hmul : ((d₀ ^ r * Fclear : ℕ) : ℚ) * ((Pprod : ℚ) / ((Nat.factorial r : ℚ) * (d₀ : ℚ) ^ r)) =
        ((Fclear : ℚ) * (Pprod : ℚ)) / (Nat.factorial r : ℚ) := by
      push_cast; field_simp
    rw [hmul, div_eq_iff hfacQ, mul_comm (z : ℚ)]
    exact_mod_cast hz
  rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast, Int.natAbs_mul, Int.natAbs_natCast]
  by_cases hP0 : Pprod.natAbs = 0
  · simp [hP0]
  have hFpos : 0 < Fclear := Finset.prod_pos (fun q hq => Nat.pow_pos (Nat.prime_of_mem_primeFactors hq).pos)
  rw [← Nat.factorization_le_iff_dvd (Nat.factorial_ne_zero r) (Nat.mul_ne_zero hFpos.ne' hP0)]
  intro q
  by_cases hq : q.Prime
  · rw [Nat.factorization_mul hFpos.ne' hP0, Finsupp.add_apply]
    by_cases hqd : q ∣ d₀
    · have hqmem : q ∈ d₀.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hqd, hd₀.ne'⟩
      have hdvdF : q ^ (r / (q - 1)) ∣ Fclear := Finset.dvd_prod_of_mem _ hqmem
      have hleF : r / (q - 1) ≤ Fclear.factorization q := by
        have h := (Nat.factorization_le_iff_dvd (pow_ne_zero _ hq.ne_zero) hFpos.ne').mpr hdvdF q
        simpa [hq.factorization_pow] using h
      exact (factorization_factorial_le_div hq r).trans (hleF.trans (Nat.le_add_right _ _))
    · have hcop : Nat.Coprime q d₀ := hq.coprime_iff_not_dvd.mpr hqd
      suffices hleP : (Nat.factorial r).factorization q ≤ Pprod.natAbs.factorization q from
        hleP.trans (Nat.le_add_left _ _)
      have : Fact q.Prime := ⟨hq⟩
      rw [Nat.factorization_def _ hq, padicValNat_factorial (Nat.lt_succ_self _)]
      have hP_abs : Pprod.natAbs = ∏ u ∈ Finset.range r, (c - (u : ℤ) * (d₀ : ℤ)).natAbs := by
        dsimp [Pprod]
        have haux : ∀ m : ℕ, (∏ u ∈ Finset.range m, (c - (u : ℤ) * (d₀ : ℤ))).natAbs =
            ∏ u ∈ Finset.range m, (c - (u : ℤ) * (d₀ : ℤ)).natAbs := fun m => by
          induction m with
          | zero => simp
          | succ k ih => rw [Finset.prod_range_succ, Finset.prod_range_succ, Int.natAbs_mul, ih]
        exact haux r
      have hterm_ne : ∀ u ∈ Finset.range r, (c - (u : ℤ) * (d₀ : ℤ)).natAbs ≠ 0 := by
        intro u hu h0
        apply hP0
        rw [hP_abs]
        exact Finset.prod_eq_zero hu h0
      rw [hP_abs, Nat.factorization_prod hterm_ne, Finsupp.finsetSum_apply]
      -- Each `k ∈ Ico 1 (log q r + 1)` has at least `r / q^k` terms with `k ≤ factorization q`.
      have hcount : ∀ k ∈ Finset.Ico 1 (Nat.log q r + 1),
          r / q ^ k ≤ ((Finset.range r).filter (fun u : ℕ =>
            k ≤ ((c - (u : ℤ) * (d₀ : ℤ)).natAbs).factorization q)).card := by
        intro k hk
        have h1 := card_multiples_arithProg_int c r d₀ (q ^ k) (Nat.pow_pos hq.pos) (hcop.pow_left k)
        refine h1.trans (Finset.card_le_card ?_)
        intro u hu
        simp only [Finset.mem_filter] at hu ⊢
        refine ⟨hu.1, ?_⟩
        have hdvd_nat : q ^ k ∣ (c - (u : ℤ) * (d₀ : ℤ)).natAbs := by
          have := Int.natAbs_dvd_natAbs.mpr hu.2
          simpa using this
        have h := (Nat.factorization_le_iff_dvd (pow_ne_zero _ hq.ne_zero) (hterm_ne u hu.1)).mpr hdvd_nat q
        simpa [hq.factorization_pow] using h
      calc
        ∑ k ∈ Finset.Ico 1 (Nat.log q r + 1), r / q ^ k
          ≤ ∑ k ∈ Finset.Ico 1 (Nat.log q r + 1),
              ((Finset.range r).filter (fun u : ℕ =>
                k ≤ ((c - (u : ℤ) * (d₀ : ℤ)).natAbs).factorization q)).card :=
            Finset.sum_le_sum hcount
        _ = ∑ u ∈ Finset.range r,
              ((Finset.Ico 1 (Nat.log q r + 1)).filter (fun k : ℕ =>
                k ≤ ((c - (u : ℤ) * (d₀ : ℤ)).natAbs).factorization q)).card := by
            simp_rw [Finset.card_filter]
            rw [Finset.sum_comm]
        _ ≤ ∑ u ∈ Finset.range r, ((c - (u : ℤ) * (d₀ : ℤ)).natAbs).factorization q := by
            apply Finset.sum_le_sum
            intro u _
            set v := ((c - (u : ℤ) * (d₀ : ℤ)).natAbs).factorization q
            have hsub : (Finset.Ico 1 (Nat.log q r + 1)).filter (fun k : ℕ => k ≤ v) ⊆
                Finset.Icc 1 v := by
              intro k hk
              simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Icc] at hk ⊢
              exact ⟨hk.1.1, hk.2⟩
            exact (Finset.card_le_card hsub).trans (by simp)
  · simp [Nat.factorization_eq_zero_of_not_prime _ hq]

/-- Exact clearing of `basisV n j` at `(c : ℚ) / d₀` when `n` is even and `j ≤ D`. -/
theorem rowClearMul_clears_basisV {n d₀ D j : ℕ} (hn : Even n) (hd₀ : 0 < d₀) (hj : j ≤ D) (c : ℤ) :
    ∃ z : ℤ, (rowClearMul d₀ D : ℚ) * (basisV n j).eval ((c : ℚ) / (d₀ : ℚ)) = (z : ℚ) := by
  by_cases hn0 : n = 0
  · subst hn0
    refine ⟨(rowClearMul d₀ D : ℤ), ?_⟩
    simp [basisV]
  rcases hn with ⟨m, rfl⟩
  have hshift : (c : ℚ) / (d₀ : ℚ) + ((m + m : ℕ) : ℚ) / 2 = ((c + (m : ℤ) * (d₀ : ℤ) : ℤ) : ℚ) / (d₀ : ℚ) := by
    have hd₀Q : (d₀ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd₀.ne'
    push_cast; field_simp; ring
  rcases rowClearMul_clears_choosePolyQ hd₀ (m + m) (c + (m : ℤ) * (d₀ : ℤ)) with ⟨z1, hz1⟩
  rcases rowClearMul_clears_choosePolyQ hd₀ (j % (m + m)) (c + (m : ℤ) * (d₀ : ℤ)) with ⟨z2, hz2⟩
  have hdvd_pow : (rowClearMul d₀ (m + m)) ^ (j / (m + m)) ∣ rowClearMul d₀ ((m + m) * (j / (m + m))) := by
    set q := j / (m + m)
    clear hz1 hz2 hj
    induction q with
    | zero => simp [rowClearMul]
    | succ k ih =>
      rw [pow_succ, Nat.mul_succ]
      exact dvd_trans (Nat.mul_dvd_mul_right ih _) rowClearMul_mul_dvd
  have hdvd_j : (rowClearMul d₀ (m + m)) ^ (j / (m + m)) * rowClearMul d₀ (j % (m + m)) ∣ rowClearMul d₀ j := by
    have hdiv := Nat.div_add_mod j (m + m)
    conv_rhs => rw [← hdiv]
    exact dvd_trans (Nat.mul_dvd_mul_right hdvd_pow _) rowClearMul_mul_dvd
  have hdvd_D : (rowClearMul d₀ (m + m)) ^ (j / (m + m)) * rowClearMul d₀ (j % (m + m)) ∣ rowClearMul d₀ D :=
    dvd_trans hdvd_j (rowClearMul_dvd_of_le hj)
  rcases hdvd_D with ⟨k, hk⟩
  refine ⟨(k : ℤ) * z1 ^ (j / (m + m)) * z2, ?_⟩
  unfold basisV
  simp only [hn0, ↓reduceIte, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_comp,
    Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
  rw [hshift, hk, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow]
  calc
    (rowClearMul d₀ (m + m) : ℚ) ^ (j / (m + m)) * (rowClearMul d₀ (j % (m + m)) : ℚ) * (k : ℚ) *
        ((choosePolyQ (m + m)).eval (((c + (m : ℤ) * (d₀ : ℤ) : ℤ) : ℚ) / (d₀ : ℚ)) ^ (j / (m + m)) *
         (choosePolyQ (j % (m + m))).eval (((c + (m : ℤ) * (d₀ : ℤ) : ℤ) : ℚ) / (d₀ : ℚ)))
      = (k : ℚ) * ((rowClearMul d₀ (m + m) : ℚ) *
          (choosePolyQ (m + m)).eval (((c + (m : ℤ) * (d₀ : ℤ) : ℤ) : ℚ) / (d₀ : ℚ))) ^ (j / (m + m)) *
        ((rowClearMul d₀ (j % (m + m)) : ℚ) *
          (choosePolyQ (j % (m + m))).eval (((c + (m : ℤ) * (d₀ : ℤ) : ℤ) : ℚ) / (d₀ : ℚ))) := by
          rw [mul_pow]; ring
    _ = (k : ℚ) * (z1 : ℚ) ^ (j / (m + m)) * (z2 : ℚ) := by rw [hz1, hz2]
    _ = (((k : ℤ) * z1 ^ (j / (m + m)) * z2 : ℤ) : ℚ) := by push_cast; rfl

/-- Exact clearing of `basisE n j` at `(c : ℚ) / d₀` when `n` is even and `j ≤ D`. -/
theorem rowClearMul_clears_basisE {n d₀ D j : ℕ} (hn : Even n) (hd₀ : 0 < d₀) (hj : j ≤ D) (c : ℤ) :
    ∃ z : ℤ, (rowClearMul d₀ D : ℚ) * (basisE n j).eval ((c : ℚ) / (d₀ : ℚ)) = (z : ℚ) := by
  rcases rowClearMul_clears_basisV hn hd₀ hj c with ⟨z1, hz1⟩
  rcases rowClearMul_clears_basisV hn hd₀ hj (-c) with ⟨z2, hz2⟩
  refine ⟨z1 + z2, ?_⟩
  unfold basisE
  simp only [Polynomial.eval_add, Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X, mul_add]
  have hneg : -((c : ℚ) / (d₀ : ℚ)) = ((-c : ℤ) : ℚ) / (d₀ : ℚ) := by push_cast; ring
  rw [hneg, hz1, hz2]
  push_cast
  rfl

/-! ## Part 3: Uniform Envelope Bounds for `basisV` and `basisE` -/

private lemma prod_le_prod_range {m : ℕ} {f g : ℕ → ℝ}
    (hf : ∀ k < m, 0 ≤ f k) (hfg : ∀ k < m, f k ≤ g k) :
    ∏ k ∈ Finset.range m, f k ≤ ∏ k ∈ Finset.range m, g k := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    exact mul_le_mul (ih (fun j hj => hf j (by omega)) (fun j hj => hfg j (by omega)))
      (hfg k (Nat.lt_succ_self k)) (hf k (Nat.lt_succ_self k))
      (Finset.prod_nonneg (fun j hj =>
        (hf j (by simp at hj; omega)).trans (hfg j (by simp at hj; omega))))

/-- Monotonicity of `envelopeK n t` for `0 < t₁ ≤ t₂`. -/
lemma envelopeK_mono {n : ℕ} {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (hle : t₁ ≤ t₂) :
    envelopeK n t₁ ≤ envelopeK n t₂ := by
  rw [envelopeK_eq_prod, envelopeK_eq_prod]
  exact prod_le_prod_range (fun k _ => by positivity)
    (fun k _ => div_le_div_of_nonneg_right (by linarith) (by positivity))

/-- `1 ≤ envelopeK n t` for `0 ≤ t`. -/
lemma one_le_envelopeK (n : ℕ) {t : ℝ} (ht : 0 ≤ t) : 1 ≤ envelopeK n t := by
  rw [envelopeK_eq_prod]
  have h1 : (1 : ℝ) = ∏ _k ∈ Finset.range n, (1 : ℝ) := by simp
  rw [h1]
  exact prod_le_prod_range (fun _ _ => zero_le_one) (fun k _ => by rw [one_le_div (by positivity)]; linarith)

/-- Uniform binomial-block bound: for `n ≥ 1`, `r ≤ n`, `t ≥ n`, and any `y ∈ [-t, t + n]`,
`|(choosePolyQ r).eval y| ≤ envelopeK n t`. -/
theorem abs_choosePolyQ_le_envelopeK {n r : ℕ} (hr : r ≤ n) {t y : ℝ}
    (ht : (n : ℝ) ≤ t) (hy_lo : -t ≤ y) (hy_hi : y ≤ t + (n : ℝ)) :
    |((choosePolyQ r).map (algebraMap ℚ ℝ)).eval y| ≤ envelopeK n t := by
  have hfac_pos : (0 : ℝ) < (Nat.factorial r : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos r)
  have heval : |((choosePolyQ r).map (algebraMap ℚ ℝ)).eval y| =
      (∏ u ∈ Finset.range r, |y - (u : ℝ)|) / (Nat.factorial r : ℝ) := by
    unfold choosePolyQ fallingPolyQ
    simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_prod, Polynomial.map_sub,
      Polynomial.map_X, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
      Polynomial.eval_sub, Polynomial.eval_X, eq_ratCast]
    push_cast
    rw [abs_mul, abs_div, abs_one, abs_of_pos hfac_pos, Finset.abs_prod]
    ring
  rw [heval]
  refine le_trans ?_ (partial_block_le_envelopeK hr ht)
  apply div_le_div_of_nonneg_right _ hfac_pos.le
  by_cases hy0 : 0 ≤ y
  · refine prod_le_prod_range (fun _ _ => abs_nonneg _) (fun u hu => ?_)
    have hu_le : (u : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show u ≤ n by omega)
    rw [abs_le]
    constructor <;> linarith
  · push Not at hy0
    have hprod_le : ∏ u ∈ Finset.range r, |y - (u : ℝ)| ≤ ∏ u ∈ Finset.range r, (t + (u : ℝ)) := by
      refine prod_le_prod_range (fun _ _ => abs_nonneg _) (fun u _ => ?_)
      have hu0 : (0 : ℝ) ≤ (u : ℝ) := Nat.cast_nonneg u
      rw [abs_of_neg (by linarith)]
      linarith
    refine hprod_le.trans ?_
    rw [← Finset.prod_range_reflect (fun u => t + (u : ℝ)) r]
    refine prod_le_prod_range (fun u _ => by have : (0 : ℝ) ≤ t := (Nat.cast_nonneg n).trans ht; positivity)
      (fun u hu => ?_)
    have hle : ((r - 1 - u : ℕ) : ℝ) ≤ (n : ℝ) - (u : ℝ) := by
      have : r - 1 - u + u ≤ n := by omega
      have hcast : ((r - 1 - u : ℕ) : ℝ) + (u : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
      linarith
    linarith

/-- Uniform basis bound for `basisV n j` at any `x` with `|x| ≤ t + n / 2` (`t ≥ n`, `n ≥ 1`):
`|(basisV n j).eval x| ≤ envelopeK n t ^ (j / n + 1)`. -/
theorem abs_basisV_le_envelopeK_pow {n j : ℕ} (hn : 0 < n) {t x : ℝ}
    (ht : (n : ℝ) ≤ t) (hx : |x| ≤ t + (n : ℝ) / 2) :
    |((basisV n j).map (algebraMap ℚ ℝ)).eval x| ≤ envelopeK n t ^ (j / n + 1) := by
  have hx_lo : -(t + (n : ℝ) / 2) ≤ x := (abs_le.mp hx).1
  have hx_hi : x ≤ t + (n : ℝ) / 2 := (abs_le.mp hx).2
  have hy_lo : -t ≤ x + (n : ℝ) / 2 := by linarith
  have hy_hi : x + (n : ℝ) / 2 ≤ t + (n : ℝ) := by linarith
  unfold basisV
  simp only [hn.ne', ↓reduceIte, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_comp,
    Polynomial.map_add, Polynomial.map_X, Polynomial.map_C, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_C, eq_ratCast]
  push_cast
  rw [abs_mul, abs_pow, pow_succ]
  have h1 := abs_choosePolyQ_le_envelopeK (le_refl n) ht hy_lo hy_hi
  have h2 := abs_choosePolyQ_le_envelopeK (Nat.mod_lt j hn).le ht hy_lo hy_hi
  have hK0 : 0 ≤ envelopeK n t := zero_le_one.trans (one_le_envelopeK n ((Nat.cast_nonneg n).trans ht))
  exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) h1 _) h2 (abs_nonneg _) (pow_nonneg hK0 _)

/-- Uniform basis bound for `basisE n j` at any `x` with `|x| ≤ t + n / 2` (`t ≥ n`, `n ≥ 1`):
`|(basisE n j).eval x| ≤ 2 * envelopeK n t ^ (j / n + 1)`. -/
theorem abs_basisE_le_two_envelopeK_pow {n j : ℕ} (hn : 0 < n) {t x : ℝ}
    (ht : (n : ℝ) ≤ t) (hx : |x| ≤ t + (n : ℝ) / 2) :
    |((basisE n j).map (algebraMap ℚ ℝ)).eval x| ≤ 2 * envelopeK n t ^ (j / n + 1) := by
  unfold basisE
  simp only [Polynomial.map_add, Polynomial.map_comp, Polynomial.map_neg, Polynomial.map_X,
    Polynomial.eval_add, Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X]
  have h1 := abs_basisV_le_envelopeK_pow (j := j) hn ht hx
  have h2 := abs_basisV_le_envelopeK_pow (j := j) hn ht (by rwa [abs_neg])
  calc
    |((basisV n j).map (algebraMap ℚ ℝ)).eval x + ((basisV n j).map (algebraMap ℚ ℝ)).eval (-x)|
      ≤ |((basisV n j).map (algebraMap ℚ ℝ)).eval x| + |((basisV n j).map (algebraMap ℚ ℝ)).eval (-x)| :=
        abs_add_le _ _
    _ ≤ envelopeK n t ^ (j / n + 1) + envelopeK n t ^ (j / n + 1) := add_le_add h1 h2
    _ = 2 * envelopeK n t ^ (j / n + 1) := by ring

end OddZetaCount
