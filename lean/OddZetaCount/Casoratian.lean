import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

/-!
# Casoratian Matrices, Shift Cofactors, and Common Zero Divisors (`paper.tex` Section 3)

Purely algebraic foundations for Lemma 2 (Nonvanishing):
1. `forwardDiff`: forward difference operator `Δ f(X) = f(X + 1) - f(X)` and its iterates `Δ^j`,
   proving `deg(Δ^j f) = deg f - j` with leading coefficient `descFactorial (deg f) j * lc(f)`.
2. `exists_distinct_degree_basis`: any `k` linearly independent polynomials over `ℚ`
   are related by an invertible constant matrix `U ∈ GL_k(ℚ)` to polynomials of distinct degrees.
3. `casoratian_det_ne_zero`: for any `k` linearly independent polynomials `S : Fin k → ℚ[X]`,
   the Casoratian determinant `det (S_i(X + j))_{0 ≤ j, i < k}` is a nonzero polynomial.
4. `casoratianCofactor`: signed maximal minors `q_j` (`0 ≤ j ≤ k`) of the `(k + 1) × k` shift
   matrix, satisfying:
   - `sum_casoratianCofactor_mul_shift_eq_zero`: `∑_{j=0}^k q_j(X) * S_i(X + j) = 0`,
   - `casoratianCofactor_last_ne_zero`: `q_k ≠ 0`,
   - `natDegree_casoratianCofactor_le`: `deg q_j ≤ k * D` when `∀ i, deg S_i ≤ D`,
   - `casoratianCofactor_eval_eq_zero_of_common_root`: if a nonzero linear combination
     `∑_i c_i S_i` vanishes at `x, x + 1, ..., x + k`, then `q_j.eval x = 0` for all `j`.
5. `exists_reduced_casoratian_cofactors`: dividing out `G(X) = ∏_{x ∈ R} (X - x)` yields
   polynomials `q_tilde_j` with `deg q_tilde_j ≤ k * D - R.card`, `q_tilde_k ≠ 0`, and
   `∑_{j=0}^k q_tilde_j(X) * S_i(X + j) = 0`.
-/

noncomputable section
set_option autoImplicit false

namespace OddZetaCount

open Finset BigOperators Polynomial Matrix

private lemma degree_C_mul_le' (c : ℚ) (p : ℚ[X]) : (Polynomial.C c * p).degree ≤ p.degree := by
  by_cases hc : c = 0
  · simp [hc]
  · rw [Polynomial.degree_C_mul hc]

/-! ## Part 1: Forward differences and falling-factorial leading terms -/

/-- Forward difference operator `Δ f(X) = f(X + 1) - f(X)` on `ℚ[X]`. -/
def forwardDiff (f : ℚ[X]) : ℚ[X] :=
  f.comp (Polynomial.X + 1) - f

/-- `j`-th iterated forward difference `Δ^j f`. -/
def iterForwardDiff : ℕ → ℚ[X] → ℚ[X]
  | 0, f => f
  | j + 1, f => forwardDiff (iterForwardDiff j f)

/-- Explicit binomial expansion `Δ^j f(X) = ∑_{r=0}^j (-1)^(j-r) choose(j, r) f(X + r)`. -/
lemma iterForwardDiff_eq_sum (j : ℕ) (f : ℚ[X]) :
    iterForwardDiff j f =
      ∑ r ∈ Finset.range (j + 1),
        Polynomial.C ((-1 : ℚ) ^ (j - r) * (Nat.choose j r : ℚ)) *
          f.comp (Polynomial.X + Polynomial.C (r : ℚ)) := by
  induction j with
  | zero => simp [iterForwardDiff]
  | succ j ih =>
    simp only [iterForwardDiff, ih]
    unfold forwardDiff
    rw [Polynomial.sum_comp]
    have hcomp_term : ∀ r ∈ Finset.range (j + 1),
        (Polynomial.C ((-1 : ℚ) ^ (j - r) * (Nat.choose j r : ℚ)) *
          f.comp (Polynomial.X + Polynomial.C (r : ℚ))).comp (Polynomial.X + 1) =
        Polynomial.C ((-1 : ℚ) ^ (j - r) * (Nat.choose j r : ℚ)) *
          f.comp (Polynomial.X + Polynomial.C ((r + 1 : ℕ) : ℚ)) := by
      intro r _
      rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.comp_assoc, Polynomial.add_comp,
          Polynomial.X_comp, Polynomial.C_comp]
      congr 2
      push_cast; rw [Polynomial.C_add, map_one]; ring
    rw [Finset.sum_congr rfl hcomp_term]
    -- Reindex the shifted sum to `r ∈ Ico 1 (j + 2)` and split endpoints cleanly.
    have h1 : ∑ r ∈ Finset.range (j + 1),
        Polynomial.C ((-1 : ℚ) ^ (j - r) * (Nat.choose j r : ℚ)) *
          f.comp (Polynomial.X + Polynomial.C ((r + 1 : ℕ) : ℚ)) =
        f.comp (Polynomial.X + Polynomial.C ((j + 1 : ℕ) : ℚ)) +
        ∑ r ∈ Finset.Ico 1 (j + 1),
          Polynomial.C ((-1 : ℚ) ^ (j + 1 - r) * (Nat.choose j (r - 1) : ℚ)) *
            f.comp (Polynomial.X + Polynomial.C (r : ℚ)) := by
      rw [Finset.sum_range_succ, add_comm]
      simp only [Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, mul_one, map_one, one_mul]
      congr 1
      apply Finset.sum_bij (fun r _ => r + 1)
      · intro r hr; simp only [Finset.mem_range] at hr; simp only [Finset.mem_Ico]; omega
      · intro r1 _ r2 _ h; omega
      · intro m hm; simp only [Finset.mem_Ico] at hm
        exact ⟨m - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro r _; simp only [Nat.add_sub_add_right, Nat.add_sub_cancel]
    have h2 : ∑ r ∈ Finset.range (j + 1),
        Polynomial.C ((-1 : ℚ) ^ (j - r) * (Nat.choose j r : ℚ)) *
          f.comp (Polynomial.X + Polynomial.C (r : ℚ)) =
        Polynomial.C ((-1 : ℚ) ^ j) * f +
        ∑ r ∈ Finset.Ico 1 (j + 1),
          Polynomial.C ((-1 : ℚ) ^ (j - r) * (Nat.choose j r : ℚ)) *
            f.comp (Polynomial.X + Polynomial.C (r : ℚ)) := by
      have hrg : Finset.range (j + 1) = insert 0 (Finset.Ico 1 (j + 1)) := by
        ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hrg, Finset.sum_insert (by simp)]
      simp
    have h3 : ∑ r ∈ Finset.range (j + 2),
        Polynomial.C ((-1 : ℚ) ^ (j + 1 - r) * (Nat.choose (j + 1) r : ℚ)) *
          f.comp (Polynomial.X + Polynomial.C (r : ℚ)) =
        f.comp (Polynomial.X + Polynomial.C ((j + 1 : ℕ) : ℚ)) +
        Polynomial.C ((-1 : ℚ) ^ (j + 1)) * f +
        ∑ r ∈ Finset.Ico 1 (j + 1),
          Polynomial.C ((-1 : ℚ) ^ (j + 1 - r) * (Nat.choose (j + 1) r : ℚ)) *
            f.comp (Polynomial.X + Polynomial.C (r : ℚ)) := by
      rw [Finset.sum_range_succ]
      have hrg : Finset.range (j + 1) = insert 0 (Finset.Ico 1 (j + 1)) := by
        ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hrg, Finset.sum_insert (by simp)]
      simp only [Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, mul_one, map_one, one_mul,
        Nat.sub_zero, Nat.choose_zero_right, Nat.cast_zero, map_zero, add_zero, Polynomial.comp_X]
      ring
    have hdiff : ∑ r ∈ Finset.Ico 1 (j + 1),
        Polynomial.C ((-1 : ℚ) ^ (j + 1 - r) * (Nat.choose j (r - 1) : ℚ)) *
          f.comp (Polynomial.X + Polynomial.C (r : ℚ)) -
        ∑ r ∈ Finset.Ico 1 (j + 1),
        Polynomial.C ((-1 : ℚ) ^ (j - r) * (Nat.choose j r : ℚ)) *
          f.comp (Polynomial.X + Polynomial.C (r : ℚ)) =
        ∑ r ∈ Finset.Ico 1 (j + 1),
        Polynomial.C ((-1 : ℚ) ^ (j + 1 - r) * (Nat.choose (j + 1) r : ℚ)) *
          f.comp (Polynomial.X + Polynomial.C (r : ℚ)) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro r hr
      simp only [Finset.mem_Ico] at hr
      rw [← sub_mul, ← Polynomial.C_sub]
      congr 2
      have hpow : (-1 : ℚ) ^ (j + 1 - r) = -((-1 : ℚ) ^ (j - r)) := by
        rw [show j + 1 - r = (j - r) + 1 by omega, pow_succ]; ring
      have hpas : Nat.choose (j + 1) r = Nat.choose j (r - 1) + Nat.choose j r := by
        cases r with
        | zero => omega
        | succ r' => exact Nat.choose_succ_succ j r'
      rw [hpas, hpow]
      push_cast
      ring
    rw [h1, h2, h3, ← hdiff]
    have hneg : Polynomial.C ((-1 : ℚ) ^ (j + 1)) = -Polynomial.C ((-1 : ℚ) ^ j) := by
      rw [pow_succ, ← Polynomial.C_neg]; congr 1; ring
    rw [hneg]
    ring

/-- Forward difference of `X^d` has degree `< d` and `(d - 1)`-th coefficient `d` (for `d ≥ 1`). -/
lemma forwardDiff_X_pow (d : ℕ) :
    (forwardDiff (Polynomial.X ^ d)).degree < (d : WithBot ℕ) ∧
      (d ≥ 1 → (forwardDiff (Polynomial.X ^ d)).coeff (d - 1) = (d : ℚ)) := by
  unfold forwardDiff
  rw [Polynomial.pow_comp, Polynomial.X_comp, add_pow]
  rw [Finset.sum_range_succ]
  simp only [one_pow, Nat.choose_self, Nat.cast_one, mul_one, add_sub_cancel_right]
  constructor
  · apply (Polynomial.degree_sum_le _ _).trans_lt
    rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
    intro m hm
    simp only [Finset.mem_range] at hm
    have h1 : (Polynomial.X ^ m * (Nat.choose d m : ℚ[X])).degree ≤ (m : WithBot ℕ) := by
      rw [← Polynomial.C_eq_natCast, mul_comm]
      exact (degree_C_mul_le' _ _).trans_eq (Polynomial.degree_X_pow m)
    exact h1.trans_lt (WithBot.coe_lt_coe.mpr hm)
  · intro hd1
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single (d - 1)]
    · simp only [← Polynomial.C_eq_natCast, mul_comm (Polynomial.X ^ (d - 1)),
        Polynomial.coeff_C_mul_X_pow, ↓reduceIte]
      have hch : Nat.choose d (d - 1) = d := by
        cases d with
        | zero => omega
        | succ d' => simp [Nat.choose_succ_self_right]
      exact_mod_cast hch
    · intro m _ hne
      simp only [← Polynomial.C_eq_natCast, mul_comm (Polynomial.X ^ m),
        Polynomial.coeff_C_mul_X_pow, ite_eq_right_iff]
      intro h; exact (hne h.symm).elim
    · intro hnot
      exact (hnot (Finset.mem_range.mpr (by omega))).elim

/-- Degree and leading coefficient of `forwardDiff f`. -/
lemma forwardDiff_degree_and_coeff (f : ℚ[X]) (d : ℕ) (hdeg : f.degree ≤ (d : WithBot ℕ)) :
    (forwardDiff f).degree < (d : WithBot ℕ) ∧
      (d ≥ 1 → (forwardDiff f).coeff (d - 1) = (d : ℚ) * f.coeff d) := by
  have hf_eq : f = ∑ m ∈ Finset.range (d + 1), Polynomial.C (f.coeff m) * Polynomial.X ^ m := by
    ext k
    rw [Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul_X_pow]
    by_cases hk : k ≤ d
    · rw [Finset.sum_eq_single k]
      · simp
      · intro m _ hmk; simp [Ne.symm hmk]
      · intro hnot; exact (hnot (Finset.mem_range.mpr (by omega))).elim
    · rw [Finset.sum_eq_zero]
      · have hgt : d < k := by omega
        exact Polynomial.coeff_eq_zero_of_degree_lt (hdeg.trans_lt (WithBot.coe_lt_coe.mpr hgt))
      · intro m hm; simp only [Finset.mem_range] at hm; simp [show k ≠ m by omega]
  have hlin : forwardDiff f =
      ∑ m ∈ Finset.range (d + 1), Polynomial.C (f.coeff m) * forwardDiff (Polynomial.X ^ m) := by
    conv_lhs => rw [hf_eq]
    unfold forwardDiff
    rw [Polynomial.sum_comp, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro m _
    rw [Polynomial.mul_comp, Polynomial.C_comp, mul_sub]
  rw [hlin]
  constructor
  · apply (Polynomial.degree_sum_le _ _).trans_lt
    rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
    intro m hm
    simp only [Finset.mem_range] at hm
    exact (degree_C_mul_le' _ _).trans_lt
      ((forwardDiff_X_pow m).1.trans_le (WithBot.coe_le_coe.mpr (Nat.lt_succ_iff.mp hm)))
  · intro hd1
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single d]
    · rw [Polynomial.coeff_C_mul, (forwardDiff_X_pow d).2 hd1, mul_comm]
    · intro m hm hmd
      simp only [Finset.mem_range] at hm
      rw [Polynomial.coeff_C_mul]
      have hmlt : m ≤ d - 1 := by omega
      have hlt : (forwardDiff (Polynomial.X ^ m)).degree < ((d - 1 : ℕ) : WithBot ℕ) :=
        (forwardDiff_X_pow m).1.trans_le (WithBot.coe_le_coe.mpr hmlt)
      rw [Polynomial.coeff_eq_zero_of_degree_lt hlt, mul_zero]
    · intro hnot; exact (hnot (Finset.mem_range.mpr (Nat.lt_succ_self d))).elim

/-- Iterated forward difference degree bound and exact top coefficient. -/
lemma iterForwardDiff_degree_and_coeff (j : ℕ) :
    ∀ (f : ℚ[X]) (d : ℕ), f.degree ≤ (d : WithBot ℕ) →
      (j > d → iterForwardDiff j f = 0) ∧
      (j ≤ d → (iterForwardDiff j f).degree ≤ ((d - j : ℕ) : WithBot ℕ) ∧
        (iterForwardDiff j f).coeff (d - j) = (Nat.descFactorial d j : ℚ) * f.coeff d) := by
  induction j with
  | zero =>
    intro f d hd
    refine ⟨fun h => (Nat.not_lt_zero d h).elim, fun _ => ?_⟩
    simpa [iterForwardDiff] using hd
  | succ j ih =>
    intro f d hd
    have hprev := ih f d hd
    constructor
    · intro hjgt
      by_cases hjd : j > d
      · simp [iterForwardDiff, hprev.1 hjd, forwardDiff]
      · have hjeq : j = d := by omega
        subst hjeq
        have h0 := (hprev.2 le_rfl).1
        simp only [Nat.sub_self] at h0
        have hlt := (forwardDiff_degree_and_coeff (iterForwardDiff j f) 0 h0).1
        show forwardDiff (iterForwardDiff j f) = 0
        apply Polynomial.degree_eq_bot.mp
        cases hdeg : (forwardDiff (iterForwardDiff j f)).degree with
        | bot => rfl
        | coe n =>
          rw [hdeg] at hlt
          exfalso
          exact Nat.not_lt_zero n (WithBot.coe_lt_coe.mp hlt)
    · intro hjle
      have hjprev := hprev.2 (by omega)
      have hfd := forwardDiff_degree_and_coeff (iterForwardDiff j f) (d - j) hjprev.1
      refine ⟨?_, ?_⟩
      · show (forwardDiff (iterForwardDiff j f)).degree ≤ ((d - (j + 1) : ℕ) : WithBot ℕ)
        have hlt := hfd.1
        cases hdeg : (forwardDiff (iterForwardDiff j f)).degree with
        | bot => exact bot_le
        | coe n =>
          rw [hdeg] at hlt
          have hnt : n < d - j := WithBot.coe_lt_coe.mp hlt
          have hle : n ≤ d - (j + 1) := by omega
          exact WithBot.coe_le_coe.mpr hle
      · simp only [iterForwardDiff]
        have hsub : d - (j + 1) = (d - j) - 1 := by omega
        rw [hsub, hfd.2 (by omega), hjprev.2, Nat.descFactorial_succ]
        push_cast
        ring

/-! ## Part 2: Nonvanishing of the Casoratian determinant -/

/-- The `k × k` Casoratian matrix `M_{j, i} = S_i(X + j)` over `ℚ[X]`. -/
def casoratianMat {k : ℕ} (S : Fin k → ℚ[X]) : Matrix (Fin k) (Fin k) ℚ[X] :=
  Matrix.of fun j i => (S i).comp (Polynomial.X + Polynomial.C (j.1 : ℚ))

/-- Any `k` linearly independent polynomials over `ℚ` are transformed by an invertible constant
matrix `U` into `k` nonzero polynomials with distinct `natDegree`s. -/
lemma exists_distinct_degree_basis {k : ℕ} (S : Fin k → ℚ[X]) (hli : LinearIndependent ℚ S) :
    ∃ (U : Matrix (Fin k) (Fin k) ℚ), U.det ≠ 0 ∧
      Function.Injective (fun i => (∑ l : Fin k, Polynomial.C (U l i) * S l).natDegree) ∧
      (∀ i, ∑ l : Fin k, Polynomial.C (U l i) * S l ≠ 0) := by
  suffices h : ∀ (N : ℕ) (S : Fin k → ℚ[X]), LinearIndependent ℚ S →
      (∑ i : Fin k, (S i).natDegree) ≤ N →
      ∃ (U : Matrix (Fin k) (Fin k) ℚ), U.det ≠ 0 ∧
        Function.Injective (fun i => (∑ l : Fin k, Polynomial.C (U l i) * S l).natDegree) ∧
        (∀ i, ∑ l : Fin k, Polynomial.C (U l i) * S l ≠ 0) by
    exact h (∑ i : Fin k, (S i).natDegree) S hli le_rfl
  intro N
  induction N with
  | zero =>
    intro S hli hsum0
    have hone_sum : ∀ m : Fin k,
        ∑ l : Fin k, Polynomial.C ((1 : Matrix (Fin k) (Fin k) ℚ) l m) * S l = S m := by
      intro m
      rw [Finset.sum_eq_single m]
      · simp
      · intro l _ hlm; simp [Matrix.one_apply_ne hlm]
      · intro h; exact (h (Finset.mem_univ m)).elim
    refine ⟨1, by simp, ?_, fun i => by rw [hone_sum i]; exact hli.ne_zero i⟩
    intro i j hij
    have hdeg0 : ∀ m, (S m).natDegree = 0 := by
      intro m
      have hle := Finset.single_le_sum (f := fun m => (S m).natDegree)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ m)
      omega
    by_contra hne
    have hSj0 : S j ≠ 0 := hli.ne_zero j
    have hci : S i = Polynomial.C ((S i).coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero (hdeg0 i)
    have hcj : S j = Polynomial.C ((S j).coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero (hdeg0 j)
    have hc0j : (S j).coeff 0 ≠ 0 := fun h0 => hSj0 (by rw [hcj, h0, map_zero])
    have hdep : ((S j).coeff 0) • S i + (-((S i).coeff 0)) • S j = 0 := by
      rw [hci, hcj, Polynomial.smul_C, Polynomial.smul_C, ← Polynomial.C_add]
      simp [mul_comm]
    let g : Fin k → ℚ := fun m => if m = i then (S j).coeff 0 else if m = j then -(S i).coeff 0 else 0
    have hf : ∑ m : Fin k, g m • S m = 0 := by
      have hsub : ({i, j} : Finset (Fin k)) ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_pair hne]
        simpa [g, hne, Ne.symm hne] using hdep
      · intro m _ hm
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
        simp [g, hm.1, hm.2]
    have hzero := Fintype.linearIndependent_iff.mp hli g hf i
    simp only [g, ↓reduceIte] at hzero
    exact hc0j hzero
  | succ N ih =>
    intro S hli hsum
    have hone_sum : ∀ m : Fin k,
        ∑ l : Fin k, Polynomial.C ((1 : Matrix (Fin k) (Fin k) ℚ) l m) * S l = S m := by
      intro m
      rw [Finset.sum_eq_single m]
      · simp
      · intro l _ hlm; simp [Matrix.one_apply_ne hlm]
      · intro h; exact (h (Finset.mem_univ m)).elim
    by_cases hinj : Function.Injective (fun i => (S i).natDegree)
    · refine ⟨1, by simp, ?_, fun i => by rw [hone_sum i]; exact hli.ne_zero i⟩
      intro i j hij
      simp_rw [hone_sum] at hij
      exact hinj hij
    · rw [Function.Injective] at hinj
      push Not at hinj
      rcases hinj with ⟨a, b, hdeg_eq, hab⟩
      have hSa0 : S a ≠ 0 := hli.ne_zero a
      set d := (S a).natDegree
      set c : ℚ := -((S b).leadingCoeff / (S a).leadingCoeff)
      let E : Matrix (Fin k) (Fin k) ℚ := Matrix.transvection a b c
      have hEdet : E.det = 1 := Matrix.det_transvection_of_ne a b hab c
      let S' : Fin k → ℚ[X] := fun i => ∑ l : Fin k, Polynomial.C (E l i) * S l
      have hS'_apply : ∀ i, S' i = if i = b then S b + Polynomial.C c * S a else S i := by
        intro i
        dsimp [S', E, Matrix.transvection]
        by_cases hib : i = b
        · subst hib
          have hsub : ({a, i} : Finset (Fin k)) ⊆ Finset.univ := Finset.subset_univ _
          rw [← Finset.sum_subset hsub]
          · rw [Finset.sum_pair hab]
            simp [Matrix.one_apply_ne hab, hab, add_comm]
          · intro l _ hl
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
            simp [Matrix.one_apply_ne hl.2, Ne.symm hl.1]
        · rw [Finset.sum_eq_single i]
          · simp [hib, Ne.symm hib]
          · intro l _ hli'; simp [Matrix.one_apply_ne hli', Ne.symm hib]
          · intro h; exact (h (Finset.mem_univ i)).elim
      have hS'li : LinearIndependent ℚ S' := by
        rw [Fintype.linearIndependent_iff]
        intro g hg
        have hg' : ∑ l : Fin k, (∑ i : Fin k, E l i * g i) • S l = 0 := by
          have hswap : ∑ l : Fin k, (∑ i : Fin k, E l i * g i) • S l = ∑ i : Fin k, g i • S' i := by
            have h1 : ∀ l : Fin k, (∑ i : Fin k, E l i * g i) • S l =
                ∑ i : Fin k, (E l i * g i) • S l := fun l => Finset.sum_smul
            simp_rw [h1]
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro i _
            dsimp [S']
            rw [Finset.smul_sum]
            apply Finset.sum_congr rfl
            intro l _
            rw [Polynomial.C_mul', mul_smul, smul_comm]
          rw [hswap, hg]
        have hvec0 : E.mulVec g = 0 := by
          ext l
          exact Fintype.linearIndependent_iff.mp hli _ hg' l
        have hEunit : IsUnit E.det := by rw [hEdet]; exact isUnit_one
        have hmul := congr_arg (E⁻¹.mulVec) hvec0
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hEunit, Matrix.one_mulVec, Matrix.mulVec_zero] at hmul
        intro i
        exact congr_fun hmul i
      have hS'b_ne0 : S' b ≠ 0 := hS'li.ne_zero b
      have hdeg_lt : (S' b).natDegree < d := by
        rw [hS'_apply b]
        simp only [↓reduceIte]
        have hdb : (S b).natDegree = d := hdeg_eq.symm
        have hle : (S b + Polynomial.C c * S a).natDegree ≤ d := by
          refine (Polynomial.natDegree_add_le _ _).trans (max_le hdb.le ?_)
          exact (Polynomial.natDegree_C_mul_le c (S a)).trans le_rfl
        have hcoeff_d : (S b + Polynomial.C c * S a).coeff d = 0 := by
          rw [Polynomial.coeff_add, Polynomial.coeff_C_mul]
          have h1 : (S b).coeff d = (S b).leadingCoeff := by rw [← hdb]; rfl
          have h2 : (S a).coeff d = (S a).leadingCoeff := rfl
          rw [h1, h2]
          dsimp [c]
          have hla0 : (S a).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hSa0
          field_simp
          ring
        by_contra hge
        have heq_d : (S b + Polynomial.C c * S a).natDegree = d := le_antisymm hle (not_lt.mp hge)
        have hlc0 : (S b + Polynomial.C c * S a).leadingCoeff = 0 := by
          rw [Polynomial.leadingCoeff, heq_d, hcoeff_d]
        exact hS'b_ne0 (by rw [hS'_apply b]; simp only [↓reduceIte]; exact Polynomial.leadingCoeff_eq_zero.mp hlc0)
      have hsum_lt : ∑ i : Fin k, (S' i).natDegree < ∑ i : Fin k, (S i).natDegree := by
        apply Finset.sum_lt_sum
        · intro i _
          by_cases hib : i = b
          · subst hib; rw [← hdeg_eq]; exact hdeg_lt.le
          · rw [hS'_apply i]; simp [hib]
        · exact ⟨b, Finset.mem_univ b, by rw [← hdeg_eq]; exact hdeg_lt⟩
      rcases ih S' hS'li (by omega) with ⟨U', hU'det, hU'inj, hU'ne⟩
      have hcomp : ∀ i, ∑ l : Fin k, Polynomial.C ((E * U') l i) * S l =
          ∑ m : Fin k, Polynomial.C (U' m i) * S' m := by
        intro i
        dsimp [S']
        simp_rw [Finset.mul_sum, ← mul_assoc, ← Polynomial.C_mul]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro l _
        rw [Matrix.mul_apply, map_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro m _
        rw [mul_comm (E l m) (U' m i)]
      refine ⟨E * U', by rw [Matrix.det_mul, hEdet, one_mul]; exact hU'det,
        by simpa [hcomp] using hU'inj, fun i => by rw [hcomp i]; exact hU'ne i⟩

/-- Falling-factorial Vandermonde matrix `det ((d_i).descFactorial j)_{j, i} ≠ 0` when `d` is injective. -/
lemma det_descFactorial_ne_zero {k : ℕ} (d : Fin k → ℕ) (hd : Function.Injective d) :
    (Matrix.of (fun j i : Fin k => (Nat.descFactorial (d i) j.1 : ℚ))).det ≠ 0 := by
  let p : ℕ → ℚ[X] := fun j => ∏ r ∈ Finset.range j, (Polynomial.X - Polynomial.C (r : ℚ))
  have hp_monic : ∀ j, (p j).Monic := fun j =>
    Polynomial.monic_prod_of_monic _ _ (fun r _ => Polynomial.monic_X_sub_C (r : ℚ))
  have hp_deg : ∀ j, (p j).natDegree = j := fun j => by
    dsimp [p]
    rw [Polynomial.natDegree_prod_of_monic (s := Finset.range j)
      (f := fun r => Polynomial.X - Polynomial.C (r : ℚ))
      (fun r _ => Polynomial.monic_X_sub_C (r : ℚ))]
    simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
  have hp_eval : ∀ (n j : ℕ), (p j).eval (n : ℚ) = (Nat.descFactorial n j : ℚ) := by
    intro n j
    induction j with
    | zero => simp [p]
    | succ j ih =>
      dsimp [p] at ih ⊢
      rw [Finset.prod_range_succ, Polynomial.eval_mul, ih, Polynomial.eval_sub,
          Polynomial.eval_X, Polynomial.eval_C]
      by_cases hjn : j ≤ n
      · rw [Nat.cast_mul, Nat.cast_sub hjn]; ring
      · have h0 : Nat.descFactorial n j = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
        have h1 : n - j = 0 := by omega
        simp [h0, h1]
  let L : Matrix (Fin k) (Fin k) ℚ := Matrix.of fun j m => (p j.1).coeff m.1
  let V : Matrix (Fin k) (Fin k) ℚ := Matrix.of fun m i => (d i : ℚ) ^ m.1
  have hprod : Matrix.of (fun j i : Fin k => (Nat.descFactorial (d i) j.1 : ℚ)) = L * V := by
    ext j i
    simp only [Matrix.of_apply, Matrix.mul_apply, L, V, ← hp_eval]
    rw [Polynomial.eval_eq_sum_range' (show (p j.1).natDegree < k by rw [hp_deg]; exact j.2)]
    rw [← Fin.sum_univ_eq_sum_range]
  have hLtri : L.BlockTriangular OrderDual.toDual := by
    intro j m hlt
    dsimp [L]
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    rw [hp_deg]
    exact hlt
  have hLdet : L.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular L hLtri]
    apply Finset.prod_eq_one
    intro j _
    dsimp [L]
    have h1 := (hp_monic j.1).coeff_natDegree
    rwa [hp_deg] at h1
  have hVdet : V.det ≠ 0 := by
    have hVeq : V = (Matrix.vandermonde (fun i : Fin k => (d i : ℚ)))ᵀ := by
      ext m i; simp [V, Matrix.vandermonde]
    rw [hVeq, Matrix.det_transpose, Matrix.det_vandermonde]
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    rw [Finset.mem_Ioi] at hj
    exact sub_ne_zero.mpr (Nat.cast_injective.ne (hd.ne (ne_of_gt hj)))
  rw [hprod, Matrix.det_mul, hLdet, one_mul]
  exact hVdet

private lemma sum_range_card_le_sum (A : Finset ℕ) :
    ∑ j ∈ Finset.range A.card, j ≤ ∑ x ∈ A, x := by
  generalize hk : A.card = k
  induction k generalizing A with
  | zero => simp
  | succ k ih =>
    have hne : A.Nonempty := Finset.card_pos.mp (by omega)
    set m := A.max' hne
    have hm_mem : m ∈ A := Finset.max'_mem A hne
    have hcard' : (A.erase m).card = k := by rw [Finset.card_erase_of_mem hm_mem, hk]; omega
    have hmk : k ≤ m := by
      have hsub : A ⊆ Finset.range (m + 1) := by
        intro x hx; exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' A x hx))
      have hcle := Finset.card_le_card hsub
      rw [hk, Finset.card_range] at hcle
      omega
    rw [Finset.sum_range_succ, ← Finset.add_sum_erase _ _ hm_mem]
    have hih := ih (A.erase m) hcard'
    omega

/-- Main Casoratian nonvanishing theorem (`paper.tex` Section 3):
the Casoratian determinant `det(S_i(X + j))` of linearly independent polynomials is nonzero! -/
theorem casoratian_det_ne_zero {k : ℕ} (S : Fin k → ℚ[X]) (hli : LinearIndependent ℚ S) :
    (casoratianMat S).det ≠ 0 := by
  rcases exists_distinct_degree_basis S hli with ⟨U, hUdet, hTinj, hTne⟩
  let T : Fin k → ℚ[X] := fun i => ∑ l : Fin k, Polynomial.C (U l i) * S l
  have hmatU : casoratianMat T = casoratianMat S * U.map Polynomial.C := by
    refine Matrix.ext fun j i => ?_
    simp only [casoratianMat, Matrix.of_apply, Matrix.mul_apply, Matrix.map_apply, T,
      Polynomial.sum_comp, Polynomial.mul_comp, Polynomial.C_comp]
    apply Finset.sum_congr rfl
    intro l _; ring
  have hdetU : (casoratianMat T).det = (casoratianMat S).det * Polynomial.C U.det := by
    rw [hmatU, Matrix.det_mul]
    have hmap : (U.map Polynomial.C).det = Polynomial.C U.det :=
      (RingHom.map_det Polynomial.C U).symm
    rw [hmap]
  suffices hTdet : (casoratianMat T).det ≠ 0 by
    intro h0
    rw [h0, zero_mul] at hdetU
    exact hTdet hdetU
  let B : Matrix (Fin k) (Fin k) ℚ[X] :=
    Matrix.of fun j r =>
      if r.1 ≤ j.1 then Polynomial.C ((-1 : ℚ) ^ (j.1 - r.1) * (Nat.choose j.1 r.1 : ℚ)) else 0
  have hBtri : B.BlockTriangular OrderDual.toDual := by
    intro j r hlt
    dsimp [B]
    have hnot : ¬ r.1 ≤ j.1 := not_le.mpr hlt
    simp [hnot]
  have hBdet : B.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular B hBtri]
    apply Finset.prod_eq_one
    intro j _
    simp [B]
  let M : Matrix (Fin k) (Fin k) ℚ[X] := Matrix.of fun j i => iterForwardDiff j.1 (T i)
  have hBM : B * casoratianMat T = M := by
    refine Matrix.ext fun j i => ?_
    simp only [Matrix.mul_apply, B, casoratianMat, M, Matrix.of_apply, iterForwardDiff_eq_sum]
    have h1 : ∑ r : Fin k,
        (if r.1 ≤ j.1 then Polynomial.C ((-1 : ℚ) ^ (j.1 - r.1) * (Nat.choose j.1 r.1 : ℚ)) else 0) *
          (T i).comp (Polynomial.X + Polynomial.C (r.1 : ℚ)) =
        ∑ r ∈ Finset.univ.filter (fun r : Fin k => r.1 ≤ j.1),
          Polynomial.C ((-1 : ℚ) ^ (j.1 - r.1) * (Nat.choose j.1 r.1 : ℚ)) *
            (T i).comp (Polynomial.X + Polynomial.C (r.1 : ℚ)) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro r _; split_ifs <;> simp
    rw [h1]
    apply Finset.sum_bij (fun r _ => r.1)
    · intro r hr; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
      exact Finset.mem_range.mpr (by omega)
    · intro r1 _ r2 _ h; exact Fin.ext h
    · intro m hm; simp only [Finset.mem_range] at hm
      have hmk : m < k := Nat.lt_of_lt_of_le hm j.2
      exact ⟨⟨m, hmk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, show m ≤ j.1 by omega⟩, rfl⟩
    · intro _ _; rfl
  have hMdet : M.det = (casoratianMat T).det := by
    rw [← hBM, Matrix.det_mul, hBdet, one_mul]
  rw [← hMdet]
  let d : Fin k → ℕ := fun i => (T i).natDegree
  have hd_inj : Function.Injective d := hTinj
  have hsum_le : ∑ j : Fin k, j.1 ≤ ∑ i : Fin k, d i := by
    have hcard : (Finset.univ.image d).card = k := by
      rw [Finset.card_image_of_injective _ hd_inj, Finset.card_univ, Fintype.card_fin]
    have hsum_img : ∑ i : Fin k, d i = ∑ x ∈ Finset.univ.image d, x := by
      rw [Finset.sum_image (fun a _ b _ h => hd_inj h)]
    have hfin : ∑ j : Fin k, j.1 = ∑ j ∈ Finset.range k, j := Fin.sum_univ_eq_sum_range id k
    rw [hsum_img, hfin]
    have h1 := sum_range_card_le_sum (Finset.univ.image d)
    rwa [hcard] at h1
  set D_top : ℕ := (∑ i : Fin k, d i) - (∑ j : Fin k, j.1)
  have htop_coeff : (M.det).coeff D_top =
      (∏ i : Fin k, (T i).leadingCoeff) *
        (Matrix.of (fun j i : Fin k => (Nat.descFactorial (d i) j.1 : ℚ))).det := by
    rw [Matrix.det_apply, Matrix.det_apply, Polynomial.finsetSum_coeff, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro σ _
    rw [Units.smul_def, zsmul_eq_mul, Polynomial.coeff_intCast_mul, Units.smul_def, zsmul_eq_mul]
    have hcoeff_prod : (∏ j : Fin k, M (σ j) j).coeff D_top =
        (∏ i : Fin k, (T i).leadingCoeff) * ∏ j : Fin k, (Nat.descFactorial (d j) (σ j).1 : ℚ) := by
      by_cases hex : ∃ i : Fin k, d i < (σ i).1
      · rcases hex with ⟨i₀, hi₀⟩
        have hM0 : M (σ i₀) i₀ = 0 :=
          (iterForwardDiff_degree_and_coeff (σ i₀).1 (T i₀) (d i₀) Polynomial.degree_le_natDegree).1 hi₀
        have hdf0 : Nat.descFactorial (d i₀) (σ i₀).1 = 0 :=
          Nat.descFactorial_eq_zero_iff_lt.mpr hi₀
        have hp1 : (∏ j : Fin k, M (σ j) j) = 0 :=
          Finset.prod_eq_zero (f := fun j : Fin k => M (σ j) j) (Finset.mem_univ i₀) hM0
        have hp2 : (∏ j : Fin k, (Nat.descFactorial (d j) (σ j).1 : ℚ)) = 0 :=
          Finset.prod_eq_zero (f := fun j : Fin k => (Nat.descFactorial (d j) (σ j).1 : ℚ))
            (Finset.mem_univ i₀) (by simp [hdf0])
        rw [hp1, Polynomial.coeff_zero, hp2, mul_zero]
      · push Not at hex
        have hsum_eq : ∑ i : Fin k, (d i - (σ i).1) = D_top := by
          have h1 : (∑ i : Fin k, (d i - (σ i).1)) + (∑ i : Fin k, (σ i).1) = ∑ i : Fin k, d i := by
            rw [← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl
            intro i _; exact Nat.sub_add_cancel (hex i)
          have h2 : ∑ i : Fin k, (σ i).1 = ∑ j : Fin k, j.1 :=
            Equiv.sum_comp σ (fun j : Fin k => j.1)
          omega
        have hprod_top : ∀ (S : Finset (Fin k)) (P : Fin k → ℚ[X]) (n : Fin k → ℕ),
            (∀ i ∈ S, (P i).degree ≤ (n i : WithBot ℕ)) →
            (∏ i ∈ S, P i).coeff (∑ i ∈ S, n i) = ∏ i ∈ S, (P i).coeff (n i) := by
          intro S P n hP
          classical
          induction S using Finset.induction_on with
          | empty => simp
          | insert a S ha ih =>
            rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.prod_insert ha]
            have hdegA := hP a (Finset.mem_insert_self a S)
            have hdegS : (∏ i ∈ S, P i).degree ≤ ((∑ i ∈ S, n i : ℕ) : WithBot ℕ) := by
              refine (Polynomial.degree_prod_le S P).trans ?_
              have : ∑ i ∈ S, (P i).degree ≤ ∑ i ∈ S, ((n i : ℕ) : WithBot ℕ) :=
                Finset.sum_le_sum (fun i hi => hP i (Finset.mem_insert_of_mem hi))
              simpa [Nat.cast_sum] using this
            rw [Polynomial.coeff_mul]
            rw [Finset.sum_eq_single (n a, ∑ i ∈ S, n i)]
            · rw [ih (fun i hi => hP i (Finset.mem_insert_of_mem hi))]
            · intro p hp hne
              rw [Finset.mem_antidiagonal] at hp
              by_cases hgt : n a < p.1
              · rw [Polynomial.coeff_eq_zero_of_degree_lt (hdegA.trans_lt (WithBot.coe_lt_coe.mpr hgt)), zero_mul]
              · have hgt2 : ∑ i ∈ S, n i < p.2 := by
                  rcases p with ⟨p1, p2⟩
                  dsimp at hp hgt ⊢
                  have hne' : p1 ≠ n a ∨ p2 ≠ ∑ i ∈ S, n i := by
                    by_contra hboth
                    push Not at hboth
                    exact hne (Prod.ext hboth.1 hboth.2)
                  omega
                rw [Polynomial.coeff_eq_zero_of_degree_lt (hdegS.trans_lt (WithBot.coe_lt_coe.mpr hgt2)), mul_zero]
            · intro hnot
              exact (hnot (Finset.mem_antidiagonal.mpr rfl)).elim
        rw [← hsum_eq, hprod_top Finset.univ (fun i => M (σ i) i) (fun i => d i - (σ i).1)
            (fun i _ => ((iterForwardDiff_degree_and_coeff (σ i).1 (T i) (d i) Polynomial.degree_le_natDegree).2 (hex i)).1)]
        rw [← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl
        intro i _
        have hc := ((iterForwardDiff_degree_and_coeff (σ i).1 (T i) (d i) Polynomial.degree_le_natDegree).2 (hex i)).2
        dsimp [M]
        rw [hc]
        have hlc : (T i).coeff (d i) = (T i).leadingCoeff := rfl
        rw [hlc, mul_comm]
    rw [hcoeff_prod]
    simp only [Matrix.of_apply]
    ring
  intro hM0
  rw [hM0, Polynomial.coeff_zero] at htop_coeff
  have hlc_ne : ∏ i : Fin k, (T i).leadingCoeff ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i _ => Polynomial.leadingCoeff_ne_zero.mpr (hTne i))
  have hdet_ne : (Matrix.of (fun j i : Fin k => (Nat.descFactorial (d i) j.1 : ℚ))).det ≠ 0 :=
    det_descFactorial_ne_zero d hd_inj
  exact mul_ne_zero hlc_ne hdet_ne htop_coeff.symm

/-! ## Part 3: Signed maximal minors `q_j` and common zero divisor `G` -/

/-- `(k + 1) × k` shift matrix `N_{j, i} = S_i(X + j)` for `j : Fin (k + 1)`, `i : Fin k`. -/
def shiftMatrix {k : ℕ} (S : Fin k → ℚ[X]) : Matrix (Fin (k + 1)) (Fin k) ℚ[X] :=
  Matrix.of fun j i => (S i).comp (Polynomial.X + Polynomial.C (j.1 : ℚ))

/-- Signed maximal minor `q_j = (-1)^j * det(shiftMatrix S with row j deleted)`. -/
def casoratianCofactor {k : ℕ} (S : Fin k → ℚ[X]) (j : Fin (k + 1)) : ℚ[X] :=
  (-1 : ℚ[X]) ^ j.1 * ((shiftMatrix S).submatrix j.succAbove id).det

/-- The Casoratian cofactors annihilate every `S_i`: `∑_{j=0}^k q_j(X) * S_i(X + j) = 0`. -/
theorem sum_casoratianCofactor_mul_shift_eq_zero {k : ℕ} (S : Fin k → ℚ[X]) (i₀ : Fin k) :
    ∑ j : Fin (k + 1), casoratianCofactor S j * (S i₀).comp (Polynomial.X + Polynomial.C (j.1 : ℚ)) = 0 := by
  let A : Matrix (Fin (k + 1)) (Fin (k + 1)) ℚ[X] :=
    Matrix.of fun j c =>
      Fin.cases ((S i₀).comp (Polynomial.X + Polynomial.C (j.1 : ℚ)))
        (fun i => (S i).comp (Polynomial.X + Polynomial.C (j.1 : ℚ))) c
  have hdet0 : A.det = 0 := by
    apply Matrix.det_zero_of_column_eq (show (0 : Fin (k + 1)) ≠ i₀.succ from (Fin.succ_ne_zero i₀).symm)
    intro j
    simp [A]
  rw [Matrix.det_succ_column_zero] at hdet0
  convert hdet0 using 1
  apply Finset.sum_congr rfl
  intro j _
  unfold casoratianCofactor
  have hsub : A.submatrix j.succAbove Fin.succ = (shiftMatrix S).submatrix j.succAbove id := by
    ext r c; simp [A, shiftMatrix]
  rw [hsub]
  simp only [A, Matrix.of_apply, Fin.cases_zero]
  ring

/-- The last cofactor `q_k = (-1)^k * det(casoratianMat S)` is nonzero when `S` is linearly independent. -/
theorem casoratianCofactor_last_ne_zero {k : ℕ} (S : Fin k → ℚ[X]) (hli : LinearIndependent ℚ S) :
    casoratianCofactor S (Fin.last k) ≠ 0 := by
  unfold casoratianCofactor
  have hsub : (shiftMatrix S).submatrix (Fin.last k).succAbove id = casoratianMat S := by
    ext j i
    simp [shiftMatrix, casoratianMat, Fin.succAbove_last]
  rw [hsub]
  exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (casoratian_det_ne_zero S hli)

/-- Degree bound: if `∀ i, deg (S i) ≤ D`, then `deg (q_j) ≤ k * D`. -/
theorem natDegree_casoratianCofactor_le {k D : ℕ} (S : Fin k → ℚ[X])
    (hD : ∀ i, (S i).natDegree ≤ D) (j : Fin (k + 1)) :
    (casoratianCofactor S j).natDegree ≤ k * D := by
  unfold casoratianCofactor
  have h1 : ((-1 : ℚ[X]) ^ j.1 * ((shiftMatrix S).submatrix j.succAbove id).det).natDegree ≤
      (((shiftMatrix S).submatrix j.succAbove id).det).natDegree := by
    have hpow : (-1 : ℚ[X]) ^ j.1 = Polynomial.C ((-1 : ℚ) ^ j.1) := by simp
    rw [hpow]
    exact Polynomial.natDegree_C_mul_le _ _
  refine h1.trans ?_
  rw [Matrix.det_apply]
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun σ _ => ?_⟩
  dsimp only [Function.comp_apply]
  rw [Units.smul_def, zsmul_eq_mul, ← Polynomial.C_eq_intCast]
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  calc
    ∑ i : Fin k, ((shiftMatrix S).submatrix j.succAbove id (σ i) i).natDegree
      ≤ ∑ _i : Fin k, D := by
        apply Finset.sum_le_sum
        intro i _
        simp only [Matrix.submatrix_apply, shiftMatrix, Matrix.of_apply, id_eq]
        exact (Polynomial.natDegree_comp_le).trans
          (by rw [Polynomial.natDegree_X_add_C, mul_one]; exact hD i)
    _ = k * D := by simp

/-- Common-root lemma (`paper.tex` Section 3):
if a nonzero linear combination `∑_i c_i S_i` vanishes at `x, x + 1, ..., x + k`,
then every Casoratian cofactor `q_j` vanishes at `x`! -/
theorem casoratianCofactor_eval_eq_zero_of_common_root {k : ℕ} (S : Fin k → ℚ[X])
    (x : ℚ) (c : Fin k → ℚ) (hc : c ≠ 0)
    (hvanish : ∀ r : Fin (k + 1), (∑ i : Fin k, Polynomial.C (c i) * S i).eval (x + (r.1 : ℚ)) = 0)
    (j : Fin (k + 1)) :
    (casoratianCofactor S j).eval x = 0 := by
  unfold casoratianCofactor
  rw [Polynomial.eval_mul]
  set Mx : Matrix (Fin k) (Fin k) ℚ :=
    ((shiftMatrix S).submatrix j.succAbove id).map (Polynomial.evalRingHom x)
  have hdet_eval : (((shiftMatrix S).submatrix j.succAbove id).det).eval x = Mx.det := by
    change (Polynomial.evalRingHom x) ((shiftMatrix S).submatrix j.succAbove id).det = _
    exact RingHom.map_det (Polynomial.evalRingHom x) ((shiftMatrix S).submatrix j.succAbove id)
  rw [hdet_eval]
  have hmul0 : Mx.mulVec c = 0 := by
    ext r
    simp only [Mx, Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.submatrix_apply,
      shiftMatrix, Matrix.of_apply, id_eq, Polynomial.coe_evalRingHom, Pi.zero_apply]
    have hvr := hvanish (j.succAbove r)
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C] at hvr
    convert hvr using 1
    apply Finset.sum_congr rfl
    intro i _
    rw [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, mul_comm]
  have hdet0 : Mx.det = 0 := by
    by_contra hdet
    have h1 := congr_arg Mx⁻¹.mulVec hmul0
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet),
        Matrix.one_mulVec, Matrix.mulVec_zero] at h1
    exact hc h1
  rw [hdet0, mul_zero]

/-- Dividing out the common-root polynomial `G(X) = ∏_{x ∈ R} (X - x)` from all cofactors `q_j`
gives reduced cofactors `q_tilde_j` of degree `≤ k * D - R.card` with `q_tilde_k ≠ 0`! -/
theorem exists_reduced_casoratian_cofactors {k D : ℕ} (S : Fin k → ℚ[X])
    (hli : LinearIndependent ℚ S) (hD : ∀ i, (S i).natDegree ≤ D)
    (R : Finset ℚ)
    (hR : ∀ x ∈ R, ∃ c : Fin k → ℚ, c ≠ 0 ∧
      ∀ r : Fin (k + 1), (∑ i : Fin k, Polynomial.C (c i) * S i).eval (x + (r.1 : ℚ)) = 0) :
    ∃ qTilde : Fin (k + 1) → ℚ[X],
      qTilde (Fin.last k) ≠ 0 ∧
      (∀ j, (qTilde j).natDegree ≤ k * D - R.card) ∧
      (∀ i₀ : Fin k, ∑ j : Fin (k + 1), qTilde j * (S i₀).comp (Polynomial.X + Polynomial.C (j.1 : ℚ)) = 0) := by
  let G : ℚ[X] := ∏ x ∈ R, (Polynomial.X - Polynomial.C x)
  have hGmonic : G.Monic :=
    Polynomial.monic_prod_of_monic _ _ (fun x _ => Polynomial.monic_X_sub_C x)
  have hGne0 : G ≠ 0 := hGmonic.ne_zero
  have hGdeg : G.natDegree = R.card := by
    dsimp [G]
    rw [Polynomial.natDegree_prod_of_monic (s := R)
      (f := fun x => Polynomial.X - Polynomial.C x)
      (fun x _ => Polynomial.monic_X_sub_C x)]
    simp
  have hGdvd : ∀ j : Fin (k + 1), G ∣ casoratianCofactor S j := by
    intro j
    apply Finset.prod_dvd_of_coprime
    · intro x _ y _ hxy
      have hne : y - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hxy)
      refine ⟨Polynomial.C (1 / (y - x)), -Polynomial.C (1 / (y - x)), ?_⟩
      have hsub : (Polynomial.X - Polynomial.C x) - (Polynomial.X - Polynomial.C y) =
          Polynomial.C (y - x) := by rw [Polynomial.C_sub]; ring
      calc
        Polynomial.C (1 / (y - x)) * (Polynomial.X - Polynomial.C x) +
            -Polynomial.C (1 / (y - x)) * (Polynomial.X - Polynomial.C y)
          = Polynomial.C (1 / (y - x)) * ((Polynomial.X - Polynomial.C x) - (Polynomial.X - Polynomial.C y)) := by ring
        _ = Polynomial.C (1 / (y - x)) * Polynomial.C (y - x) := by rw [hsub]
        _ = Polynomial.C (1 / (y - x) * (y - x)) := Polynomial.C_mul.symm
        _ = 1 := by rw [one_div_mul_cancel hne, map_one]
    · intro x hx
      rcases hR x hx with ⟨c, hc, hvan⟩
      exact Polynomial.dvd_iff_isRoot.mpr
        (casoratianCofactor_eval_eq_zero_of_common_root S x c hc hvan j)
  choose qTilde hqTilde using hGdvd
  refine ⟨qTilde, ?_, ?_, ?_⟩
  · intro h0
    have hlast := hqTilde (Fin.last k)
    rw [h0, mul_zero] at hlast
    exact casoratianCofactor_last_ne_zero S hli hlast
  · intro j
    by_cases hq0 : qTilde j = 0
    · rw [hq0, Polynomial.natDegree_zero]; exact Nat.zero_le _
    · have hmul := hqTilde j
      have hdeg_add : (casoratianCofactor S j).natDegree = G.natDegree + (qTilde j).natDegree := by
        rw [hmul, Polynomial.natDegree_mul hGne0 hq0]
      have hle := natDegree_casoratianCofactor_le S hD j
      rw [hGdeg] at hdeg_add
      omega
  · intro i₀
    have hsum0 := sum_casoratianCofactor_mul_shift_eq_zero S i₀
    have hfac : G * ∑ j : Fin (k + 1), qTilde j * (S i₀).comp (Polynomial.X + Polynomial.C (j.1 : ℚ)) = 0 := by
      rw [Finset.mul_sum]
      convert hsum0 using 2 with j
      rw [hqTilde j, mul_assoc]
    exact (mul_eq_zero.mp hfac).resolve_left hGne0

end OddZetaCount
