import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic

/-!
# Hurwitz Grids, Multiplication Identities, and Descartes Full-Rank Theorems

Establishes:
1. `zetaNat` and `hurwitzZetaNat` together with the exact identification with Mathlib's `riemannZeta`.
2. Exact Hurwitz multiplication identities for:
   - Full noninteger grids `Θ_b = {a/b : 1 ≤ a < b}`: `∑ θ, ζ(i, θ) = (b^i - 1) ζ(i)`.
   - Half-step grids `Θ_m = {(2j+1)/(2m) : 0 ≤ j < m}`: `∑ θ, ζ(i, θ) = (2^i - 1) m^i ζ(i)`.
3. Sparse-polynomial positive-root bound (Descartes' rule via Rolle's theorem induction):
   any nonzero real linear combination of `k` distinct powers `x^(α_j)` has at most `k - 1`
   strictly positive real roots.
4. Full-rank elimination corollaries:
   - Any `r` columns of `(m^i - 1)` (`m > 1`) are linearly independent over `ℝ`.
   - Any `r` columns of `(m^i)` (`m > 0`) are linearly independent over `ℝ`.
-/

noncomputable section
set_option autoImplicit false

namespace OddZetaCount

open Finset BigOperators

/-! ## Part 1: Zeta and Hurwitz zeta series -/

/-- Real Dirichlet series `ζ(s) = ∑_{ν ≥ 0} (ν + 1)^(-s)`. -/
def zetaNat (s : ℕ) : ℝ :=
  ∑' ν : ℕ, 1 / ((ν : ℝ) + 1) ^ s

/-- Real Hurwitz zeta series `ζ(s, θ) = ∑_{ν ≥ 0} (ν + θ)^(-s)`. -/
def hurwitzZetaNat (s : ℕ) (θ : ℝ) : ℝ :=
  ∑' ν : ℕ, 1 / ((ν : ℝ) + θ) ^ s

lemma summable_zetaNat {s : ℕ} (hs : 2 ≤ s) :
    Summable (fun ν : ℕ => 1 / ((ν : ℝ) + 1) ^ s) := by
  simpa only [Nat.cast_add, Nat.cast_one] using
    (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by omega : 1 < s))

lemma riemannZeta_nat_eq_ofReal {s : ℕ} (hs : 2 ≤ s) :
    riemannZeta (s : ℂ) = (zetaNat s : ℂ) := by
  have hsC : 1 < (s : ℂ).re := by
    simpa using (show (1 : ℝ) < s by exact_mod_cast (show 1 < s by omega))
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hsC, zetaNat, Complex.ofReal_tsum]
  apply tsum_congr
  intro k
  simp

lemma zetaNat_eq_re_riemannZeta {s : ℕ} (hs : 2 ≤ s) :
    zetaNat s = (riemannZeta (s : ℂ)).re := by
  rw [riemannZeta_nat_eq_ofReal hs]
  rfl

lemma summable_hurwitzZetaNat {s : ℕ} (hs : 2 ≤ s) {θ : ℝ} (hθ : 0 < θ) :
    Summable (fun ν : ℕ => 1 / ((ν : ℝ) + θ) ^ s) := by
  have hshift : Summable (fun ν : ℕ => 1 / ((ν : ℝ) + 1) ^ s) := summable_zetaNat hs
  rw [← summable_nat_add_iff 1]
  refine Summable.of_nonneg_of_le (fun ν => by positivity) (fun ν => ?_) hshift
  apply div_le_div_of_nonneg_left zero_le_one (by positivity)
  apply pow_le_pow_left₀ (by positivity)
  push_cast
  linarith

/-- Core Hurwitz multiplication identity:
`∑_{a=0}^{b-1} ζ(s, (a + 1)/b) = b^s ζ(s)` for `b ≥ 1`, `s ≥ 2`. -/
theorem hurwitz_mul_all {s b : ℕ} (hs : 2 ≤ s) (hb : 0 < b) :
    ∑ a ∈ Finset.range b, hurwitzZetaNat s (((a : ℝ) + 1) / (b : ℝ)) =
      (b : ℝ) ^ s * zetaNat s := by
  have hbR : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have hsum : ∀ a ∈ Finset.range b,
      Summable (fun ν : ℕ => 1 / ((ν : ℝ) + ((a : ℝ) + 1) / (b : ℝ)) ^ s) :=
    fun a _ => summable_hurwitzZetaNat hs (by positivity)
  unfold hurwitzZetaNat
  rw [← Summable.tsum_finsetSum hsum]
  rw [zetaNat, ← tsum_mul_left]
  have hsumm : Summable (fun m : ℕ => (b : ℝ) ^ s * (1 / ((m : ℝ) + 1) ^ s)) :=
    (summable_zetaNat hs).mul_left ((b : ℝ) ^ s)
  let e : ℕ × Fin b ≃ ℕ := {
    toFun := fun p => b * p.1 + p.2.1
    invFun := fun m => (m / b, ⟨m % b, Nat.mod_lt m hb⟩)
    left_inv := fun ⟨ν, ⟨a, ha⟩⟩ => by
      ext
      · dsimp
        rw [Nat.mul_add_div hb, Nat.div_eq_of_lt ha, add_zero]
      · dsimp
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt ha]
    right_inv := fun m => Nat.div_add_mod m b
  }
  have h1 := e.tsum_eq (fun m : ℕ => (b : ℝ) ^ s * (1 / ((m : ℝ) + 1) ^ s))
  rw [← h1]
  have hsumm_prod : Summable (fun p : ℕ × Fin b =>
      (b : ℝ) ^ s * (1 / ((e p : ℝ) + 1) ^ s)) :=
    hsumm.comp_injective e.injective
  rw [hsumm_prod.tsum_prod]
  apply tsum_congr
  intro ν
  rw [tsum_fintype, ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro a _
  dsimp [e]
  have hden : (ν : ℝ) + ((a.1 : ℝ) + 1) / (b : ℝ) =
      (((b * ν + a.1 : ℕ) : ℝ) + 1) / (b : ℝ) := by
    push_cast
    field_simp
    ring
  rw [hden, div_pow, one_div_div, mul_one_div]

/-- Full noninteger grid Hurwitz identity:
`∑_{a=1}^{b-1} ζ(s, a/b) = (b^s - 1) ζ(s)` for `b ≥ 1`, `s ≥ 2`. -/
theorem hurwitz_mul_full {s b : ℕ} (hs : 2 ≤ s) (hb : 0 < b) :
    ∑ a ∈ Finset.Ico 1 b, hurwitzZetaNat s ((a : ℝ) / (b : ℝ)) =
      ((b : ℝ) ^ s - 1) * zetaNat s := by
  have hall := hurwitz_mul_all hs hb
  have hrange : Finset.range b = Finset.range ((b - 1) + 1) := by
    rw [Nat.sub_add_cancel hb]
  rw [hrange, Finset.sum_range_succ] at hall
  have hlast : hurwitzZetaNat s (((((b - 1 : ℕ) : ℝ) + 1) / (b : ℝ))) = zetaNat s := by
    have hbR : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
    have h1 : (((b - 1 : ℕ) : ℝ) + 1) / (b : ℝ) = 1 := by
      rw [Nat.cast_sub hb, Nat.cast_one, sub_add_cancel, div_self hbR]
    rw [h1, hurwitzZetaNat, zetaNat]
  rw [hlast] at hall
  have hshift : ∑ a ∈ Finset.Ico 1 b, hurwitzZetaNat s ((a : ℝ) / (b : ℝ)) =
      ∑ a ∈ Finset.range (b - 1), hurwitzZetaNat s (((a : ℝ) + 1) / (b : ℝ)) := by
    apply Finset.sum_bij (fun a _ => a - 1)
    · intro a ha
      simp only [Finset.mem_Ico] at ha
      simp only [Finset.mem_range]
      omega
    · intro a₁ ha₁ a₂ ha₂ heq
      simp only [Finset.mem_Ico] at ha₁ ha₂
      omega
    · intro j hj
      simp only [Finset.mem_range] at hj
      refine ⟨j + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro a ha
      simp only [Finset.mem_Ico] at ha
      rw [Nat.cast_sub ha.1, Nat.cast_one, sub_add_cancel]
  rw [hshift]
  linarith

/-- Half-step grid Hurwitz identity:
`∑_{j=0}^{m-1} ζ(s, (2j+1)/(2m)) = (2^s - 1) m^s ζ(s)` for `m ≥ 1`, `s ≥ 2`. -/
theorem hurwitz_mul_half {s m : ℕ} (hs : 2 ≤ s) (hm : 0 < m) :
    ∑ j ∈ Finset.range m, hurwitzZetaNat s ((2 * (j : ℝ) + 1) / (2 * (m : ℝ))) =
      ((2 : ℝ) ^ s - 1) * (m : ℝ) ^ s * zetaNat s := by
  have h2m := hurwitz_mul_all hs (show 0 < 2 * m by omega)
  have hm_all := hurwitz_mul_all hs hm
  let E := (Finset.range m).image (fun j => 2 * j)
  let O := (Finset.range m).image (fun j => 2 * j + 1)
  have hunion : Finset.range (2 * m) = E ∪ O := by
    ext a
    simp only [Finset.mem_range, Finset.mem_union, E, O, Finset.mem_image]
    constructor
    · intro ha
      rcases Nat.even_or_odd a with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · left; exact ⟨j, by omega, by ring⟩
      · right; exact ⟨j, by omega, by ring⟩
    · rintro (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) <;> omega
  have hdisj : Disjoint E O := by
    rw [Finset.disjoint_left]
    intro a hE hO
    simp only [E, O, Finset.mem_image] at hE hO
    rcases hE with ⟨j₁, _, rfl⟩
    rcases hO with ⟨j₂, _, h⟩
    omega
  rw [hunion, Finset.sum_union hdisj] at h2m
  rw [Finset.sum_image (fun a _ b _ h => by omega),
      Finset.sum_image (fun a _ b _ h => by omega)] at h2m
  have hE_eq : ∑ j ∈ Finset.range m, hurwitzZetaNat s (((2 * j : ℕ) + 1 : ℝ) / ((2 * m : ℕ) : ℝ)) =
      ∑ j ∈ Finset.range m, hurwitzZetaNat s ((2 * (j : ℝ) + 1) / (2 * (m : ℝ))) := by
    apply Finset.sum_congr rfl
    intro j _
    push_cast
    rfl
  have hO_eq : ∑ j ∈ Finset.range m, hurwitzZetaNat s (((2 * j + 1 : ℕ) + 1 : ℝ) / ((2 * m : ℕ) : ℝ)) =
      ∑ j ∈ Finset.range m, hurwitzZetaNat s (((j : ℝ) + 1) / (m : ℝ)) := by
    apply Finset.sum_congr rfl
    intro j _
    have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    have hfrac : (((2 * j + 1 : ℕ) : ℝ) + 1) / ((2 * m : ℕ) : ℝ) = ((j : ℝ) + 1) / (m : ℝ) := by
      push_cast
      field_simp
      ring
    rw [hfrac]
  rw [hE_eq, hO_eq, hm_all] at h2m
  have hpow : (((2 * m : ℕ) : ℝ)) ^ s = (2 : ℝ) ^ s * (m : ℝ) ^ s := by
    push_cast
    rw [mul_pow]
  rw [hpow] at h2m
  linarith

/-! ## Part 2: Descartes' rule / Sparse polynomial positive-root bound -/

/-- A generalized polynomial `∑ i, c i * x ^ (α i)` with strictly increasing natural exponents
and nonzero coefficients has at most `k - 1` strictly positive real roots. -/
theorem sparse_poly_pos_roots_le :
    ∀ (k : ℕ) (α : Fin k → ℕ) (_hα : StrictMono α) (c : Fin k → ℝ)
      (_hc : ∃ i, c i ≠ 0) (roots : Finset ℝ) (_hpos : ∀ x ∈ roots, 0 < x)
      (_hzero : ∀ x ∈ roots, ∑ i : Fin k, c i * x ^ (α i) = 0),
      roots.card ≤ k - 1 := by
  intro k
  induction k with
  | zero =>
    intro α _ c ⟨i, _⟩
    exact Fin.elim0 i
  | succ k ih =>
    intro α hα c hc roots hpos hzero
    by_cases hc0 : c 0 = 0
    · have hc' : ∃ j : Fin k, c j.succ ≠ 0 := by
        rcases hc with ⟨i, hi⟩
        revert hi
        refine Fin.cases (fun h0 => absurd hc0 h0) (fun j hj => ⟨j, hj⟩) i
      have hle := ih (fun j => α j.succ) (fun a b hab => hα (Fin.succ_lt_succ_iff.mpr hab))
        (fun j => c j.succ) hc' roots hpos (fun x hx => by
          have h0 := hzero x hx
          rw [Fin.sum_univ_succ, hc0, zero_mul, zero_add] at h0
          exact h0)
      omega
    · cases k with
      | zero =>
        by_contra h
        have hne : roots.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨x, hx⟩ := hne
        have h0 := hzero x hx
        rw [Fin.sum_univ_one] at h0
        have hxpos : 0 < x := hpos x hx
        have hpow : x ^ (α 0) ≠ 0 := pow_ne_zero _ hxpos.ne'
        exact hc0 ((mul_eq_zero.mp h0).resolve_right hpow)
      | succ m =>
        by_cases hcard : roots.card ≤ 1
        · omega
        · set r := roots.card
          have hr2 : 2 ≤ r := by omega
          let emb := roots.orderEmbOfFin rfl
          let g : ℝ → ℝ := fun x =>
            c 0 + ∑ j : Fin (m + 1), c j.succ * x ^ (α j.succ - α 0)
          have hg_zero : ∀ x ∈ roots, g x = 0 := by
            intro x hx
            have h0 := hzero x hx
            have hxpos : 0 < x := hpos x hx
            have hpow : x ^ (α 0) ≠ 0 := pow_ne_zero _ hxpos.ne'
            have hmul : g x * x ^ (α 0) = ∑ i : Fin (m + 2), c i * x ^ (α i) := by
              rw [Fin.sum_univ_succ]
              dsimp [g]
              rw [add_mul, Finset.sum_mul]
              congr 1
              apply Finset.sum_congr rfl
              intro j _
              have hlt : α 0 ≤ α j.succ := (hα (Fin.succ_pos j)).le
              rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hlt]
            exact (mul_eq_zero.mp (hmul.trans h0)).resolve_right hpow
          let g' : ℝ → ℝ := fun x =>
            ∑ j : Fin (m + 1), (c j.succ * ((α j.succ - α 0 : ℕ) : ℝ)) *
              x ^ (α j.succ - α 0 - 1)
          have hg_deriv : ∀ x : ℝ, HasDerivAt g (g' x) x := by
            intro x
            have hsum : HasDerivAt (fun t : ℝ => ∑ j : Fin (m + 1), c j.succ * t ^ (α j.succ - α 0))
                (g' x) x := by
              dsimp [g']
              apply HasDerivAt.fun_sum
              intro j _
              have h1 := (hasDerivAt_pow (α j.succ - α 0) x).const_mul (c j.succ)
              simpa [mul_assoc] using h1
            simpa [g] using (hasDerivAt_const x (c 0)).fun_add hsum
          have hex_rolle : ∀ t : Fin (r - 1),
              ∃ y : ℝ, emb ⟨t.1, by omega⟩ < y ∧ y < emb ⟨t.1 + 1, by omega⟩ ∧ g' y = 0 := by
            intro t
            have hlt : emb ⟨t.1, by omega⟩ < emb ⟨t.1 + 1, by omega⟩ :=
              emb.strictMono (by simp [Fin.lt_def])
            have hm1 : emb ⟨t.1, by omega⟩ ∈ roots := Finset.orderEmbOfFin_mem roots rfl _
            have hm2 : emb ⟨t.1 + 1, by omega⟩ ∈ roots := Finset.orderEmbOfFin_mem roots rfl _
            have hcont : ContinuousOn g (Set.Icc (emb ⟨t.1, by omega⟩) (emb ⟨t.1 + 1, by omega⟩)) :=
              fun x _ => (hg_deriv x).continuousAt.continuousWithinAt
            have heq : g (emb ⟨t.1, by omega⟩) = g (emb ⟨t.1 + 1, by omega⟩) := by
              rw [hg_zero _ hm1, hg_zero _ hm2]
            obtain ⟨y, hyIoo, hyderiv⟩ := exists_deriv_eq_zero hlt hcont heq
            exact ⟨y, hyIoo.1, hyIoo.2, by rw [← (hg_deriv y).deriv]; exact hyderiv⟩
          choose y_fn hy_lo hy_hi hy_zero using hex_rolle
          by_cases hrest : ∀ j : Fin (m + 1), c j.succ = 0
          · exfalso
            have h0 := hg_zero (emb ⟨0, by omega⟩) (Finset.orderEmbOfFin_mem roots rfl _)
            dsimp [g] at h0
            simp [hrest] at h0
            exact hc0 h0
          · push Not at hrest
            obtain ⟨j₀, hj₀⟩ := hrest
            have hc'_nz : ∃ j : Fin (m + 1), c j.succ * ((α j.succ - α 0 : ℕ) : ℝ) ≠ 0 := by
              refine ⟨j₀, mul_ne_zero hj₀ ?_⟩
              have hlt : α 0 < α j₀.succ := hα (Fin.succ_pos j₀)
              exact Nat.cast_ne_zero.mpr (by omega)
            let roots' : Finset ℝ := Finset.univ.image y_fn
            have hinj : Function.Injective y_fn := by
              intro a b hab
              by_contra hne
              rcases lt_or_gt_of_ne hne with hlt | hgt
              · have h1 : y_fn a < emb ⟨a.1 + 1, by omega⟩ := hy_hi a
                have h2 : emb ⟨a.1 + 1, by omega⟩ ≤ emb ⟨b.1, by omega⟩ :=
                  emb.monotone (by simp [Fin.le_def]; omega)
                have h3 : emb ⟨b.1, by omega⟩ < y_fn b := hy_lo b
                linarith
              · have h1 : y_fn b < emb ⟨b.1 + 1, by omega⟩ := hy_hi b
                have h2 : emb ⟨b.1 + 1, by omega⟩ ≤ emb ⟨a.1, by omega⟩ :=
                  emb.monotone (by simp [Fin.le_def]; omega)
                have h3 : emb ⟨a.1, by omega⟩ < y_fn a := hy_lo a
                linarith
            have hcard' : roots'.card = r - 1 := by
              rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
            have hα' : StrictMono (fun j : Fin (m + 1) => α j.succ - α 0 - 1) := by
              intro a b hab
              dsimp only
              have h1 : α 0 < α a.succ := hα (Fin.succ_pos a)
              have h2 : α a.succ < α b.succ := hα (Fin.succ_lt_succ_iff.mpr hab)
              omega
            have hle' := ih (fun j => α j.succ - α 0 - 1) hα'
              (fun j => c j.succ * ((α j.succ - α 0 : ℕ) : ℝ)) hc'_nz roots'
              (fun y hy => by
                simp only [roots', Finset.mem_image, Finset.mem_univ, true_and] at hy
                rcases hy with ⟨t, rfl⟩
                have hpt := hpos (emb ⟨t.1, by omega⟩) (Finset.orderEmbOfFin_mem roots rfl _)
                exact hpt.trans (hy_lo t))
              (fun y hy => by
                simp only [roots', Finset.mem_image, Finset.mem_univ, true_and] at hy
                rcases hy with ⟨t, rfl⟩
                exact hy_zero t)
            omega

/-- Any `r` columns of the pure-power matrix `(m^i)` (`m > 0`, distinct `m`, distinct `i`)
are linearly independent over `ℝ`. -/
theorem purePower_matrix_det_ne_zero {r : ℕ}
    (idx : Fin r → ℕ) (hidx : StrictMono idx)
    (sc : Fin r → ℝ) (hsc_pos : ∀ j, 0 < sc j) (hsc_inj : Function.Injective sc) :
    (Matrix.of (fun i j : Fin r => (sc j) ^ (idx i))).det ≠ 0 := by
  intro hdet
  rw [← Matrix.det_transpose] at hdet
  obtain ⟨c, hc_nz, hc_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hex : ∃ i, c i ≠ 0 := Function.ne_iff.mp hc_nz
  let roots : Finset ℝ := Finset.univ.image sc
  have hcard : roots.card = r := by
    rw [Finset.card_image_of_injective _ hsc_inj, Finset.card_univ, Fintype.card_fin]
  have hle := sparse_poly_pos_roots_le r idx hidx c hex roots
    (fun x hx => by
      simp only [roots, Finset.mem_image, Finset.mem_univ, true_and] at hx
      rcases hx with ⟨j, rfl⟩
      exact hsc_pos j)
    (fun x hx => by
      simp only [roots, Finset.mem_image, Finset.mem_univ, true_and] at hx
      rcases hx with ⟨j, rfl⟩
      have hj := congr_fun hc_mul j
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
        Pi.zero_apply] at hj
      simpa [mul_comm] using hj)
  cases r with
  | zero => exact (Function.ne_iff.mp hc_nz).elim (fun i _ => Fin.elim0 i)
  | succ m => omega

/-- Any `r` columns of the full-grid elimination matrix `(m^i - 1)` (`m > 1`, `i ≥ 1`)
are linearly independent over `ℝ`. -/
theorem fullGrid_elimMatrix_det_ne_zero {r : ℕ}
    (idx : Fin r → ℕ) (hidx_pos : ∀ i, 0 < idx i) (hidx : StrictMono idx)
    (sc : Fin r → ℝ) (hsc_gt1 : ∀ j, 1 < sc j) (hsc_inj : Function.Injective sc) :
    (Matrix.of (fun i j : Fin r => (sc j) ^ (idx i) - 1)).det ≠ 0 := by
  intro hdet
  rw [← Matrix.det_transpose] at hdet
  obtain ⟨c, hc_nz, hc_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  let α : Fin (r + 1) → ℕ := Fin.cases 0 idx
  have hα : StrictMono α := by
    intro a b
    refine Fin.cases ?_ (fun a' => ?_) a
    · refine Fin.cases ?_ (fun b' => ?_) b
      · intro h; exact absurd h (lt_irrefl _)
      · intro _; simpa [α] using hidx_pos b'
    · refine Fin.cases ?_ (fun b' => ?_) b
      · intro h; exact absurd h (not_lt.mpr (Fin.zero_le _))
      · intro h; exact hidx (Fin.succ_lt_succ_iff.mp h)
  let c' : Fin (r + 1) → ℝ := Fin.cases (-(∑ i : Fin r, c i)) c
  have hc'_nz : ∃ i, c' i ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hc_nz
    exact ⟨i.succ, hi⟩
  let roots : Finset ℝ := insert (1 : ℝ) (Finset.univ.image sc)
  have h1_not : (1 : ℝ) ∉ Finset.univ.image sc := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro j hj
    linarith [hsc_gt1 j]
  have hcard : roots.card = r + 1 := by
    rw [Finset.card_insert_of_notMem h1_not, Finset.card_image_of_injective _ hsc_inj,
        Finset.card_univ, Fintype.card_fin]
  have hle := sparse_poly_pos_roots_le (r + 1) α hα c' hc'_nz roots
    (fun x hx => by
      simp only [roots, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hx
      rcases hx with rfl | ⟨j, rfl⟩
      · exact one_pos
      · linarith [hsc_gt1 j])
    (fun x hx => by
      rw [Fin.sum_univ_succ]
      simp only [c', α, Fin.cases_zero, Fin.cases_succ, pow_zero, mul_one]
      simp only [roots, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hx
      rcases hx with rfl | ⟨j, rfl⟩
      · simp
      · have hj := congr_fun hc_mul j
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
          Pi.zero_apply] at hj
        have hre : -(∑ i : Fin r, c i) + ∑ i : Fin r, c i * (sc j) ^ (idx i) =
            ∑ i : Fin r, ((sc j) ^ (idx i) - 1) * c i := by
          rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro i _
          ring
        rw [hre, hj])
  omega

end OddZetaCount
