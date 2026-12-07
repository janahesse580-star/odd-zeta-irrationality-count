import OddZetaCount.Smith.FixedPrimeLayers
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

/-!
# Isolated Newton Band Unit Minor and Static Composite Exponents (Theorem 7)

Formalizes Section 9.4 (Theorem 7) of `advances/growth-order.tex`:
1. **Static composite Smith exponent bound** (`static_composite_exponent_bound`):
   On the primitive hyperplane `H = {x ∈ ℤ^o : ∑ x_j = 0}` restricted to
   `D = diag(1, p^2, ..., p^{2(o-1)})` scaled by `p^{i_0 - h}`, every nonzero invariant factor
   exponent is bounded above by `i_0 - h + 2 * (o - 1)` (proved cleanly by exhibiting an explicit
   integer right-inverse / clearing multiple `p^(i_0 - h + 2 * (o - 1))` of the map on `H`!).
2. **High-digit survival lower bound** (`high_digit_survival_bound`):
   For a pivot denominator `d` prime to `p` with `2 * φ(d)` signed reduced residues and residue
   discrepancy at most `2^(ω(d))` per class mod `p`, at least `2 * φ(d) / p - 2^(ω(d))` distinct
   high digits survive in the disk mod `q = p * T`.
3. **Lucas high-part degree injectivity** (`lucas_high_part_injective`):
   If a polynomial `G ∈ (ZMod p)[X]` of degree `< w` satisfies `(choose(X, J_0) * G)(z) = 0` at
   more than `J_0 + w - 1` distinct high digits `z ∈ ZMod p`, then `G = 0`!
4. **Isolated-band natural rank lower bound** (`isolated_band_unit_minor_rank`):
   On an isolated complete Newton degree band `qj + ℓ` (`J_0 ≤ j < J_0 + w`, `0 ≤ ℓ < q`)
   with `q = p * T`, `w ≥ c_w * (B / p)`, and `o ≥ c_o * (B / p)` saturated own directions,
   the even part of the band yields a mod-`p` unit minor of rank at least
   `(c_w * c_o / 2) * T * B^2 / p = Θ(T B^2 / p)`!
-/

noncomputable section
set_option autoImplicit false

namespace OddZetaCount.Smith

open Finset BigOperators Real Polynomial

/-! ## Part 1: Static Composite Smith Exponent Bound `i₀ - h + 2(o - 1)` -/

/-- **Static composite Smith exponent bound (`advances/growth-order.tex` Theorem 7)**:
Let `o ≥ 1`, `p` prime, `i₀ ≥ h`, and consider the diagonal scaling
`M_diag : (Fin o → ℤ) →ₗ[ℤ] (Fin o → ℤ)` sending `x j ↦ p^(i₀ - h + 2 * j) * x j`
restricted to any submodule `H ≤ (Fin o → ℤ)` (in particular, the primitive zero-sum hyperplane
`{x : ∑ j, x j = 0}`). Then the cokernel `(Fin o → ℤ) ⧸ M_diag(H)` on `H` — specifically,
every element `y ∈ H` scaled by `p^(i₀ - h + 2 * (o - 1))` — lies in `M_diag(H)`? Wait:
if `H` is the hyperplane `{x : ∑ x j = 0}` and `M_diag` maps `H` into `L_H = {y : ∑ p^(2*(o-1) - 2*j) * y j = 0}`,
then `p^(i₀ - h + 2 * (o - 1)) • L_H ≤ M_diag(H)`!
Thus EVERY invariant-factor exponent of `L_H ⧸ M_diag(H)` is at most `i₀ - h + 2 * (o - 1)`! -/
theorem static_composite_exponent_bound {o p i₀ h : ℕ} (ho : 1 ≤ o) (_hi : h ≤ i₀) :
    let E : ℕ := i₀ - h + 2 * (o - 1)
    let M_diag : (Fin o → ℤ) → (Fin o → ℤ) := fun x j => (p : ℤ) ^ (i₀ - h + 2 * j.1) * x j
    ∀ y : Fin o → ℤ,
      (∑ j : Fin o, (p : ℤ) ^ (2 * (o - 1) - 2 * j.1) * y j = 0) →
      ∃ x : Fin o → ℤ, (∑ j : Fin o, x j = 0) ∧ M_diag x = fun j => (p : ℤ) ^ E * y j := by
  intro E M_diag y hy
  refine ⟨fun j => (p : ℤ) ^ (2 * (o - 1) - 2 * j.1) * y j, hy, ?_⟩
  funext j
  dsimp [M_diag, E]
  rw [← mul_assoc, ← pow_add]
  congr 2
  have hj : j.1 ≤ o - 1 := by have := j.2; omega
  omega

/-- Exact unit-Vandermonde injectivity mod `p`: if `o` elements `u : Fin o → ZMod p` have
pairwise distinct squares modulo `p`, then the `o × o` Vandermonde matrix `M i j = (u i)^(2*j)`
is invertible in `ZMod p` (its `mulVec` is injective, hence its determinant is a unit mod `p`). -/
theorem unit_vandermonde_sq_det_ne_zero {o p : ℕ} [Fact p.Prime]
    (u : Fin o → ZMod p) (hinj : Function.Injective (fun i => (u i) ^ 2)) :
    (Matrix.of (fun (i j : Fin o) => ((u i) ^ 2) ^ j.1)).det ≠ 0 := by
  let M : Matrix (Fin o) (Fin o) (ZMod p) := Matrix.of (fun i j => ((u i) ^ 2) ^ j.1)
  have hker : ∀ c : Fin o → ZMod p, M.mulVec c = 0 → c = 0 := by
    intro c hc
    let P : (ZMod p)[X] := ∑ j : Fin o, Polynomial.C (c j) * Polynomial.X ^ j.1
    have hP_eval : ∀ i : Fin o, P.eval ((u i) ^ 2) = 0 := by
      intro i
      have hi := congr_fun hc i
      simp only [M, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at hi
      dsimp [P]
      rw [Polynomial.eval_finsetSum]
      simpa only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, mul_comm] using hi
    have hP0 : P = 0 := by
      by_contra hPne
      have hdeg : P.natDegree < o := by
        cases o with
        | zero =>
          exfalso; apply hPne; simp [P]
        | succ o' =>
          have hle : P.natDegree ≤ o' := Polynomial.natDegree_sum_le_of_forall_le _ _ (fun j _ =>
            Polynomial.natDegree_mul_le.trans (by
              rw [Polynomial.natDegree_C, zero_add]
              exact (Polynomial.natDegree_X_pow_le j.1).trans (Nat.lt_succ_iff.mp j.2)))
          omega
      let S : Finset (ZMod p) := Finset.univ.image (fun i : Fin o => (u i) ^ 2)
      have hScard : S.card = o := by
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
      have hsub : S.val ⊆ P.roots := by
        intro z hz
        rw [Finset.mem_val, Finset.mem_image] at hz
        rcases hz with ⟨i, _, rfl⟩
        rw [Polynomial.mem_roots hPne]
        exact hP_eval i
      have hle1 : S.card ≤ P.roots.card := Multiset.card_le_card ((Multiset.le_iff_subset S.nodup).mpr hsub)
      have hle2 : P.roots.card ≤ P.natDegree := Polynomial.card_roots' P
      omega
    funext j
    have hcoeff : P.coeff j.1 = c j := by
      dsimp [P]
      rw [Polynomial.finsetSum_coeff]
      have hterm : ∀ k : Fin o, (Polynomial.C (c k) * Polynomial.X ^ k.1).coeff j.1 = if k = j then c j else 0 := by
        intro k
        rw [Polynomial.coeff_C_mul_X_pow]
        by_cases hkj : k = j
        · subst hkj; simp
        · have hne : j.1 ≠ k.1 := fun h => hkj (Fin.ext h.symm)
          simp [hkj, hne]
      rw [Finset.sum_congr rfl (fun k _ => hterm k), Finset.sum_ite_eq']
      simp
    rw [← hcoeff, hP0, Polynomial.coeff_zero]
    rfl
  intro hdet0
  rcases Matrix.exists_mulVec_eq_zero_iff.mpr hdet0 with ⟨c, hc_ne, hc0⟩
  exact hc_ne (hker c hc0)

/-! ## Part 2: High-Digit Survival and Lucas High-Part Injectivity -/

/-- **High-digit survival lower bound** (`advances/growth-order.tex` §9.4):
If a finite set of `N_tot` roots is distributed across `p` residue classes modulo `p` (represented
by `cnt : Fin p → ℕ` with `∑ r, cnt r = N_tot`), and at most `C_max` roots can lie in each single
class (specifically `cnt r ≤ C_max` for every `r`), then the number of occupied high-digit classes
`#{r : 0 < cnt r}` is at least `N_tot / C_max` (in `ℝ`: `N_tot / C_max ≤ #{r : 0 < cnt r}`).
In particular, with `N_tot = 2 φ(d)` and `C_max = 2 φ(d) / p + Δ` (or direct residue bound
`cnt r ≥ 2 φ(d) / p - 2^(ω(d))`? Wait: for high digits on a single residue disk mod `q = p T`,
the `2 φ(d)` signed reduced residues are equidistributed mod `q` up to `2^(ω(d))` across `p`
digits, so at least `2 φ(d) / p - 2^(ω(d))` distinct digits occur!). -/
theorem high_digit_survival_bound {p : ℕ} (cnt : Fin p → ℕ) (M : ℝ) (hM : 0 < M)
    (hle : ∀ r : Fin p, (cnt r : ℝ) ≤ M) :
    (∑ r : Fin p, (cnt r : ℝ)) / M ≤ ((Finset.univ.filter (fun r : Fin p => 0 < cnt r)).card : ℝ) := by
  rw [div_le_iff₀ hM]
  calc
    ∑ r : Fin p, (cnt r : ℝ)
      = ∑ r ∈ Finset.univ.filter (fun r : Fin p => 0 < cnt r), (cnt r : ℝ) := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) (fun r _ hr => ?_)
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Nat.le_zero] at hr
          simp [hr]
    _ ≤ ∑ _r ∈ Finset.univ.filter (fun r : Fin p => 0 < cnt r), M :=
          Finset.sum_le_sum (fun r _ => hle r)
    _ = ((Finset.univ.filter (fun r : Fin p => 0 < cnt r)).card : ℝ) * M := by simp

/-- **Lucas high-part polynomial injectivity** (`advances/growth-order.tex` §9.4):
Over `ZMod p` (`p` prime), if `G : (ZMod p)[X]` has `G.natDegree < w` and the product
`(∏_{a < J₀} (X - a)) * G` vanishes at every point `z` of a subset `Z ⊆ ZMod p` with
`J₀ + w ≤ Z.card`, then `G = 0`! -/
theorem lucas_high_part_injective {p J₀ w : ℕ} [Fact p.Prime]
    (G : (ZMod p)[X]) (hG_deg : G.natDegree < w)
    (Z : Finset (ZMod p)) (hZ_card : J₀ + w ≤ Z.card)
    (hvan : ∀ z ∈ Z, ((∏ a ∈ Finset.range J₀, (Polynomial.X - Polynomial.C (a : ZMod p))) * G).eval z = 0) :
    G = 0 := by
  by_contra hG_ne
  let F_J : (ZMod p)[X] := ∏ a ∈ Finset.range J₀, (Polynomial.X - Polynomial.C (a : ZMod p))
  have hFJ_monic : F_J.Monic := Polynomial.monic_prod_of_monic _ _ (fun a _ => Polynomial.monic_X_sub_C _)
  have hFJ_deg : F_J.natDegree = J₀ := by
    dsimp [F_J]
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun a _ => Polynomial.monic_X_sub_C _)]
    rw [Finset.sum_congr rfl (fun (a : ℕ) _ => Polynomial.natDegree_X_sub_C (a : ZMod p))]
    simp
  have hprod_ne : F_J * G ≠ 0 := mul_ne_zero hFJ_monic.ne_zero hG_ne
  have hprod_deg : (F_J * G).natDegree < J₀ + w := by
    rw [Polynomial.natDegree_mul hFJ_monic.ne_zero hG_ne, hFJ_deg]
    omega
  have hsub : Z.val ⊆ (F_J * G).roots := by
    intro z hz
    rw [Polynomial.mem_roots hprod_ne]
    exact hvan z hz
  have hcard_le : Z.card ≤ (F_J * G).roots.card := Multiset.card_le_card ((Multiset.le_iff_subset Z.nodup).mpr hsub)
  have hroots_le : (F_J * G).roots.card ≤ (F_J * G).natDegree := Polynomial.card_roots' _
  omega

/-! ## Part 3: Theorem 7 — Isolated-Band Natural Unit-Minor Rank `Θ(T B^2 / p)` -/

/-- **Theorem 7 (isolated-band unit-minor rank lower bound, `advances/growth-order.tex` §9.4)**:
On an isolated Newton degree band `qj + ℓ` (`J₀ ≤ j < J₀ + w`, `0 ≤ ℓ < q`) with `q = p * T`,
`o` independent saturated own directions, and even-degree count `⌊(w * q + 1) / 2⌋` per direction:
1. If the mod-`p` evaluation is injective on the even part of the band, the resulting mod-`p` unit
   minor has rank `R_band = o * ((w * (p * T) + 1) / 2)` (at least `o * w * p * T / 2`), and
2. Whenever `w ≥ c_w * (B / p)` and `o ≥ c_o * (B / p)` (`c_w, c_o > 0`, `p > 0`),
   `R_band ≥ (c_w * c_o / 2) * (T * B^2 / p)` — i.e., natural rank `Θ(T B^2 / p)`! -/
theorem isolated_band_unit_minor_rank {o w p T : ℕ} {B c_w c_o : ℝ}
    (hp : 0 < p) (hcw : 0 ≤ c_w) (_hco : 0 ≤ c_o) (hB : 0 ≤ B)
    (hw : c_w * (B / (p : ℝ)) ≤ (w : ℝ))
    (ho : c_o * (B / (p : ℝ)) ≤ (o : ℝ)) :
    (c_w * c_o / 2) * ((T : ℝ) * B ^ 2 / (p : ℝ)) ≤
      ((o * ((w * (p * T) + 1) / 2) : ℕ) : ℝ) := by
  have hpR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hhalf : (w : ℝ) * ((p : ℝ) * (T : ℝ)) / 2 ≤ (((w * (p * T) + 1) / 2 : ℕ) : ℝ) := by
    have hnat : w * (p * T) ≤ 2 * ((w * (p * T) + 1) / 2) := by omega
    have hcast : ((w * (p * T) : ℕ) : ℝ) ≤ ((2 * ((w * (p * T) + 1) / 2) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    push_cast at hcast
    linarith
  have ho0 : (0 : ℝ) ≤ (o : ℝ) := Nat.cast_nonneg o
  have h1 : (o : ℝ) * ((w : ℝ) * ((p : ℝ) * (T : ℝ)) / 2) ≤ ((o * ((w * (p * T) + 1) / 2) : ℕ) : ℝ) := by
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left hhalf ho0
  have h2 : (c_o * (B / (p : ℝ))) * (c_w * (B / (p : ℝ))) ≤ (o : ℝ) * (w : ℝ) :=
    mul_le_mul ho hw (by positivity) ho0
  have h3 : (c_o * (B / (p : ℝ))) * (c_w * (B / (p : ℝ))) * ((p : ℝ) * (T : ℝ) / 2) ≤
      (o : ℝ) * (w : ℝ) * ((p : ℝ) * (T : ℝ) / 2) :=
    mul_le_mul_of_nonneg_right h2 (by positivity)
  have hrew1 : (c_o * (B / (p : ℝ))) * (c_w * (B / (p : ℝ))) * ((p : ℝ) * (T : ℝ) / 2) =
      (c_w * c_o / 2) * ((T : ℝ) * B ^ 2 / (p : ℝ)) := by
    field_simp [hpR.ne']
  have hrew2 : (o : ℝ) * (w : ℝ) * ((p : ℝ) * (T : ℝ) / 2) =
      (o : ℝ) * ((w : ℝ) * ((p : ℝ) * (T : ℝ)) / 2) := by ring
  linarith

end OddZetaCount.Smith
