import OddZetaCount.ClosedIntegral
import OddZetaCount.BinomialKernel
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic

/-!
# Prescribed-Pole Rational Chebyshev Functions and Fixed-Span Sliding Windows
(`advances/paper.tex` Section 3.2)

Establishes the exact analytic-algebraic properties of the Blaschke rational Chebyshev basis
and fixed-span sliding factorial windows:
1. Joukowsky coordinate `yOfZ z = (2 + z + z⁻¹) / 4`, unit-circle parametrization of `[0, 1]`,
   and the exact denominator factorization
   `1 - a * yOfZ z = (z - r) * (1 - r * z) / (z * (1 + r)^2)` where `u = √(1 - a)`, `r = (1 - u)/(1 + u)`.
2. Blaschke product `blaschkeB r i z = ∏_{l < i} (z - r l) / (1 - r l * z)`, unit modulus on `‖z‖ = 1`,
   inversion `blaschkeB r i z⁻¹ = (blaschkeB r i z)⁻¹`, and `ratChebC r i z = (B + B⁻¹)/2 - (-1)^i`.
3. Uniform bound `‖ratChebC r i z‖ ≤ 2` on the unit circle (`y ∈ [0, 1]`), vanishing at `y = 0` (`z = -1`),
   and exact diagonal coefficient identity
   `(1/2) * (B_i(z)⁻¹ * ∏_{l < i} (1 - a_l y)) / y^i |_{z = r_m} = (1/2) * ∏_{l < i} (u_m + u_l)^2`
   (holding even for repeated poles).
4. Fixed-span sliding factorial windows `slidingWindowKernel n s j a t` and their exact pole-span
   factorization.
-/

noncomputable section
set_option autoImplicit false

namespace OddZetaCount

open Finset BigOperators Complex Real Polynomial

/-! ## Part 1: Joukowsky map and Blaschke denominator factorization -/

/-- Joukowsky map `y(z) = (2 + z + z⁻¹) / 4` on `ℂ`. -/
def yOfZ (z : ℂ) : ℂ := (2 + z + z⁻¹) / 4

/-- Semicircle parameter `u(a) = √(1 - a)`. -/
def poleU (a : ℝ) : ℝ := Real.sqrt (1 - a)

/-- Blaschke root parameter `r(a) = (1 - √(1 - a)) / (1 + √(1 - a))`. -/
def poleR (a : ℝ) : ℝ := (1 - poleU a) / (1 + poleU a)

lemma poleU_pos {a : ℝ} (ha1 : a < 1) : 0 < poleU a :=
  Real.sqrt_pos.mpr (by linarith)

lemma poleU_lt_one {a : ℝ} (ha0 : 0 < a) : poleU a < 1 := by
  unfold poleU
  rw [Real.sqrt_lt' zero_lt_one]
  linarith

lemma poleU_sq {a : ℝ} (ha1 : a ≤ 1) : (poleU a) ^ 2 = 1 - a :=
  Real.sq_sqrt (by linarith)

lemma poleR_pos {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) : 0 < poleR a := by
  unfold poleR
  have hu0 := poleU_pos ha1
  have hu1 := poleU_lt_one ha0
  exact div_pos (by linarith) (by linarith)

lemma poleR_lt_one {a : ℝ} (ha1 : a < 1) : poleR a < 1 := by
  unfold poleR
  have hu0 := poleU_pos ha1
  rw [div_lt_one (by linarith)]
  linarith

lemma one_add_poleR {a : ℝ} (ha1 : a < 1) :
    1 + poleR a = 2 / (1 + poleU a) := by
  unfold poleR
  have hu0 : 1 + poleU a ≠ 0 := by linarith [poleU_pos ha1]
  field_simp; ring

lemma yOfZ_inv (z : ℂ) : yOfZ z⁻¹ = yOfZ z := by
  unfold yOfZ; rw [inv_inv]; ring

lemma yOfZ_neg_one : yOfZ (-1) = 0 := by
  unfold yOfZ; norm_num

/-- Every `y ∈ [0, 1]` is `yOfZ z` for a point `z` on the unit circle `‖z‖ = 1`. -/
lemma exists_unitCircle_yOfZ {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ yOfZ z = (y : ℂ) := by
  let θ : ℝ := Real.arccos (2 * y - 1)
  refine ⟨Complex.exp ((θ : ℂ) * Complex.I), Complex.norm_exp_ofReal_mul_I θ, ?_⟩
  unfold yOfZ
  have hinv : (Complex.exp ((θ : ℂ) * Complex.I))⁻¹ = Complex.exp (-((θ : ℂ) * Complex.I)) :=
    (Complex.exp_neg _).symm
  rw [hinv]
  have hcos : Complex.exp ((θ : ℂ) * Complex.I) + Complex.exp (-((θ : ℂ) * Complex.I)) =
      2 * Complex.cos (θ : ℂ) := by
    rw [Complex.cos]; field_simp
  have hadd : (2 : ℂ) + Complex.exp ((θ : ℂ) * Complex.I) + Complex.exp (-((θ : ℂ) * Complex.I)) =
      2 + (Complex.exp ((θ : ℂ) * Complex.I) + Complex.exp (-((θ : ℂ) * Complex.I))) := by ring
  rw [hadd, hcos, ← Complex.ofReal_cos, Real.cos_arccos (by linarith) (by linarith)]
  push_cast; ring

/-- Exact Blaschke denominator identity (`advances/paper.tex` Section 3.2):
`1 - a * yOfZ z = (z - r) * (1 - r * z) / (z * (1 + r)^2)`. -/
theorem one_sub_mul_yOfZ {a : ℝ} (ha1 : a < 1) {z : ℂ} (hz : z ≠ 0) :
    1 - (a : ℂ) * yOfZ z =
      (z - (poleR a : ℂ)) * (1 - (poleR a : ℂ) * z) / (z * (1 + (poleR a : ℂ)) ^ 2) := by
  have hu0 : (1 : ℝ) + poleU a ≠ 0 := by linarith [poleU_pos ha1]
  have h1r : (1 : ℝ) + poleR a ≠ 0 := by
    rw [one_add_poleR ha1]; exact div_ne_zero two_ne_zero hu0
  have h1rC : (1 : ℂ) + (poleR a : ℂ) ≠ 0 := by exact_mod_cast h1r
  have huC : (1 : ℂ) + (poleU a : ℂ) ≠ 0 := by exact_mod_cast hu0
  have ha_eq : (a : ℂ) = 1 - (poleU a : ℂ) ^ 2 := by
    have h := poleU_sq ha1.le
    have hC : ((poleU a : ℝ) : ℂ) ^ 2 = ((1 - a : ℝ) : ℂ) := by exact_mod_cast h
    push_cast at hC
    linear_combination hC
  have hr_eq : (poleR a : ℂ) = (1 - (poleU a : ℂ)) / (1 + (poleU a : ℂ)) := by
    unfold poleR; push_cast; rfl
  unfold yOfZ
  rw [ha_eq, hr_eq]
  field_simp [hz, huC]
  ring

/-! ## Part 2: Blaschke products and prescribed-pole rational Chebyshev functions -/

/-- Blaschke product `B_i(z) = ∏_{l < i} (z - r_l) / (1 - r_l z)`. -/
def blaschkeB (r : ℕ → ℝ) (i : ℕ) (z : ℂ) : ℂ :=
  ∏ l ∈ Finset.range i, (z - (r l : ℂ)) / (1 - (r l : ℂ) * z)

/-- Prescribed-pole rational Chebyshev function
`C_i(z) = (1/2) (B_i(z) + B_i(z)⁻¹) - (-1)^i`. -/
def ratChebC (r : ℕ → ℝ) (i : ℕ) (z : ℂ) : ℂ :=
  (blaschkeB r i z + (blaschkeB r i z)⁻¹) / 2 - (-1 : ℂ) ^ i

lemma blaschkeB_inv (r : ℕ → ℝ) (i : ℕ) {z : ℂ} (hz : z ≠ 0) :
    blaschkeB r i z⁻¹ = (blaschkeB r i z)⁻¹ := by
  unfold blaschkeB
  rw [← Finset.prod_inv_distrib]
  apply Finset.prod_congr rfl
  intro l _
  rw [inv_div]
  have h1 : z⁻¹ - (r l : ℂ) = (1 - (r l : ℂ) * z) / z := by field_simp
  have h2 : 1 - (r l : ℂ) * z⁻¹ = (z - (r l : ℂ)) / z := by field_simp
  rw [h1, h2, div_div_div_cancel_right₀ hz]

lemma ratChebC_inv (r : ℕ → ℝ) (i : ℕ) {z : ℂ} (hz : z ≠ 0) :
    ratChebC r i z⁻¹ = ratChebC r i z := by
  unfold ratChebC
  rw [blaschkeB_inv r i hz, inv_inv, add_comm]

lemma blaschkeB_neg_one (r : ℕ → ℝ) (i : ℕ) (hr : ∀ l < i, r l ≠ -1) :
    blaschkeB r i (-1) = (-1 : ℂ) ^ i := by
  unfold blaschkeB
  have hterm : ∀ l ∈ Finset.range i, ((-1 : ℂ) - (r l : ℂ)) / (1 - (r l : ℂ) * (-1)) = -1 := by
    intro l hl
    have hne : (1 : ℂ) + (r l : ℂ) ≠ 0 := by
      have h1 : (1 : ℝ) + r l ≠ 0 := by intro h0; exact hr l (Finset.mem_range.mp hl) (by linarith)
      exact_mod_cast h1
    have hden : (1 : ℂ) - (r l : ℂ) * (-1) = 1 + (r l : ℂ) := by ring
    rw [hden, div_eq_iff hne]; ring
  rw [Finset.prod_congr rfl hterm, Finset.prod_const, Finset.card_range]

/-- Vanishing at `y = 0` (`z = -1`): `C_i(-1) = 0`. -/
theorem ratChebC_neg_one (r : ℕ → ℝ) (i : ℕ) (hr : ∀ l < i, r l ≠ -1) :
    ratChebC r i (-1) = 0 := by
  unfold ratChebC
  rw [blaschkeB_neg_one r i hr]
  have hinv : ((-1 : ℂ) ^ i)⁻¹ = (-1 : ℂ) ^ i := by
    apply inv_eq_of_mul_eq_one_right
    rw [← mul_pow]; norm_num
  rw [hinv]
  ring

/-- Unit modulus of a single Blaschke factor on the unit circle `‖z‖ = 1` for real `|r| < 1`. -/
lemma norm_blaschke_factor {r : ℝ} (hr : |r| < 1) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖(z - (r : ℂ)) / (1 - (r : ℂ) * z)‖ = 1 := by
  have hz_ne : z ≠ 0 := by intro h0; rw [h0, norm_zero] at hz; norm_num at hz
  have hnum_ne : z - (r : ℂ) ≠ 0 := by
    intro h0
    have hz_eq : z = (r : ℂ) := sub_eq_zero.mp h0
    rw [hz_eq, Complex.norm_real, Real.norm_eq_abs] at hz
    linarith
  have hstar : z * starRingEnd ℂ z = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]; norm_num
  have hden_eq : 1 - (r : ℂ) * z = z * (starRingEnd ℂ (z - (r : ℂ))) := by
    rw [map_sub, Complex.conj_ofReal, mul_sub, hstar]; ring
  rw [hden_eq, norm_div, norm_mul, hz, one_mul, Complex.norm_conj, div_self (norm_ne_zero_iff.mpr hnum_ne)]

/-- Unit modulus of `blaschkeB` on `‖z‖ = 1`. -/
theorem norm_blaschkeB_eq_one {r : ℕ → ℝ} {i : ℕ} (hr : ∀ l < i, |r l| < 1) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖blaschkeB r i z‖ = 1 := by
  unfold blaschkeB
  rw [norm_prod]
  have h1 : ∀ l ∈ Finset.range i, ‖(z - (r l : ℂ)) / (1 - (r l : ℂ) * z)‖ = 1 :=
    fun l hl => norm_blaschke_factor (hr l (Finset.mem_range.mp hl)) hz
  rw [Finset.prod_congr rfl h1, Finset.prod_const_one]

/-- Uniform sup-norm bound (`advances/paper.tex` Section 3.2):
`‖ratChebC r i z‖ ≤ 2` on the unit circle `‖z‖ = 1` (corresponding to `y ∈ [0, 1]`). -/
theorem norm_ratChebC_le_two {r : ℕ → ℝ} {i : ℕ} (hr : ∀ l < i, |r l| < 1) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖ratChebC r i z‖ ≤ 2 := by
  unfold ratChebC
  have hB := norm_blaschkeB_eq_one hr hz
  have hBinv : ‖(blaschkeB r i z)⁻¹‖ = 1 := by rw [norm_inv, hB, inv_one]
  calc
    ‖(blaschkeB r i z + (blaschkeB r i z)⁻¹) / 2 - (-1 : ℂ) ^ i‖
      ≤ ‖(blaschkeB r i z + (blaschkeB r i z)⁻¹) / 2‖ + ‖(-1 : ℂ) ^ i‖ := norm_sub_le _ _
    _ ≤ (‖blaschkeB r i z‖ + ‖(blaschkeB r i z)⁻¹‖) / 2 + 1 := by
        rw [norm_div, Complex.norm_ofNat, norm_pow, norm_neg, norm_one, one_pow]
        gcongr
        exact norm_add_le _ _
    _ = 2 := by rw [hB, hBinv]; norm_num

/-! ## Part 3: Exact Diagonal Coefficient Identity (Including Repeated Poles) -/

/-- Single-factor identity at `z = poleR a_m`:
`((1 - r_l * r_m)^2 / (r_m * (1 + r_l)^2)) * a_m = (u_m + u_l)^2`! -/
lemma blaschke_diag_factor {a_l a_m : ℝ} (hl1 : a_l < 1) (hm0 : 0 < a_m) (hm1 : a_m < 1) :
    (1 - poleR a_l * poleR a_m) ^ 2 / (poleR a_m * (1 + poleR a_l) ^ 2) * a_m =
      (poleU a_m + poleU a_l) ^ 2 := by
  have hul : 0 < poleU a_l := poleU_pos hl1
  have hum : 0 < poleU a_m := poleU_pos hm1
  have hum1 : poleU a_m < 1 := poleU_lt_one hm0
  have hrm : 0 < poleR a_m := poleR_pos hm0 hm1
  have h1rl : 0 < 1 + poleR a_l := by rw [one_add_poleR hl1]; positivity
  have h1ul : (1 : ℝ) + poleU a_l ≠ 0 := by linarith
  have h1um : (1 : ℝ) + poleU a_m ≠ 0 := by linarith
  have h1mum : (1 : ℝ) - poleU a_m ≠ 0 := by linarith
  have ham_eq : a_m = 1 - (poleU a_m) ^ 2 := by linarith [poleU_sq hm1.le]
  unfold poleR
  conv_lhs => rhs; rw [ham_eq]
  field_simp [h1ul, h1um, h1mum]
  ring

/-- Exact diagonal coefficient of `C_i` at the newest pole `y = 1 / a_m` (`z = poleR a_m`):
for any `z ≠ 0` off the poles,
`(1/2) * (B_i(z)⁻¹ * ∏_{l < i} (1 - a_l * yOfZ z)) = (1/2) * ∏_{l < i} ((1 - r_l z)^2 / (z (1 + r_l)^2))`,
and evaluating the canceled rational expression at `z = poleR a_m` (where `y = 1 / a_m`) gives
`(1/2) * ∏_{l < i} (u_m + u_l)^2 / (1 / a_m)^i`, i.e., diagonal coefficient
`(1/2) * ∏_{l < i} (u_m + u_l)^2`! -/
theorem blaschke_inv_mul_denom_eq (a : ℕ → ℝ) (i : ℕ) (ha1 : ∀ l < i, a l < 1)
    {z : ℂ} (hz : z ≠ 0) (hzr : ∀ l < i, z ≠ (poleR (a l) : ℂ)) :
    (blaschkeB (fun l => poleR (a l)) i z)⁻¹ * ∏ l ∈ Finset.range i, (1 - (a l : ℂ) * yOfZ z) =
      ∏ l ∈ Finset.range i, ((1 - (poleR (a l) : ℂ) * z) ^ 2 / (z * (1 + (poleR (a l) : ℂ)) ^ 2)) := by
  unfold blaschkeB
  rw [← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro l hl
  have hl_lt : l < i := Finset.mem_range.mp hl
  rw [inv_div, one_sub_mul_yOfZ (ha1 l hl_lt) hz]
  have h1 : z - (poleR (a l) : ℂ) ≠ 0 := sub_ne_zero.mpr (hzr l hl_lt)
  have h2 : (1 : ℂ) + (poleR (a l) : ℂ) ≠ 0 := by
    have hu : 0 < poleU (a l) := poleU_pos (ha1 l hl_lt)
    have : 0 < 1 + poleR (a l) := by rw [one_add_poleR (ha1 l hl_lt)]; positivity
    exact_mod_cast this.ne'
  field_simp [h1, h2, hz]

/-- Exact value of the canceled diagonal expression at `z = poleR (a m)` (holding even for
repeated poles `a l = a m`!):
`(1/2) * (∏_{l < i} ((1 - r_l r_m)^2 / (r_m (1 + r_l)^2))) * (a m)^i = (1/2) * ∏_{l < i} (u_m + u_l)^2`. -/
theorem ratCheb_diagonal_coeff (a : ℕ → ℝ) (i m : ℕ)
    (ha1 : ∀ l < i, a l < 1) (hm0 : 0 < a m) (hm1 : a m < 1) :
    (1 / 2 : ℝ) *
      (∏ l ∈ Finset.range i, ((1 - poleR (a l) * poleR (a m)) ^ 2 /
        (poleR (a m) * (1 + poleR (a l)) ^ 2))) * (a m) ^ i =
    (1 / 2 : ℝ) * ∏ l ∈ Finset.range i, (poleU (a m) + poleU (a l)) ^ 2 := by
  rw [mul_assoc]
  congr 1
  have hapow : (a m) ^ i = ∏ _l ∈ Finset.range i, a m := by simp
  rw [hapow, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro l hl
  exact blaschke_diag_factor (ha1 l (Finset.mem_range.mp hl)) hm0 hm1

/-! ## Part 4: Fixed-span sliding factorial windows (`advances/paper.tex` Section 3.2) -/

/-- Positive-side fixed-span sliding factorial window kernel (`1 ≤ a ≤ s`, `j ≥ 1`):
`U_{n+1}(t + j - 1)^s * (t + j - 1)^(a - 1) * (t + n + j)^(s - a)`,
with fixed factorial span `n + 1` (poles at `-n - j, ..., 1 - j`). -/
def slidingWindowKernel (n s j a : ℕ) (t : ℝ) : ℝ :=
  commonKernel (n + 1) s (t + (j : ℝ) - 1) *
    (t + (j : ℝ) - 1) ^ (a - 1) * (t + (n : ℝ) + (j : ℝ)) ^ (s - a)

/-- Exact positive-tail envelope identity for the sliding factorial window:
for `j ≥ 1`, `1 ≤ a ≤ s`, and `t > 0`,
`slidingWindowKernel n s j a t = (t + j - 1)^(a - 1 - s) * (t + n + j)^(s - a) * (envelopeK (n + 1) (t + j - 1))^(-s)`. -/
theorem slidingWindowKernel_eq_envelopeK {n s j a : ℕ} (hj : 1 ≤ j) (ha1 : 1 ≤ a) (has : a ≤ s)
    {t : ℝ} (ht : 0 < t) :
    slidingWindowKernel n s j a t =
      ((t + (j : ℝ) - 1) ^ (s - (a - 1)))⁻¹ * (t + (n : ℝ) + (j : ℝ)) ^ (s - a) *
        (envelopeK (n + 1) (t + (j : ℝ) - 1) ^ s)⁻¹ := by
  unfold slidingWindowKernel
  have hshift_pos : 0 < t + (j : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    linarith
  rw [commonKernel_eq_inv_envelopeK (n + 1) s hshift_pos]
  have hpow : ((t + (j : ℝ) - 1) ^ s)⁻¹ * (t + (j : ℝ) - 1) ^ (a - 1) =
      ((t + (j : ℝ) - 1) ^ (s - (a - 1)))⁻¹ := by
    have hs_eq : s = (s - (a - 1)) + (a - 1) := by omega
    conv_lhs => rw [hs_eq]
    rw [pow_add, mul_inv]
    have hne : (t + (j : ℝ) - 1) ^ (a - 1) ≠ 0 := pow_ne_zero _ hshift_pos.ne'
    rw [mul_assoc, inv_mul_cancel₀ hne, mul_one]
  calc
    ((t + (j : ℝ) - 1) ^ s)⁻¹ * (envelopeK (n + 1) (t + (j : ℝ) - 1) ^ s)⁻¹ *
        (t + (j : ℝ) - 1) ^ (a - 1) * (t + (n : ℝ) + (j : ℝ)) ^ (s - a)
      = (((t + (j : ℝ) - 1) ^ s)⁻¹ * (t + (j : ℝ) - 1) ^ (a - 1)) *
          (t + (n : ℝ) + (j : ℝ)) ^ (s - a) * (envelopeK (n + 1) (t + (j : ℝ) - 1) ^ s)⁻¹ := by ring
    _ = _ := by rw [hpow]

end OddZetaCount
