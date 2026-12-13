import OddZetaCount.KernelProbe
import OddZetaCount.SiegelBounds

/-!
# Coordinate estimates after a real change of probe rows

Expand in the binomial-block basis *before* estimating. The real vector
is normalized after multiplication by the integer kernel rows. Thus the
bound is independent of the height of any individual row.
-/

noncomputable section
set_option autoImplicit false
namespace OddZetaCount.FixedSpan
open Polynomial

variable {n s H L a D h u m : ℕ} {θ : ℚ}

theorem summable_evenWindow (hn : Even n) (hn0 : 0 < n) (hs : 2 ≤ s)
    (hd : 2*h + 2 ≤ (n+1)*s) (j : ℕ) (ha : a < s) (hθ : 0 < θ) (L : ℕ) :
    Summable (fun ν : ℕ => realWindowTerm n s j a (basisE n (2*h)) θ (ν+L)) := by
  let p := basisE n (2*h)
  have hθR : (0 : ℝ) < θ := by exact_mod_cast hθ
  let F (ν : ℕ) := orbitTerm (n+1) s (frontNum n s j a p) ((ν : ℝ) + θ)
  let G (ν : ℕ) := orbitTerm (n+1) s (backNum n s j a p) ((ν : ℝ) + θ)
  let G' (ν : ℕ) := orbitTerm (n+1) s (backNum n s j a p) ((ν : ℝ) + θ - (↑(j+1) : ℝ))
  have hp : p.natDegree ≤ 2*h := basisE_degree_le hn0 _
  have hF : Summable F := (hasSum_orbit_partialFrac hs
    (Or.inr (frontNum_degree hp ha hd j)) hθR).summable
  have hG : Summable G := (hasSum_orbit_partialFrac hs
    (Or.inr (backNum_degree hp ha hd j)) hθR).summable
  have hG' : Summable G' := by
    refine (summable_nat_add_iff (j+1)).mp (hG.congr fun ν => ?_)
    unfold G' G
    congr 1
    push_cast
    ring
  refine (summable_nat_add_iff L).mpr ?_
  refine (((summable_nat_add_iff j).mpr hF).sub hG').congr fun ν => ?_
  unfold F G'
  rw [show ((ν+j : ℕ) : ℝ) + θ = (ν : ℝ) + θ + j by push_cast; ring,
    frontNum_kernel, backNum_kernel hn _ _ _ (basisE_even _ _)]
  simp only [realWindowTerm, gridPoint, p, mul_sub]

def basisTail (n s j a L h : ℕ) (θ : ℚ) : ℝ :=
  ∑' ν : ℕ, realWindowTerm n s j a (basisE n (2*h)) θ (ν+L)

def coordinateTail (B : Finset ℕ) (V : ℕ → Fin u → ℤ) (n s j a L : ℕ)
    (p : Fin u) (h : ℕ) : ℝ :=
  ∑ b ∈ B, ∑ θ ∈ fullOrbit b, (V b p : ℝ) * basisTail n s j a L h θ

theorem realWindowTail_coords (hn : Even n) (hn0 : 0 < n) (hs : 2 ≤ s)
    (hd : 2*D + 2 ≤ (n+1)*s) (j : ℕ) (ha : a < s)
    (B : Finset ℕ) (e : Fin (u*(D+1)) ≃ Fin u × Fin (D+1))
    (V : ℕ → Fin u → ℤ) (x : Fin (u*(D+1)) → ℤ) (L : ℕ) :
    realWindowTail B (rootPolynomial n e V x) n s j a L =
      ∑ q, (x q : ℝ) * coordinateTail B V n s j a L (e q).1 (e q).2.val := by
  have hpoint (b : ℕ) (θ : ℚ) (ν : ℕ) :
      realWindowTerm n s j a (rootPolynomial n e V x b) θ ν =
        ∑ q, (x q : ℝ) * ((V b (e q).1 : ℝ) *
          realWindowTerm n s j a (basisE n (2*(e q).2.val)) θ ν) := by
    unfold realWindowTerm rootPolynomial
    simp only [Polynomial.map_sum, eval_finsetSum, Polynomial.map_mul, Polynomial.map_C,
      eval_mul, eval_C, eq_ratCast, Rat.cast_mul, Rat.cast_intCast, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have horbit (b : ℕ) (θ : ℚ) (ht : θ ∈ fullOrbit b) :
      (∑' ν : ℕ, realWindowTerm n s j a (rootPolynomial n e V x b) θ (ν+L)) =
      ∑ q, (x q : ℝ) * ((V b (e q).1 : ℝ) * basisTail n s j a L (e q).2.val θ) := by
    unfold basisTail
    simp_rw [hpoint, ← tsum_mul_left]
    refine Summable.tsum_finsetSum (fun q _ => ?_)
    have hdq : 2*(e q).2.val + 2 ≤ (n+1)*s := by have := (e q).2.isLt; omega
    exact ((summable_evenWindow hn hn0 hs hdq j ha (fullOrbit_range ht).1 L).mul_left _).mul_left _
  unfold realWindowTail coordinateTail
  simp_rw [Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (horbit b)

lemma basis_kernel_bound (hn : 0 < n) (hs : 2 ≤ s)
    (hd : 2*h/n + 1 ≤ s) (hL : n ≤ L) (hθ : 0 < θ) (ν : ℕ) :
    |((basisE n (2*h)).map (algebraMap ℚ ℝ)).eval (gridPoint n θ (ν+L)) *
      commonKernel n s (((ν+L : ℕ) : ℝ) + θ)| ≤ 2 * (1 / ((ν : ℝ)+1)^2) := by
  let t := ((ν+L : ℕ) : ℝ) + θ
  have ht₀ : (0 : ℝ) < θ := by exact_mod_cast hθ
  have ht₁ : (n : ℝ) ≤ t := by
    unfold t
    push_cast
    linarith [show (n : ℝ) ≤ L by exact_mod_cast hL, Nat.cast_nonneg (α := ℝ) ν]
  have ht₂ : (ν : ℝ)+1 ≤ t := by
    unfold t
    push_cast
    linarith [show (1 : ℝ) ≤ L by exact_mod_cast (show 1 ≤ L by omega)]
  have ht : 0 < t := lt_of_lt_of_le (by positivity) ht₂
  have hx : |gridPoint n θ (ν+L)| ≤ t + (n : ℝ)/2 := by
    change |t+(n : ℝ)/2| ≤ _
    exact le_of_eq (abs_of_pos (by positivity))
  have hk := one_le_envelopeK n ht.le
  have hk' : 0 < envelopeK n t := zero_lt_one.trans_le hk
  have hb : |((basisE n (2*h)).map (algebraMap ℚ ℝ)).eval (gridPoint n θ (ν+L))| ≤
      2 * envelopeK n t ^ s :=
    (abs_basisE_le_two_envelopeK_pow hn ht₁ hx).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hk hd) (by norm_num))
  rw [abs_mul, commonKernel_eq_inv_envelopeK n s ht, abs_of_pos (by positivity :
    0 < (t^s)⁻¹ * (envelopeK n t ^ s)⁻¹)]
  refine (mul_le_mul_of_nonneg_right hb (by positivity)).trans ?_
  have ht' : 1 ≤ t := le_trans (by simp) ht₂
  have hpow := (pow_le_pow_left₀ (by positivity) ht₂ 2).trans (pow_le_pow_right₀ ht' hs)
  calc
    _ = 2 * (1 / t^s) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity) hpow)
      (by norm_num)

end OddZetaCount.FixedSpan

#print axioms OddZetaCount.FixedSpan.realWindowTail_coords
#print axioms OddZetaCount.FixedSpan.basis_kernel_bound
