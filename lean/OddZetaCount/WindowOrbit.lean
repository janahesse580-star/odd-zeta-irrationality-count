import OddZetaCount.WindowBoundary

/-!
# Exact series equality in a common orbit

Reindex the two summable series separately. Their corrections have
finite support and vanish upon grouping the grid by phase.
-/

noncomputable section
set_option autoImplicit false
namespace OddZetaCount.FixedSpan
open Polynomial

variable {n s H j a : ℕ}

private lemma opposite_shift (F G G' : ℕ → ℝ) (j : ℕ)
    (hF : Summable F) (hG : Summable G) (hG' : ∀ ν, G' (ν + (j+1)) = G ν) :
    (∑' ν, (F (ν+j) - G' ν)) =
      (∑' ν, (F ν - G ν)) - (∑ ν ∈ Finset.range j, F ν) - (∑ ν ∈ Finset.range (j+1), G' ν) := by
  have hFj : Summable (fun ν => F (ν+j)) := (summable_nat_add_iff j).mpr hF
  have hGj : Summable G' := (summable_nat_add_iff (j+1)).mp (hG.congr fun ν => (hG' ν).symm)
  rw [hFj.tsum_sub hGj, hF.tsum_sub hG]
  have hf := hF.sum_add_tsum_nat_add j
  have hg := hGj.sum_add_tsum_nat_add (j+1)
  simp_rw [hG'] at hg
  linarith

lemma ProbeNumerators.factorial_orbit (w : ProbeNumerators n s H) (hn : Even n)
    (hs : 2 ≤ s) (j : ℕ) (ha : a < s) {b : ℕ} (hb : b ∈ w.B)
    {θ : ℚ} (hθ : θ ∈ w.Θ b) :
    (∑' ν, w.factorialTerm j a b θ ν) =
    (( (∑' ν : ℕ, orbitTerm (n+1) s (signedNum n s j a (w.P b)) ((ν : ℝ) + θ)) -
      (∑ ν ∈ Finset.range j, orbitTerm (n+1) s (frontNum n s j a (w.P b)) ((ν : ℝ) + θ)) -
      (∑ ν ∈ Finset.range (j+1), orbitTerm (n+1) s (backNum n s j a (w.P b))
        ((ν : ℝ) + θ - (↑(j+1) : ℝ))) : ℝ) : ℂ) := by
  let F (ν : ℕ) := orbitTerm (n+1) s (frontNum n s j a (w.P b)) ((ν : ℝ) + θ)
  let G (ν : ℕ) := orbitTerm (n+1) s (backNum n s j a (w.P b)) ((ν : ℝ) + θ)
  let G' (ν : ℕ) := orbitTerm (n+1) s (backNum n s j a (w.P b))
    ((ν : ℝ) + θ - (↑(j+1) : ℝ))
  have hθR : (0 : ℝ) < θ := by exact_mod_cast (w.range b hb θ hθ).1
  have hF : Summable F := (hasSum_orbit_partialFrac hs
    (Or.inr (frontNum_degree (w.degree b hb) ha w.summable j)) hθR).summable
  have hG : Summable G := (hasSum_orbit_partialFrac hs
    (Or.inr (backNum_degree (w.degree b hb) ha w.summable j)) hθR).summable
  have hG' (ν : ℕ) : G' (ν+(j+1)) = G ν := by
    unfold G' G
    congr 1
    push_cast
    ring
  have hsign (ν : ℕ) :
      orbitTerm (n+1) s (signedNum n s j a (w.P b)) ((ν : ℝ) + θ) = F ν - G ν := by
    unfold F G orbitTerm
    rw [signedNum_eq, Polynomial.map_sub, eval_sub, mul_sub]
  simp_rw [hsign]
  rw [← opposite_shift F G G' j hF hG hG', Complex.ofReal_tsum]
  apply tsum_congr
  intro ν
  unfold F G'
  rw [show ((ν+j : ℕ) : ℝ) + θ = (ν : ℝ) + θ + j by push_cast; ring,
    frontNum_kernel, backNum_kernel hn _ _ _ (w.evenP b hb)]
  unfold factorialTerm gridPoint
  simp only [Complex.ofReal_sub, Complex.ofReal_mul, mul_sub]

lemma ProbeNumerators.rowValue_eq_orbit (w : ProbeNumerators n s H)
    (hn : Even n) (hs : 2 ≤ s) (hr : w.bandRoots) (hj : j < H) (ha : a < s) :
    w.rowValue j a =
    (orbitRow (n+1) s w.B w.Θ (fun b => signedNum n s j a (w.P b)) : ℂ) := by
  have h₁ := w.front_boundary hr hj a
  have h₂ := w.back_boundary hr hj a
  unfold rowValue
  conv_rhs =>
    rw [← sub_zero (orbitRow _ _ _ _ _), ← h₁, ← sub_zero (_ - _), ← h₂]
  unfold orbitRow
  simp only [← Finset.sum_sub_distrib, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun b hb =>
    Finset.sum_congr rfl fun θ hθ => w.factorial_orbit hn hs j ha hb hθ

end OddZetaCount.FixedSpan

#print axioms OddZetaCount.FixedSpan.ProbeNumerators.rowValue_eq_orbit
