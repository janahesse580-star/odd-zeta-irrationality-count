import OddZetaCount.WindowEstimate
import OddZetaCount.WindowUniform
import OddZetaCount.ProbeTransfer

/-!
# An actual determinant probe from the integer kernel rows

The quotient matrix V is chosen independently of n by
exists_quotientColumns, and quotientColumn_bound fixes C. The remaining
integer factor A₀ comes from the rational odd zeta values and precedes
all choices of n and the kernel lattice. The upper dimension estimate
is derived from injectivity of the actual integer matrix.
-/

noncomputable section
set_option autoImplicit false
namespace OddZetaCount.FixedSpan
open Polynomial RankAllocation Matrix Real

def kernelRowFactor (B : Finset ℕ) (u D : ℕ) (C : ℝ) : ℝ :=
  1 + 8 * ((u*(D+1) : ℕ) : ℝ) * C * ((∑ b ∈ B, (fullOrbit b).card : ℕ) : ℝ)

def kernelWindowScale (n s A₀ : ℕ) : ℝ :=
  (A₀ : ℝ) * (lcmUpTo (n+1) : ℝ)^s * ((n : ℝ)+1)^s

lemma kernelRowFactor_ge_one (B : Finset ℕ) (u D : ℕ) {C : ℝ} (hc : 0 ≤ C) :
    1 ≤ kernelRowFactor B u D C :=
  le_add_of_nonneg_right (by positivity)

lemma kernelWindowScale_ge {n s A₀ : ℕ} (hs : 0 < s) (hA : 0 < A₀) :
    (n : ℝ) ≤ kernelWindowScale n s A₀ := by
  have h₁ : (1 : ℝ) ≤ A₀ := by exact_mod_cast hA
  have h₂ : (1 : ℝ) ≤ lcmUpTo (n+1) := by exact_mod_cast lcmUpTo_pos (n+1)
  have h₃ : (1 : ℝ) ≤ (n : ℝ)+1 := by simp
  have hpow : (n : ℝ) ≤ ((n : ℝ)+1)^s :=
    (show (n : ℝ) ≤ ((n : ℝ)+1)^1 by simp).trans (pow_le_pow_right₀ h₃ hs)
  exact hpow.trans (le_mul_of_one_le_left (by positivity)
    (one_le_mul_of_one_le_of_one_le h₁ (one_le_pow₀ h₂)))

lemma kernel_rank_le {p m : ℕ} (T : Matrix (Fin p) (Fin m) ℤ)
    (hT : Function.Injective T.mulVec) : m ≤ p := by
  have h := LinearMap.finrank_le_finrank_of_injective (f := T.mulVecLin) hT
  simpa only [Module.finrank_pi, Fintype.card_fin] using h

theorem kernel_exists_probe {r : ℕ} (s : ℕ) (hs : Odd s) (hs3 : 3 ≤ s)
    (idx : Fin r → ℕ)
    (hI : ∀ i ∈ oddIndicesUpTo s, Irrational (riemannZeta (i : ℂ)).re →
      i ∈ Finset.univ.image idx) :
    ∃ A₀ : ℕ, 0 < A₀ ∧ ∀ {n H τ D u m : ℕ} {B : Finset ℕ},
      (∀ b ∈ B, 2 ≤ b) →
      (∀ b ∈ B, ∀ d, 2 ≤ d → d ∣ b → d ∈ B) →
      Even n → 0 < n → H < τ*n → 2*D + 2 ≤ (n+1)*s → 2*D/n+1 ≤ s →
      (∀ P, Eliminates B idx P → (∃ b ∈ B, P b ≠ 0) → gridWindow B P n s H (τ*n) (2*D)) →
      ∀ (e : Fin (u*(D+1)) ≃ Fin u × Fin (D+1)) {V : ℕ → Fin u → ℤ},
      QuotientColumns B idx V →
      ∀ {C : ℝ}, 1 ≤ C → (∀ b ∈ B, ∀ p, |(V b p : ℝ)| ≤ C) →
      ∀ K : Matrix (Fin m) (Fin (u*(D+1))) ℤ,
      Function.Injective K.transpose.mulVec →
      (∀ i, halfRoots B (rootPolynomial n e V (K i)) n (τ*n)) →
      ∀ {h v : ℝ},
      let b := K.map (Int.castRingHom ℝ)
      (b * bᵀ).det ≠ 0 →
      (m ≤ s*τ*n → √((b * bᵀ).det) ≤ exp h) →
      0 < v → v ≤ 1 → (∀ j < H*s, v ≤ poleU (windowA n s τ j)) →
      m ≤ H*s ∧ ∃ w : Probe, Function.Injective w.T.mulVec ∧
        w.p = H*s ∧ w.m = m ∧ w.H = h ∧ w.L = ((H*s : ℕ) : ℝ) * windowGrowth τ v ∧
        w.rows = ∑ i : Fin (H*s), (log 2 + (log (kernelRowFactor B u D C) +
          log (windowD n s τ (kernelWindowScale n s A₀) i) - log (chebDiag (windowA n s τ) i))) := by
  obtain ⟨A₀, hA₀, hmat⟩ := kernel_probe_matrix s hs hs3 idx hI
  refine ⟨A₀, hA₀, ?_⟩
  intro n H τ D u m B hB hclosed hn hn0 hH hD hd hw e V hV C hC hVC K hK hr h v b
    hgram hvol hv hv' hu
  obtain ⟨T, hi, hT⟩ := hmat hB hclosed hn hn0 hH.le hD hw e hV K hK hr
  have hm := kernel_rank_le T hi
  have hm' : m ≤ s*τ*n := by
    rw [mul_assoc, mul_comm s]
    exact hm.trans (Nat.mul_le_mul_right s hH.le)
  have hs0 : 0 < s := by omega
  have hτ : 1 ≤ τ := by
    by_contra! hzero
    have hz : τ = 0 := by omega
    simp [hz] at hH
  have ht : (1 : ℝ) ≤ τ := by exact_mod_cast hτ
  have ht' : 0 < (τ : ℝ)+1/2 := by linarith
  have hL : n ≤ τ*n := by simpa using Nat.mul_le_mul_right n hτ
  have hband : (τ : ℝ)*n ≤ ((τ*n : ℕ) : ℝ) := by push_cast; exact le_rfl
  have hH' : (H : ℝ) < (τ : ℝ)*n := by exact_mod_cast hH
  let A := (A₀ : ℝ) * (lcmUpTo (n+1) : ℝ)^s
  have hA : 0 < A := mul_pos (by positivity) (pow_pos
    (by exact_mod_cast lcmUpTo_pos (n+1)) _)
  let W := kernelWindowScale n s A₀
  let R := kernelRowFactor B u D C
  let E (i : Fin (H*s)) := log R + log (windowD n s τ W i) - log (chebDiag (windowA n s τ) i)
  have hW : (n : ℝ) ≤ W := kernelWindowScale_ge hs0 hA₀
  have hR : 1 ≤ R := kernelRowFactor_ge_one _ _ _ (zero_le_one.trans hC)
  obtain ⟨hdet, hchange, hexp⟩ := windowChange_budget hn0 ht hW hR hv hv' hu
  have hrow (i : Fin (H*s)) (z : Fin m → ℝ)
      (hz : (∑ q, (∑ k, z k * b k q)^2) = 1) :
      |∑ k, (windowChange n s (H*s) τ W * T.map (Int.castRingHom ℝ)) i k * z k| ≤
        exp (E i) := by
    have hraw := normalized_kernel_row hn hn0 hs (by omega) hD hd ht' hL hband hH' hA
      (zero_le_one.trans hC) hVC e K T hT i z hz
    have hdiag := window_chebDiag_pos (positivePole_band hn0 hs0 hH') i
    have hDpos := windowD_pos hn0 s ht' (lt_of_lt_of_le (by positivity : (0 : ℝ) < n) hW) i
    unfold E
    rw [Real.exp_sub, Real.exp_add, Real.exp_log (zero_lt_one.trans_le hR),
      Real.exp_log hDpos, Real.exp_log hdiag]
    exact hraw.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hDpos.le) hdiag.le)
  let w : Probe := {
    p := H*s
    m := m
    d := u*(D+1)
    T := T
    U := windowChange n s (H*s) τ W
    B := b
    L := ((H*s : ℕ) : ℝ) * windowGrowth τ v
    H := h
    E := E
    detU := hdet
    gram := hgram
    volume := hvol hm'
    change := hchange
    row := hrow }
  refine ⟨hm, w, hi, rfl, rfl, rfl, rfl, ?_⟩
  unfold Probe.rows
  refine Finset.sum_congr rfl fun i _ => ?_
  exact congrArg (log 2 + ·) (max_eq_left (hexp i))

end OddZetaCount.FixedSpan

#print axioms OddZetaCount.FixedSpan.kernel_exists_probe
