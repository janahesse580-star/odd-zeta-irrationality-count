import OddZetaCount.WindowBounds
import OddZetaCount.WindowPoint

/-!
# Uniform estimates for the transformed integer probe

All row numbers start at zero. The transformed entry for each basis
element is summed absolutely from the start of the tail. Passing through
the quotient coordinates then needs only the unit norm of the combined
kernel vector.
-/

noncomputable section
set_option autoImplicit false
namespace OddZetaCount.FixedSpan
open Polynomial Filter Finset

variable {n s H L D h m u : ℕ} {τ A C : ℝ} {θ : ℚ}

lemma quotientColumn_bound (B : Finset ℕ) (V : ℕ → Fin u → ℤ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ b ∈ B, ∀ p, |(V b p : ℝ)| ≤ C := by
  let c (b : ℕ) := ∑ p, |(V b p : ℝ)|
  have hc (b : ℕ) : 0 ≤ c b := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨1 + ∑ b ∈ B, c b, le_add_of_nonneg_right (Finset.sum_nonneg (fun b _ => hc b)), ?_⟩
  intro b hb p
  exact (Finset.single_le_sum (f := fun p => |(V b p : ℝ)|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ p)).trans
      ((Finset.single_le_sum (f := c) (fun b _ => hc b) hb).trans
        (le_add_of_nonneg_left zero_le_one))

lemma zetaNat_two_bound : zetaNat 2 ≤ 2 := by
  have h (k : ℕ) : ∑ ν ∈ range k, 1 / ((ν : ℝ)+1)^2 ≤ 2 - 2 / ((k : ℝ)+1) := by
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [Finset.sum_range_succ, Nat.cast_succ]
      refine (add_le_add_left ih _).trans ?_
      have hk := Nat.cast_nonneg (α := ℝ) k
      field_simp
      nlinarith
  refine le_of_tendsto' (summable_zetaNat (s := 2) le_rfl).hasSum.tendsto_sum_nat ?_
  exact fun k => (h k).trans (sub_le_self _ (by positivity))

lemma transformed_basisTail_bound (hn : Even n) (hn0 : 0 < n) (hs : Odd s) (hs2 : 2 ≤ s)
    (hD : 2*h + 2 ≤ (n+1)*s) (hd : 2*h/n+1 ≤ s)
    (hτ : 0 < τ+1/2) (hL : n ≤ L) (hband : τ*n ≤ L) (hH : (H : ℝ) < τ*n)
    (hA : 0 < A) (i : Fin (H*s)) (hθ : 0 < θ ∧ θ < 1) :
    |∑ j : Fin (H*s), windowChange n s (H*s) τ (A*((n:ℝ)+1)^s) i j *
        (A * basisTail n s (j.val/s) (j.val%s) L h θ)| ≤
      8 * windowD n s τ (A*((n : ℝ)+1)^s) i / chebDiag (windowA n s τ) i := by
  let U := windowChange n s (H*s) τ (A*((n:ℝ)+1)^s)
  let d := windowD n s τ (A*((n : ℝ)+1)^s) i
  let q := chebDiag (windowA n s τ) i
  let f (j : Fin (H*s)) (ν : ℕ) := U i j * (A *
    realWindowTerm n s (j.val/s) (j.val%s) (basisE n (2*h)) θ (ν+L))
  have hp := positivePole_band hn0 (by omega : 0 < s) hH
  have hdpos : 0 < d := windowD_pos hn0 s hτ (by positivity) _
  have hqpos : 0 < q := window_chebDiag_pos hp i
  have hsumm (j : Fin (H*s)) : Summable (f j) :=
    ((summable_evenWindow hn hn0 hs2 hD (j.val/s)
      (Nat.mod_lt _ (by omega : 0 < s)) hθ.1 L).mul_left A).mul_left _
  have hsum : Summable (fun ν => ∑ j, f j ν) :=
    summable_sum (s := Finset.univ) (fun j _ => hsumm j)
  have hpoint (ν : ℕ) : |∑ j, f j ν| ≤ 4*d/q * (1 / ((ν : ℝ)+1)^2) := by
    refine (windowChange_realWindowTerm hn hn0 hs _ hτ hA hp i (basisE n (2*h)) θ hθ
      (ν+L) (gridPoint_band hn0 hband hθ.1 ν)).trans ?_
    refine (mul_le_mul_of_nonneg_right (basis_kernel_bound hn0 hs2 hd hL hθ.1 ν)
      (by change 0 ≤ 2*d/q; positivity)).trans ?_
    unfold d q
    exact le_of_eq (by ring)
  have he : ∑ j, U i j * (A * basisTail n s (j.val/s) (j.val%s) L h θ) =
      ∑' ν, ∑ j, f j ν := by
    rw [Summable.tsum_finsetSum (fun j _ => hsumm j)]
    simp only [basisTail, f, tsum_mul_left]
  change |∑ j, U i j * (A * basisTail n s (j.val/s) (j.val%s) L h θ)| ≤ 8*d/q
  rw [he, ← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm hsum.norm).trans ?_
  have hmajor := (summable_zetaNat (s := 2) le_rfl).mul_left (4*d/q)
  refine (hsum.norm.tsum_le_tsum (fun ν => by rw [Real.norm_eq_abs]; exact hpoint ν)
    hmajor).trans ?_
  rw [tsum_mul_left]
  exact (mul_le_mul_of_nonneg_left zetaNat_two_bound
    (by positivity : 0 ≤ 4*d/q)).trans (le_of_eq (by ring))

lemma transformed_coordinate_bound (hn : Even n) (hn0 : 0 < n) (hs : Odd s)
    (hs2 : 2 ≤ s) (hD : 2*h + 2 ≤ (n+1)*s) (hd : 2*h/n+1 ≤ s)
    (hτ : 0 < τ+1/2) (hL : n ≤ L) (hband : τ*n ≤ L) (hH : (H : ℝ) < τ*n)
    (hA : 0 < A) (i : Fin (H*s)) {B : Finset ℕ} {V : ℕ → Fin u → ℤ}
    (hC : 0 ≤ C) (hV : ∀ b ∈ B, ∀ p, |(V b p : ℝ)| ≤ C) (p : Fin u) :
    |∑ j : Fin (H*s), windowChange n s (H*s) τ (A*((n:ℝ)+1)^s) i j *
        (A * coordinateTail B V n s (j.val/s) (j.val%s) L p h)| ≤
      ((∑ b ∈ B, (fullOrbit b).card : ℕ) : ℝ) * C *
        (8 * windowD n s τ (A*((n : ℝ)+1)^s) i / chebDiag (windowA n s τ) i) := by
  let U := windowChange n s (H*s) τ (A*((n:ℝ)+1)^s)
  let R := 8 * windowD n s τ (A*((n : ℝ)+1)^s) i / chebDiag (windowA n s τ) i
  unfold coordinateTail
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm, Nat.cast_sum, Finset.sum_mul, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b hb => ?_)
  rw [Finset.sum_comm]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hθ (θ : ℚ) (ht : θ ∈ fullOrbit b) :
      |∑ j, U i j * (A * ((V b p : ℝ) * basisTail n s (j.val/s) (j.val%s) L h θ))| ≤ C*R := by
    have he : ∑ j, U i j * (A * ((V b p : ℝ) * basisTail n s (j.val/s) (j.val%s) L h θ)) =
        (V b p : ℝ) * ∑ j, U i j * (A * basisTail n s (j.val/s) (j.val%s) L h θ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [he, abs_mul]
    exact mul_le_mul (hV b hb p)
      (transformed_basisTail_bound hn hn0 hs hs2 hD hd hτ hL hband hH hA i
        (fullOrbit_range ht)) (abs_nonneg _) hC
  refine (Finset.sum_le_sum hθ).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]

/-- Rows are evaluated on a unit vector of the ambient coefficient
space. No height of a particular chosen basis vector occurs. -/
theorem normalized_kernel_row
    (hn : Even n) (hn0 : 0 < n) (hs : Odd s) (hs2 : 2 ≤ s)
    (hD : 2*D + 2 ≤ (n+1)*s) (hd : 2*D/n+1 ≤ s)
    (hτ : 0 < τ+1/2) (hL : n ≤ L) (hband : τ*n ≤ L) (hH : (H : ℝ) < τ*n)
    (hA : 0 < A) {B : Finset ℕ} {V : ℕ → Fin u → ℤ}
    (hC : 0 ≤ C) (hV : ∀ b ∈ B, ∀ p, |(V b p : ℝ)| ≤ C)
    (e : Fin (u*(D+1)) ≃ Fin u × Fin (D+1))
    (K : Matrix (Fin m) (Fin (u*(D+1))) ℤ) (T : Matrix (Fin (H*s)) (Fin m) ℤ)
    (hT : ∀ (j : Fin H) (a : Fin s) (k : Fin m), (T (windowRow j a) k : ℝ) =
      A * realWindowTail B (rootPolynomial n e V (K k)) n s j a L)
    (i : Fin (H*s)) (z : Fin m → ℝ)
    (hz : (∑ q, (∑ k, z k * (K k q : ℝ))^2) = 1) :
    |∑ k, (windowChange n s (H*s) τ (A*((n:ℝ)+1)^s) *
      T.map (Int.castRingHom ℝ)) i k * z k| ≤
      8 * ((u*(D+1) : ℕ) : ℝ) * C * ((∑ b ∈ B, (fullOrbit b).card : ℕ) : ℝ) *
        windowD n s τ (A*((n:ℝ)+1)^s) i / chebDiag (windowA n s τ) i := by
  let U := windowChange n s (H*s) τ (A*((n:ℝ)+1)^s)
  let R := ((∑ b ∈ B, (fullOrbit b).card : ℕ) : ℝ) * C *
    (8 * windowD n s τ (A*((n : ℝ)+1)^s) i / chebDiag (windowA n s τ) i)
  let g (j : Fin (H*s)) (q : Fin (u*(D+1))) :=
    coordinateTail B V n s (j.val/s) (j.val%s) L (e q).1 (e q).2.val
  let c (q : Fin (u*(D+1))) := ∑ k, z k * (K k q : ℝ)
  have hc (q : Fin (u*(D+1))) : |c q| ≤ 1 := by
    have hsq : (c q)^2 ≤ 1 :=
      (Finset.single_le_sum (f := fun r => (c r)^2) (fun _ _ => sq_nonneg _) (mem_univ q)).trans
        hz.le
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  have hentry (j : Fin (H*s)) (k : Fin m) : (T j k : ℝ) =
      A * ∑ q, (K k q : ℝ) * g j q := by
    have hs0 : 0 < s := by omega
    let jj : Fin H := ⟨j.val/s, (Nat.div_lt_iff_lt_mul hs0).mpr j.isLt⟩
    let aa : Fin s := ⟨j.val%s, Nat.mod_lt _ hs0⟩
    have he : windowRow jj aa = j := by
      apply Fin.ext
      rw [windowRow_val]
      change j.val/s*s + j.val%s = j.val
      rw [Nat.mul_comm, Nat.div_add_mod]
    have ht := hT jj aa k
    rw [he, realWindowTail_coords hn hn0 hs2 hD jj.val aa.isLt] at ht
    exact ht
  have hmix (k : Fin m) :
      (U * T.map (Int.castRingHom ℝ)) i k * z k =
        ∑ q, (z k * (K k q : ℝ)) * ∑ j, U i j * (A * g j q) := by
    rw [Matrix.mul_apply]
    simp only [Matrix.map_apply, Int.coe_castRingHom, hentry, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  change |∑ k, (U * T.map (Int.castRingHom ℝ)) i k * z k| ≤ _
  simp_rw [hmix]
  rw [Finset.sum_comm]
  have hq (q : Fin (u*(D+1))) :
      |∑ k, z k * (K k q : ℝ) * ∑ j, U i j * (A * g j q)| ≤ R := by
    rw [← Finset.sum_mul, abs_mul]
    have hl : 2*(e q).2.val ≤ 2*D := by have := (e q).2.isLt; omega
    refine (mul_le_of_le_one_left (abs_nonneg _) (hc q)).trans ?_
    exact transformed_coordinate_bound hn hn0 hs hs2 (Nat.add_le_add_right hl 2 |>.trans hD)
      ((Nat.add_le_add_right (Nat.div_le_div_right hl) 1).trans hd) hτ hL hband hH hA i
      hC hV (e q).1
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (fun q _ => hq q)).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
  unfold R
  exact le_of_eq (by ring)

end OddZetaCount.FixedSpan

#print axioms OddZetaCount.FixedSpan.transformed_basisTail_bound
#print axioms OddZetaCount.FixedSpan.normalized_kernel_row
