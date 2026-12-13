import OddZetaCount.ProbeTransfer

/-!
# Kernel lattices for determinant probes

Use primitive completion before any geometry-of-numbers step. The probe
needs independent integral solutions and their joint volume. The estimate
therefore contains neither a dimension root nor an extra Euclidean factor.
-/

noncomputable section
set_option autoImplicit false
namespace OddZetaCount.FixedSpan
open Matrix Real Finset

variable {R M : ℕ}

/-- Independent integral rows solving all the chosen equations. -/
structure KernelRows (A : Matrix (Fin R) (Fin M) ℤ) where
  K : Matrix (Fin (M - R)) (Fin M) ℤ
  kills : A * Kᵀ = 0
  inj : Function.Injective Kᵀ.mulVec
  gram : let B := K.map (Int.castRingHom ℝ)
         (B * Bᵀ).det ≠ 0

def KernelRows.basis {A : Matrix (Fin R) (Fin M) ℤ} (k : KernelRows A) :=
  k.K.map (Int.castRingHom ℝ)

def KernelRows.volume {A : Matrix (Fin R) (Fin M) ℤ} (k : KernelRows A) :=
  √((k.basis * k.basisᵀ).det)

theorem KernelRows.eqns {A : Matrix (Fin R) (Fin M) ℤ} (k : KernelRows A)
    (x : Fin (M - R) → ℤ) : A.mulVec (k.Kᵀ.mulVec x) = 0 := by
  rw [mulVec_mulVec, k.kills, zero_mulVec]

private lemma completion_injective {m : ℕ} (B : Matrix (Fin m) (Fin M) ℝ)
    (E : Matrix (Fin R) (Fin M) ℝ) (e : Fin m ⊕ Fin R ≃ Fin M)
    (h : |(Matrix.of fun i : Fin m ⊕ Fin R => fun j : Fin m ⊕ Fin R =>
      Sum.elim (fun r => B r (e j)) (fun r => E r (e j)) i).det| = 1) :
    Function.Injective Bᵀ.mulVec := by
  let U := Matrix.of fun i : Fin m ⊕ Fin R => fun j : Fin m ⊕ Fin R =>
    Sum.elim (fun r => B r (e j)) (fun r => E r (e j)) i
  have hu : Uᵀ.det ≠ 0 := by
    rw [det_transpose]
    exact abs_ne_zero.mp (h ▸ one_ne_zero : |U.det| ≠ 0)
  have inj := Matrix.mulVec_injective_of_isUnit
    ((Matrix.isUnit_iff_isUnit_det Uᵀ).mpr (isUnit_iff_ne_zero.mpr hu))
  intro x y hxy
  have hxy' : Uᵀ.mulVec (Sum.elim x (0 : Fin R → ℝ)) =
      Uᵀ.mulVec (Sum.elim y (0 : Fin R → ℝ)) := by
    funext j
    simpa [U, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
      using congrFun hxy (e j)
  funext i
  exact congrFun (inj hxy') (Sum.inl i)

/-- A common divisor of all maximal minors buys a factor in the
kernel covolume. Both injectivity and Gram nondegeneracy are conclusions. -/
theorem exists_kernelRows_height {g : ℕ} (hRM : R < M) (_hg : 0 < g)
    (A : Matrix (Fin R) (Fin M) ℤ)
    (hrank : ∃ c : Fin R → Fin M, (Matrix.of fun i j => A i (c j)).det ≠ 0)
    (hdvd : ∀ c : Fin R → Fin M, (g : ℤ) ∣ (Matrix.of fun i j => A i (c j)).det) :
    ∃ k : KernelRows A, k.volume * (g : ℝ) ≤
      ∏ i : Fin R, √(∑ j : Fin M, (A i j : ℝ)^2) := by
  obtain ⟨K, E, hk, hdet, hne⟩ := exists_primitive_kernel_extension hRM A hrank
  let f := Int.castRingHom ℝ
  let a := A.map f
  let b := K.map f
  let d := E.map f
  let e : Fin (M-R) ⊕ Fin R ≃ Fin M := finSumFinEquiv.trans (finCongr (by omega))
  let U := Matrix.of fun i : Fin (M-R) ⊕ Fin R => fun j : Fin (M-R) ⊕ Fin R =>
    Sum.elim (fun r => K r (e j)) (fun r => E r (e j)) i
  have hreal : |(Matrix.of fun i : Fin (M-R) ⊕ Fin R => fun j : Fin (M-R) ⊕ Fin R =>
      Sum.elim (fun r => b r (e j)) (fun r => d r (e j)) i).det| = 1 := by
    have hc : (Matrix.of fun i : Fin (M-R) ⊕ Fin R => fun j : Fin (M-R) ⊕ Fin R =>
        Sum.elim (fun r => b r (e j)) (fun r => d r (e j)) i) = f.mapMatrix U := by
      ext i j
      cases i <;> simp [U,b,d]
    rw [hc, ← RingHom.map_det]
    change |(U.det : ℝ)| = 1
    exact_mod_cast (show |U.det| = 1 from hdet)
  have hi := completion_injective b d e hreal
  have hpos := (Matrix.PosDef.conjTranspose_mul_self bᵀ hi).det_pos
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose] at hpos
  have hiz : Function.Injective Kᵀ.mulVec := by
    intro x y hxy
    have he : bᵀ.mulVec (fun j => (x j : ℝ)) = bᵀ.mulVec (fun j => (y j : ℝ)) := by
      funext j
      simpa [b,f,Matrix.mulVec,dotProduct] using congrArg (fun z : ℤ => (z : ℝ)) (congrFun hxy j)
    funext j
    exact_mod_cast congrFun (hi he) j
  refine ⟨⟨K,hk,hiz,hpos.ne'⟩, ?_⟩
  have hker : a * bᵀ = 0 := by
    simpa [a,b,Matrix.map_mul (f := f),Matrix.transpose_map] using
      congrArg (fun X => Matrix.map X f) hk
  have hd := gram_covolume_duality e b d a hker hreal hpos.ne'
  have hg' : (g : ℝ) ≤ |(a * dᵀ).det| := by
    have hcast : a * dᵀ = f.mapMatrix (A * Eᵀ) := by
      ext i j
      simp [a,d,Matrix.mul_apply]
    rw [hcast, ← RingHom.map_det]
    have hdiv := minor_gcd_dvd_det_mul A E (g : ℤ) hdvd
    have hdiv' : (g : ℤ) ∣ |(A * Eᵀ).det| := by
      obtain ⟨q, hq⟩ := hdiv
      exact ⟨|q|, by rw [hq, abs_mul, abs_of_nonneg (Nat.cast_nonneg g)]⟩
    have hle := Int.le_of_dvd (abs_pos.mpr hne) hdiv'
    change (g : ℝ) ≤ |((A * Eᵀ).det : ℝ)|
    exact_mod_cast hle
  change √((b * bᵀ).det) * (g : ℝ) ≤ _
  calc
    _ ≤ √((b * bᵀ).det) * |(a * dᵀ).det| :=
      mul_le_mul_of_nonneg_left hg' (sqrt_nonneg _)
    _ = √((a * aᵀ).det) := by rw [← hd, Real.sqrt_mul hpos.le, Real.sqrt_sq_eq_abs]
    _ ≤ √(∏ i : Fin R, ∑ j : Fin M, (a i j)^2) := Real.sqrt_le_sqrt (gram_hadamard a)
    _ = _ := Real.sqrt_prod _ (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))

end OddZetaCount.FixedSpan
