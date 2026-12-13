import OddZetaCount.Integerization

/-!
# Numerators for the fixed-span factorial windows

After opposing translations of the two halves, both use the same
kernel at n+1. Their numerators differ by reflection. These operations
are linear, preserve the required degree bound and transport the
Taylor integrality of the binomial basis to every pole.
-/

noncomputable section
set_option autoImplicit false
namespace OddZetaCount.FixedSpan
open Polynomial

def frontNum (n s j a : ℕ) : ℚ[X] →ₗ[ℚ] ℚ[X] where
  toFun p := p.comp (X + C ((n : ℚ)/2 - j)) * X^a *
    (X + C ((n+1 : ℕ) : ℚ))^(s-(a+1))
  map_add' p q := by rw [add_comp, add_mul, add_mul]
  map_smul' c p := by simp only [smul_comp, smul_mul_assoc, RingHom.id_apply]

def backNum (n s j a : ℕ) : ℚ[X] →ₗ[ℚ] ℚ[X] where
  toFun p := (frontNum n s j a p).comp (C (-((n+1 : ℕ) : ℚ)) - X)
  map_add' p q := by rw [map_add, add_comp]
  map_smul' c p := by simp only [map_smul, smul_comp, RingHom.id_apply]

def signedNum (n s j a : ℕ) : ℚ[X] →ₗ[ℚ] ℚ[X] :=
  frontNum n s j a - backNum n s j a

variable {n s j a D : ℕ} {p : ℚ[X]}

lemma backNum_eq (n s j a : ℕ) (p : ℚ[X]) :
    backNum n s j a p = (frontNum n s j a p).comp (C (-((n+1 : ℕ) : ℚ)) - X) := rfl

lemma signedNum_eq (n s j a : ℕ) (p : ℚ[X]) :
    signedNum n s j a p = frontNum n s j a p - backNum n s j a p := rfl

lemma signedNum_antisymmetric (n s j a : ℕ) (p : ℚ[X]) :
    (signedNum n s j a p).comp (C (-((n+1 : ℕ) : ℚ)) - X) = -signedNum n s j a p := by
  rw [signedNum_eq, backNum_eq, sub_comp, comp_assoc, sub_comp, C_comp,
    X_comp, sub_sub_cancel, comp_X, neg_sub]

lemma frontNum_eval (n s j a : ℕ) (p : ℚ[X]) (x : ℚ) :
    (frontNum n s j a p).eval x =
    p.eval (x + ((n : ℚ)/2 - j)) * x^a * (x + (↑(n+1) : ℚ))^(s-(a+1)) := by
  simp [frontNum]

lemma backNum_eval (n s j a : ℕ) {p : ℚ[X]} (hp : p.comp (-X) = p) (x : ℚ) :
    (backNum n s j a p).eval x =
    p.eval (x + ((n : ℚ)/2 + j + 1)) * (-((n+1 : ℕ) : ℚ) - x)^a * (-x)^(s-(a+1)) := by
  have he (z : ℚ) : p.eval (-z) = p.eval z := by
    simpa using congrArg (eval z) hp
  rw [backNum_eq, eval_comp, eval_sub, eval_C, eval_X, frontNum_eval]
  rw [show -((n+1 : ℕ) : ℚ) - x + ((n : ℚ)/2 - j) = -(x + ((n : ℚ)/2 + j + 1)) by
    push_cast; ring, he, show -((n+1 : ℕ) : ℚ) - x + (↑(n+1) : ℚ) = -x by ring]

lemma frontNum_degree (hd : p.natDegree ≤ D) (ha : a < s)
    (hD : D + 2 ≤ (n+1)*s) (j : ℕ) :
    (frontNum n s j a p).natDegree + 2 ≤ ((n+1)+1)*s := by
  unfold frontNum
  simp only [LinearMap.coe_mk, AddHom.coe_mk]
  have hx : (p.comp (X + C ((n : ℚ)/2-j))).natDegree ≤ D := by
    refine natDegree_comp_le.trans ?_
    rw [natDegree_X_add_C, mul_one]
    exact hd
  refine (Nat.add_le_add_right natDegree_mul_le _).trans ?_
  refine (Nat.add_le_add_right (Nat.add_le_add_right natDegree_mul_le _) _).trans ?_
  rw [natDegree_X_pow, natDegree_pow, natDegree_X_add_C, mul_one, Nat.succ_mul (n+1)]
  omega

lemma backNum_degree (hd : p.natDegree ≤ D) (ha : a < s)
    (hD : D + 2 ≤ (n+1)*s) (j : ℕ) :
    (backNum n s j a p).natDegree + 2 ≤ ((n+1)+1)*s := by
  rw [backNum_eq]
  refine (Nat.add_le_add_right natDegree_comp_le _).trans ?_
  rw [← neg_sub (X : ℚ[X]) (C (-((n+1 : ℕ) : ℚ))), natDegree_neg, natDegree_X_sub_C, mul_one]
  exact frontNum_degree hd ha hD j

lemma signedNum_degree (hd : p.natDegree ≤ D) (ha : a < s)
    (hD : D + 2 ≤ (n+1)*s) (j : ℕ) :
    (signedNum n s j a p).natDegree + 2 ≤ ((n+1)+1)*s := by
  rw [signedNum_eq]
  refine (Nat.add_le_add_right (natDegree_sub_le _ _) _).trans ?_
  have h₁ := frontNum_degree hd ha hD j
  have h₂ := backNum_degree hd ha hD j
  omega

lemma dn_mono {m : ℕ} (hm : n ≤ m) (hp : IsDnIntegral n p) : IsDnIntegral m p := by
  have hd : lcmUpTo n ∣ lcmUpTo m := by
    unfold lcmUpTo
    apply Finset.lcm_dvd
    intro k hk
    have hk' := Finset.mem_Icc.mp hk
    exact dvd_lcmUpTo hk'.1 (hk'.2.trans hm)
  obtain ⟨t, ht⟩ := hd
  intro i
  obtain ⟨c, hc⟩ := hp i
  refine ⟨(t : ℤ)^i*c, ?_⟩
  rw [ht]
  push_cast
  rw [mul_pow, ← hc]
  ring

private lemma dnX (m : ℕ) : IsDnIntegral m X := by
  intro i
  by_cases hi : i = 1
  · subst i
    exact ⟨lcmUpTo m, by simp⟩
  · exact ⟨0, by simp [coeff_X, Ne.symm hi]⟩

/-- Taylor property provided by each integer combination of basis elements. -/
def TaylorIntegral (n : ℕ) (p : ℚ[X]) : Prop :=
  ∀ k : ℤ, IsDnIntegral n (p.comp (X + C ((k : ℚ) + (n : ℚ)/2)))

lemma taylorIntegral_basis {d : ℕ} (hn : Even n) (hn0 : 0 < n) (c : ℕ → ℤ)
    (hp : p = ∑ h ∈ Finset.range d, C (c h : ℚ) * basisE n (2*h)) :
    TaylorIntegral n p := by
  intro k
  rw [hp, Polynomial.sum_comp]
  apply isDnIntegral_sum
  intro h _
  rw [mul_comp, C_comp]
  exact isDnIntegral_smul_int _ (isDnIntegral_taylor_basisE hn hn0 _ _)

lemma frontNum_taylor (hp : TaylorIntegral n p) (s j a : ℕ) (k : ℤ) :
    IsDnIntegral (n+1) ((frontNum n s j a p).comp (X + C (k : ℚ))) := by
  have harg : (X + C ((n : ℚ)/2-j)).comp (X + C (k : ℚ)) =
      X + C (((k - (j : ℤ) : ℤ) : ℚ) + (n : ℚ)/2) := by
    rw [add_comp, X_comp, C_comp, Int.cast_sub, Int.cast_natCast, C_add, C_sub, C_sub]
    ring
  unfold frontNum
  simp only [LinearMap.coe_mk, AddHom.coe_mk]
  rw [mul_comp, mul_comp, comp_assoc, harg, pow_comp, X_comp, pow_comp, add_comp, X_comp,
    C_comp]
  have hx := isDnIntegral_add (dnX (n+1)) (isDnIntegral_C_int (n+1) k)
  apply isDnIntegral_mul
  · exact isDnIntegral_mul (dn_mono (Nat.le_succ _) (hp _)) (isDnIntegral_pow hx _)
  · apply isDnIntegral_pow
    apply isDnIntegral_add hx
    simpa only [Int.cast_natCast] using isDnIntegral_C_int (n+1) ((n+1 : ℕ) : ℤ)

lemma signedNum_taylor (hp : TaylorIntegral n p) (s j a k : ℕ) :
    IsDnIntegral (n+1) ((signedNum n s j a p).comp (X - C (k : ℚ))) := by
  rw [signedNum_eq, sub_comp, sub_eq_add_neg]
  apply isDnIntegral_add
  · simpa only [Int.cast_neg, Int.cast_natCast, C_neg, sub_eq_add_neg] using
      frontNum_taylor hp s j a (-(k : ℤ))
  · apply isDnIntegral_neg
    have harg : (C (-((n+1 : ℕ) : ℚ)) - X).comp (X - C (k : ℚ)) =
        (X + C (((k : ℤ) - ((n+1 : ℕ) : ℤ) : ℤ) : ℚ)).comp (-X) := by
      rw [sub_comp, C_comp, X_comp, add_comp, X_comp, C_comp,
        Int.cast_sub, Int.cast_natCast, Int.cast_natCast, C_neg, C_sub]
      ring
    rw [backNum_eq, comp_assoc, harg, ← comp_assoc]
    exact isDnIntegral_comp_neg_X (frontNum_taylor hp _ _ _ _)

end OddZetaCount.FixedSpan

#print axioms OddZetaCount.FixedSpan.signedNum_antisymmetric
#print axioms OddZetaCount.FixedSpan.signedNum_degree
#print axioms OddZetaCount.FixedSpan.signedNum_taylor
