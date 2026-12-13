import OddZetaCount.HeightLeading

/-!
# The root kernel in a fixed window

Take k sufficiently large first. The coefficient matrix V may then be
fixed, and the even window size n may grow. The degree parameter D is
the half-degree. The only remaining antecedent on the volume estimate
is the rank upper bound obtained from injectivity of the probes.
-/

noncomputable section
set_option autoImplicit false
namespace OddZetaCount.FixedSpan
open Filter Real Topology Matrix

variable {S : ℕ → Finset ℕ} {u : ℕ → ℕ} {γ Z W β : ℝ} {τ : ℕ}

private lemma eventual_direction {U : ℕ} (S : Finset ℕ) (V : ℕ → Fin U → ℤ) :
    ∀ᶠ n : ℕ in atTop, ∀ b ∈ S, ∀ k, |(rootDirection S V b k : ℝ)| ≤ n := by
  have h : ∀ᶠ n : ℕ in atTop, ∀ b : S, ∀ k, |(rootDirection S V b k : ℝ)| ≤ n := by
    apply Filter.eventually_all.mpr
    intro b
    apply Filter.eventually_all.mpr
    intro k
    exact tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [h] with n hn b hb k
  exact hn ⟨b,hb⟩ k

private lemma eventually_dimensions (τ s z U : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ D : ℕ,
      U*D ≤ (τ*n+n/2)*z + s*τ*n → U*(D+1) ≤ n^2 := by
  filter_upwards [eventually_ge_atTop ((τ+1)*z+s*τ+U), eventually_gt_atTop 0]
    with n hn hn0
  intro D hD
  calc
    _ = U*D + U := by ring
    _ ≤ (τ*n+n)*z + s*τ*n + U*n := by
      apply Nat.add_le_add
      · exact hD.trans (Nat.add_le_add_right
          (Nat.mul_le_mul_right _ (Nat.add_le_add_left (Nat.div_le_self n 2) _)) _)
      · exact Nat.le_mul_of_pos_right _ hn0
    _ = ((τ+1)*z+s*τ+U)*n := by ring
    _ ≤ n^2 := by rw [sq]; exact Nat.mul_le_mul_right n hn

theorem eventual_height_kernel (hγ : 0 < γ)
    (hZ : Tendsto (fun B : ℕ => (∑ b ∈ S B,(b.totient:ℝ))/(B:ℝ)^2) atTop (𝓝 Z))
    (hW : Tendsto (fun B : ℕ => (∑ b ∈ S B,(b.totient:ℝ)^2)/(B:ℝ)^3) atTop (𝓝 W))
    (hu : Tendsto (fun B : ℕ => (u B:ℝ)/B) atTop (𝓝 γ))
    (hβ : 0 < β) (hτ : 0 < τ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, let B := cutoff β k; let s := 2*k+3; let U := u B; (∀ b ∈ S B, 2 ≤ b ∧ b ≤ B) →
    (∀ b ∈ S B, ∀ d, 2 ≤ d → d ∣ b → d ∈ S B) →
    ∀ V : ℕ → Fin U → ℤ, ∀ᶠ n : ℕ in atTop, Even n → ∀ D : ℕ,
      let F := (τ*n+n/2)*(∑ b ∈ S B,b.totient)
      F ≤ U*D → U*D ≤ F+s*τ*n → F < U*(D+1) →
      ∀ e : Fin (U*(D+1)) ≃ Fin U × Fin (D+1),
      ∃ (m : ℕ) (K : Matrix (Fin m) (Fin (U*(D+1))) ℤ),
        U*(D+1)-F ≤ m ∧ Function.Injective Kᵀ.mulVec ∧
        (∀ i, halfRoots (S B) (rootPolynomial n e V (K i)) n (τ*n)) ∧
        let b := K.map (Int.castRingHom ℝ)
        (b*bᵀ).det ≠ 0 ∧ (m ≤ s*τ*n → √((b*bᵀ).det) ≤
          exp (((s:ℝ)*n*τ)^2 * (spanCost (Z^2/γ-W) β τ + ε))) := by
  obtain ⟨P,hP,hc⟩ := eventually_heightCoefficient (S := S) hγ hZ hW hu hβ hτ hε
  filter_upwards [hc,(cutoff_tendsto hβ).eventually (eventually_gt_atTop 0)]
    with k hcoeff hB
  intro B s U hS hclosed V
  filter_upwards [eventually_gt_atTop (0:ℕ),eventually_ge_atTop B,
    eventually_dimensions τ s (∑ b ∈ S B,b.totient) U,eventual_direction (S B) V,
    eventually_blockRate hτ,eventually_primeDeduction hB] with n hn0 hBn hm hv he hj
  intro hn D F hF hD hM e
  have hU : 0 < U := by
    have hpos : 0 < U*(D+1) := Nat.zero_lt_of_lt hM
    by_contra! hz
    simp [Nat.eq_zero_of_le_zero hz] at hpos
  obtain ⟨I,d,K,hd,hcount,hki,hroots,hgram,hvol⟩ :=
    exists_actual_kernel hS hclosed hn hn0 hτ hP hBn hU hM (hm D hD) e V he hv
  have hi : I ≤ F := rootCount_total_le hd hcount
  refine ⟨_,K,Nat.sub_le_sub_left hi _,hki,hroots,hgram,?_⟩
  intro hr
  have hgap : F ≤ I+s*τ*n := by
    have h' : F < U*(D+1) := hM
    change U*(D+1)-I ≤ s*τ*n at hr
    omega
  have hs : 0 < s := by omega
  refine hvol.trans (Real.exp_le_exp.mpr ?_)
  exact (actual_height_normalized hB hs hτ hn hn0 hU hP hS hd hcount hD hgap
    (hj I U)).trans (mul_le_mul_of_nonneg_left hcoeff.le (sq_nonneg _))

end OddZetaCount.FixedSpan
