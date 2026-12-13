import OddZetaCount.RootRate
import OddZetaCount.HeightDenominators
import OddZetaCount.CutoffLimits


/-! # Prime sums and an explicit lower bound on the auxiliary deduction -/

noncomputable section
set_option autoImplicit false
namespace OddZetaCount.FixedSpan
open Real Finset Filter OddZetaPNT

variable {I B n u : ℕ}

/-- Fix B first. The lower and upper estimates are simultaneous for all
independent row counts and quotient dimensions. -/
theorem eventually_primeDeduction (hB : 0 < B) :
    ∀ᶠ n : ℕ in atTop, ∀ I u : ℕ,
      (I:ℝ)^2/u*(log B-1) - I*B*n ≤ primeDeduction I u B n := by
  have h1 := (auxPrime_log_div_p_add_one_tendsto B hB).eventually
    (lt_mem_nhds (sub_lt_self (log (B:ℝ)) one_pos))
  have h2 := (auxPrime_log_sum_div_tendsto B hB).eventually
    (gt_mem_nhds (sub_lt_self (B:ℝ) one_pos))
  filter_upwards [h1,h2,eventually_gt_atTop (0:ℕ)] with n hlow hupp hn
  have hm : (∑ p ∈ heightPrimes B n, log (p:ℝ)) ≤ (B:ℝ)*n := by
    have hx := (div_le_iff₀ (by positivity : 0 < (n:ℝ))).mp hupp.le
    unfold primeIntervalMass at hx
    have hfloor : ⌊(B : ℝ) * (n : ℝ)⌋₊ = B * n := by
      rw [← Nat.cast_mul, Nat.floor_natCast]
    simpa [heightPrimes,hfloor] using hx
  intro I u
  refine sub_le_sub (mul_le_mul_of_nonneg_left hlow.le (by positivity : 0 ≤ (I:ℝ)^2/u)) ?_
  refine (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ (I:ℝ)/2)).trans ?_
  nlinarith only [show 0 ≤ (I:ℝ)*B*n by positivity]

end OddZetaCount.FixedSpan

end


/-!
# Uniform finite height estimate

Write F = T Z and q = s τ n. Injectivity will force the deficit F−I
to be at most q. A completion of the square removes I from the leading
cost. The two coefficients below multiply log B and 1 respectively.
-/

noncomputable section
set_option autoImplicit false
namespace OddZetaCount.FixedSpan
open Real Finset Filter

def heightA (F q T B n u W P : ℝ) : ℝ :=
  F^2/u + 2*F*q/u + 2*F*(F+q)/u/P + 2*T*B*q + F*n - T^2*W

def heightC (F q T B n u P c : ℝ) : ℝ :=
  F^2/u + 2*F*(F+q)/u*(P+c) + F*n*(c+3) + F*B*n + T^2*B^3

private lemma rank_free_term {F I q u D : ℝ} (hI : 0 ≤ I) (hi : I ≤ F)
    (hq : 0 ≤ q) (hu : 0 < u) (hD : u*D ≤ F+q) :
    I*(2*D) - I^2/u ≤ F^2/u + 2*F*q/u := by
  rw [← add_div,sub_le_iff_le_add,← add_div,le_div_iff₀ hu]
  nlinarith only [sq_nonneg (F-I), mul_le_mul_of_nonneg_left hD hI,
    mul_le_mul_of_nonneg_right hi hq]

private lemma rank_free_extra {F I q u D : ℝ} (hI : 0 ≤ I) (hi : I ≤ F)
    (hq : 0 ≤ q) (hu : 0 < u) (hD : u*D ≤ F+q) :
    I*(2*D) ≤ 2*F*(F+q)/u := by
  rw [le_div_iff₀ hu]
  nlinarith only [mul_le_mul_of_nonneg_left hD hI,
    mul_le_mul_of_nonneg_right hi (add_nonneg (hI.trans hi) hq)]

set_option maxHeartbeats 600000 in
lemma height_budget {I F T P q n u D B W c l G J : ℝ}
    (hI : 0 ≤ I) (hi : I ≤ F) (hgap : F-I ≤ q)
    (hT : 0 ≤ T) (hB : 0 ≤ B) (hn : 1 ≤ n) (hu : 0 < u)
    (hP : 0 < P) (hc : 0 ≤ c) (hl : 0 ≤ l) (hD : u*D ≤ F+q)
    (hG : (T^2*W - 2*T*B*(F-I) - I)*l - T^2*B^3 ≤ G)
    (hJ : I^2/u*(l-1) - I*B*n ≤ J) :
    I*(2*D*(l+P+l/P) + (2*D+n)*c + 3*n) - G - J ≤
      heightA F q T B n u W P * l + heightC F q T B n u P c := by
  have hn0 : 0 ≤ n := by linarith
  have hq : 0 ≤ q := (sub_nonneg.mpr hi).trans hgap
  have h1 := mul_le_mul_of_nonneg_right (rank_free_term hI hi hq hu hD) hl
  have h2 := mul_le_mul_of_nonneg_right (rank_free_extra hI hi hq hu hD)
    (show 0 ≤ P+c+l/P by positivity)
  have h3 := mul_le_mul_of_nonneg_right hi (show 0 ≤ n*(c+3)+B*n by positivity)
  have h4 := div_le_div_of_nonneg_right (pow_le_pow_left₀ hI hi 2) hu.le
  have h5 := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hgap (by positivity : 0 ≤ 2*T*B)) hl
  have h6 := mul_le_mul_of_nonneg_right (hi.trans
    (le_mul_of_one_le_right (hI.trans hi) hn)) hl
  unfold heightA heightC
  simp only [div_eq_mul_inv] at h1 h2 h4 hJ ⊢
  linarith only [hG,hJ,h1,h2,h3,h4,h5,h6]


/-- The shape functions use f=F/(nB²), q=sτ/B², t=τ+1/2,
v=1/B, g=u/B and w=W/B³. -/
def mainShape (f q t v g w P : ℝ) : ℝ :=
  f^2/g + 2*f*q/g + 2*f*(f+q)/g/P + 2*t*q + f*v - t^2*w

def errorShape (f q t v g P c : ℝ) : ℝ :=
  f^2/g + 2*f*(f+q)/g*(P+c) + f*v*(c+3) + f + t^2

def heightScale (τ P c z w g h v a b : ℝ) : ℝ :=
  let t := τ+1/2
  let f := t*z
  let q := τ*h
  (a * mainShape f q t v g w P + b * errorShape f q t v g P c)/τ^2

def heightCoefficient (S : Finset ℕ) (τ P B s u : ℕ) : ℝ :=
  heightScale τ P (blockRate τ) (rootZ S / B^2) (rootW S / B^3)
    ((u:ℝ)/B) ((s:ℝ)/B^2) (B:ℝ)⁻¹ ((B:ℝ)^3*log B / (s:ℝ)^2) ((B:ℝ)^3 / s^2)

set_option maxHeartbeats 900000 in
private lemma scale_height {n B s τ Z W u P c : ℝ}
    (hB : 0 < B) (hs : 0 < s) (ht : 0 < τ) (hu : 0 < u) (hP : 0 < P) :
    let t := τ+1/2
    let T := t*n
    let F := T*Z
    let q := s*τ*n
    heightA F q T B n u W P * log B + heightC F q T B n u P c =
      (s*n*τ)^2 * heightScale τ P c (Z/B^2) (W/B^3)
        (u/B) (s/B^2) B⁻¹ (B^3*log B/s^2) (B^3/s^2) := by
  dsimp only [heightA,heightC,heightScale,mainShape,errorShape]
  field_simp

theorem actual_height_normalized {S : Finset ℕ} {I τ P B n s u D : ℕ} {d : Fin I → ℕ}
    (hB : 0 < B) (hs : 0 < s) (hτ : 0 < τ) (hn : Even n) (hn0 : 0 < n)
    (hu : 0 < u) (hP : 0 < P) (hS : ∀ b ∈ S, 2 ≤ b ∧ b ≤ B)
    (hd : ∀ i, d i ∈ S) (hc : ∀ b ∈ S, rootCount d b ≤ (τ*n+n/2) * b.totient)
    (hD : u*D ≤ (τ*n+n/2)*(∑ b ∈ S, b.totient)+s*τ*n)
    (hgap : (τ*n+n/2)*(∑ b ∈ S, b.totient) ≤ I+s*τ*n)
    (hJ : (I:ℝ)^2/u*(log B-1)-I*B*n ≤ primeDeduction I u B n) :
    I*rootRate B P n D τ - denDeduction S d - primeDeduction I u B n ≤
      ((s:ℝ)*n*τ)^2 * heightCoefficient S τ P B s u := by
  let T := τ*n + n/2
  let F := T*(∑ b ∈ S,b.totient)
  have hF : (F:ℝ) = (T:ℝ)*rootZ S := by simp [F,rootZ]
  have hT : (T:ℝ) = ((τ:ℝ)+1/2)*n := by
    obtain ⟨k,hk⟩ := hn
    unfold T
    rw [show n/2 = k by omega,hk]
    push_cast
    ring
  have hi : (I:ℝ) ≤ F := by exact_mod_cast rootCount_total_le hd hc
  have hD' : (u:ℝ)*D ≤ F + (s:ℝ)*τ*n := by exact_mod_cast hD
  have hg : (F:ℝ) - I ≤ (s:ℝ)*τ*n := by
    rw [sub_le_iff_le_add,add_comm]
    exact_mod_cast hgap
  have hG := denDeduction_lower hB hS hd hc
  change ((T:ℝ)^2*rootW S-2*T*B*(T*rootZ S-I)-I)*log B - T^2*B^3 ≤ _ at hG
  rw [← hF] at hG
  have hl : 0 ≤ log (B:ℝ) := Real.log_nonneg (by exact_mod_cast hB)
  have hc' : 0 ≤ blockRate τ := by unfold blockRate; positivity
  have h := height_budget (Nat.cast_nonneg I) hi hg
    (Nat.cast_nonneg T) (Nat.cast_nonneg B) (by exact_mod_cast hn0 : (1:ℝ) ≤ n)
    (by positivity : 0 < (u:ℝ)) (by positivity : 0 < (P:ℝ)) hc' hl hD' hG hJ
  rw [hF,hT] at h
  refine h.trans (le_of_eq ?_)
  exact scale_height (by positivity : 0 < (B:ℝ)) (by positivity : 0 < (s:ℝ))
    (by positivity : 0 < (τ:ℝ)) (by positivity : 0 < (u:ℝ)) (by positivity : 0 < (P:ℝ))

end OddZetaCount.FixedSpan

end



/-! # The normalized leading coefficient of the root lattice -/

noncomputable section
set_option autoImplicit false
namespace OddZetaCount.FixedSpan
open Filter Real Topology

def splitCost (τ : ℕ) (Z W γ β : ℝ) (P : ℕ) : ℝ :=
  heightScale τ P (blockRate τ) Z W γ 0 0 (2*β^3/3) 0

theorem splitCost_tendsto {τ : ℕ} (hτ : 0 < τ) (Z W γ β : ℝ) :
    Tendsto (splitCost τ Z W γ β) atTop (𝓝 (spanCost (Z^2/γ-W) β τ)) := by
  let t := (τ:ℝ)+1/2
  let f := t*Z
  let L := spanCost (Z^2/γ-W) β τ
  let R := (2*β^3/3)*(2*f*f/γ)/(τ:ℝ)^2
  have h : Tendsto (fun P : ℕ => L + R/(P:ℝ)) atTop (𝓝 L) := by
    simpa using (tendsto_const_nhds (x := L)).add (tendsto_const_div_atTop_nhds_zero_nat R)
  refine h.congr (fun P => ?_)
  unfold L R f t spanCost splitCost
  dsimp only [heightScale,mainShape]
  have ht : (τ:ℝ) ≠ 0 := by positivity
  simp only [div_eq_mul_inv,zero_mul,add_zero,mul_zero]
  field_simp
  ring

variable {S : ℕ → Finset ℕ} {u : ℕ → ℕ} {γ Z W β : ℝ} {τ : ℕ}

theorem heightCoefficient_tendsto (hγ : 0 < γ)
    (hZ : Tendsto (fun B : ℕ => rootZ (S B)/(B:ℝ)^2) atTop (𝓝 Z))
    (hW : Tendsto (fun B : ℕ => rootW (S B)/(B:ℝ)^3) atTop (𝓝 W))
    (hu : Tendsto (fun B : ℕ => (u B:ℝ)/B) atTop (𝓝 γ))
    (hβ : 0 < β) (τ P : ℕ) :
    Tendsto (fun k => let B := cutoff β k; heightCoefficient (S B) τ P B (2*k+3) (u B))
      atTop (𝓝 (splitCost τ Z W γ β P)) := by
  have hB := cutoff_tendsto hβ
  have hv := (tendsto_natCast_atTop_atTop.comp hB : Tendsto
    (fun k => (cutoff β k:ℝ)) atTop atTop).inv_tendsto_atTop
  have hz := hZ.comp hB
  have hw := hW.comp hB
  have hg := hu.comp hB
  have hq := (order_div_cutoff_sq hβ).const_mul (τ:ℝ)
  have hf := hz.const_mul ((τ:ℝ)+1/2)
  have ha := cutoff_cube_log hβ
  have hb := cutoff_cube_div hβ
  have h1 := (hf.pow 2).div hg hγ.ne'
  have h2 := ((hf.const_mul 2).mul hq).div hg hγ.ne'
  have h3 := ((hf.const_mul 2).mul (hf.add hq)).div hg hγ.ne'
  have hmain := (((((h1.add h2).add (h3.div_const (P:ℝ))).add
    (hq.const_mul (2*((τ:ℝ)+1/2)))).add (hf.mul hv)).sub
    (hw.const_mul (((τ:ℝ)+1/2)^2)))
  have hrest := ((((h1.add (h3.mul_const ((P:ℝ)+blockRate τ))).add
    ((hf.mul hv).mul_const (blockRate τ+3))).add hf).add_const (((τ:ℝ)+1/2)^2))
  exact ((ha.mul hmain).add (hb.mul hrest)).div_const ((τ:ℝ)^2)

theorem eventually_heightCoefficient (hγ : 0 < γ)
    (hZ : Tendsto (fun B : ℕ => rootZ (S B)/(B:ℝ)^2) atTop (𝓝 Z))
    (hW : Tendsto (fun B : ℕ => rootW (S B)/(B:ℝ)^3) atTop (𝓝 W))
    (hu : Tendsto (fun B : ℕ => (u B:ℝ)/B) atTop (𝓝 γ))
    (hβ : 0 < β) (hτ : 0 < τ) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : ℕ, 0 < P ∧ ∀ᶠ k : ℕ in atTop, let B := cutoff β k; heightCoefficient (S B) τ P B (2*k+3) (u B) < spanCost (Z^2/γ-W) β τ + ε := by
  obtain ⟨P,hP,hp⟩ := ((eventually_gt_atTop (0:ℕ)).and
    ((splitCost_tendsto hτ Z W γ β).eventually (gt_mem_nhds (lt_add_of_pos_right _ hε)))).exists
  exact ⟨P,hP,(heightCoefficient_tendsto hγ hZ hW hu hβ τ P).eventually (gt_mem_nhds hp)⟩

end OddZetaCount.FixedSpan

end
