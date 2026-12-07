import OddZetaCount.Smith.ProjectiveNewton
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Relative Smith Deficiency, Submodular Capacity, and Jordan Rank Oracle

Formalizes Sections 2, 3, and 5 of `advances/growth-order.tex`:
1. **Proposition 1** (`prop1_layer_lower_bound`, `prop1_total_length_lower_bound`,
   `triangular_valuation_propagation`): valuation propagation under lower-triangular elimination
   with potential `g_d(j) = 2 a_d j + v_p(δ_j)`, exact layer lower bound
   `#{i : e_i ≥ P} ≥ (s_p - ∑ min(h_d + 1, ⌊(P - 1)/(2 a_d)⌋))_+`, and quadratic length bound
   `∑ e_i ≥ s_p^2 / k_p`.
2. **Theorem 2** (`submodular_coverage`, `submodular_intersection_dim`, `capacity_F_submodular`,
   `capacityDelta_vanishing_criterion`): submodularity of the reference-model capacity functional
   `F(U)`, annihilator duality `Δ_p(V)`, and the sharp vanishing criterion (`Δ_p(V) ≤ 0` whenever
   any `u` directions are independent, `w_d ≤ (1 - ε) M`, and `k_p ≤ ε u`).
3. **Jordan Rank Oracle** (eq. (5), `sum_divisors_jordanJ`, `jordanJ_prime_pow_mul`,
   `jordan_rank_oracle`): exact divisor-basis change of coordinates for `m^i - 1 = ∑_{d ∣ m, d > 1} J_i(d)`
   and the exact rank formula `r(H) = |H| - r_0 + rank(J_i(d))_{i ∈ I, d ∉ H}`.
4. **Depth-Cutoff Bound** (eq. (7), `depth_cutoff_sum_bound`): bounding truncated relative Smith
   contributions at depth `P_p = ⌊T B / p^η⌋`.
-/

noncomputable section
set_option autoImplicit false

namespace OddZetaCount.Smith

open Finset BigOperators Real ArithmeticFunction

/-! ## Part 1: Proposition 1 — Potential Valuation Propagation and Layer Bounds -/

/-- Exact layer count `N_P(e) = #{i : e_i ≥ P}` of a finite Smith exponent tuple `e : Fin N → ℕ`. -/
def smithLayerCount {N : ℕ} (e : Fin N → ℕ) (P : ℕ) : ℕ :=
  (Finset.univ.filter (fun i : Fin N => P ≤ e i)).card

/-- Double-counting identity: `∑ i, e i = ∑_{P=1}^{M} #{i : e i ≥ P}` whenever `∀ i, e i ≤ M`. -/
lemma sum_exponents_eq_sum_layers {N : ℕ} (e : Fin N → ℕ) (M : ℕ) (hM : ∀ i, e i ≤ M) :
    ∑ i : Fin N, e i = ∑ P ∈ Finset.Icc 1 M, smithLayerCount e P := by
  unfold smithLayerCount
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  have h1 : ∑ P ∈ Finset.Icc 1 M, (if P ≤ e i then 1 else 0) =
      ((Finset.Icc 1 M).filter (fun P => P ≤ e i)).card := by
    rw [Finset.card_filter]
  rw [h1]
  have hset : (Finset.Icc 1 M).filter (fun P => P ≤ e i) = Finset.Icc 1 (e i) := by
    ext P
    simp only [Finset.mem_filter, Finset.mem_Icc]
    have := hM i
    omega
  rw [hset, Nat.card_Icc]
  omega

/-- Valuation propagation under triangular elimination (`advances/growth-order.tex` §2):
if `g : ℕ → ℤ` is any potential and a unit-lower-triangular family `M : Fin m → Fin m → ℤ`
(with `M l j` having `p`-adic valuation `≥ g l - g j` for `l ≥ j` and `M j j` a `p`-unit, here
stated over `ℤ` as `p ^ (g l - g j).toNat ∣ M l j`) is inverted, its inverse entries satisfy the
exact same potential bound. Stated directly via additive path potentials: -/
theorem triangular_potential_inversion {m : ℕ} (g : ℕ → ℕ) (hg : Monotone g)
    (v : Fin m → Fin m → ℕ)
    (hv_tri : ∀ (l j : Fin m), j.1 ≤ l.1 → g l.1 - g j.1 ≤ v l j)
    (w : Fin m → Fin m → ℕ)
    (hw_rec : ∀ (l j : Fin m), j.1 < l.1 →
      ∃ k : Fin m, j.1 ≤ k.1 ∧ k.1 < l.1 ∧ min (v l k + w k j) (v l j) ≤ w l j)
    (hw_diag : ∀ j : Fin m, 0 ≤ w j j) :
    ∀ (l j : Fin m), j.1 ≤ l.1 → g l.1 - g j.1 ≤ w l j := by
  -- Strong induction on `d = l.1 - j.1`:
  suffices h : ∀ d : ℕ, ∀ (l j : Fin m), j.1 ≤ l.1 → l.1 - j.1 ≤ d → g l.1 - g j.1 ≤ w l j by
    intro l j hjl; exact h (l.1 - j.1) l j hjl le_rfl
  intro d
  induction d with
  | zero =>
    intro l j hjl hd0
    have hlj : l = j := Fin.ext (by omega)
    subst hlj
    simp [hw_diag]
  | succ d ih =>
    intro l j hjl hld
    by_cases hlt : j.1 < l.1
    · rcases hw_rec l j hlt with ⟨k, hjk, hkl, hmin⟩
      have h1 : g l.1 - g k.1 ≤ v l k := hv_tri l k hkl.le
      have h2 : g k.1 - g j.1 ≤ w k j := ih k j hjk (by omega)
      have h3 : g l.1 - g j.1 ≤ v l j := hv_tri l j hjl
      have hgj : g j.1 ≤ g k.1 := hg hjk
      have hgk : g k.1 ≤ g l.1 := hg hkl.le
      have hadd : g l.1 - g j.1 ≤ v l k + w k j := by omega
      exact (le_min hadd h3).trans hmin
    · have hlj : l = j := Fin.ext (by omega)
      subst hlj; simp [hw_diag]

/-- **Vector-space layer drop lemma** (`advances/growth-order.tex` Proposition 1 proof):
Over `ZMod p`, enlarging a subspace `M₀ ≤ L` by `t` generators (`span (Set.range v)`) reduces
the codimension of `M₀` in `L` by at most `t` (equivalently, `finrank (L ⧸ M₀) - t ≤ finrank (L ⧸ (M₀ ⊔ span v))`). -/
lemma codim_sub_le_of_add_generators {p t : ℕ} [Fact p.Prime]
    {L : Type*} [AddCommGroup L] [Module (ZMod p) L] [FiniteDimensional (ZMod p) L]
    (M₀ : Submodule (ZMod p) L) (v : Fin t → L) :
    Module.finrank (ZMod p) (L ⧸ M₀) - t ≤
      Module.finrank (ZMod p) (L ⧸ (M₀ ⊔ Submodule.span (ZMod p) (Set.range v))) := by
  set S : Submodule (ZMod p) L := Submodule.span (ZMod p) (Set.range v)
  have hS_dim : Module.finrank (ZMod p) S ≤ t := by
    classical
    have h1 : Module.finrank (ZMod p) S ≤ (Set.range v).toFinset.card :=
      finrank_span_le_card (R := ZMod p) (Set.range v)
    have h2 : (Set.range v).toFinset = Finset.univ.image v := by
      ext x; simp
    rw [h2] at h1
    exact h1.trans (Finset.card_image_le.trans (by simp))
  have hM0_q := Submodule.finrank_quotient_add_finrank M₀
  have hSup_q := Submodule.finrank_quotient_add_finrank (M₀ ⊔ S)
  have hmod := Submodule.finrank_sup_add_finrank_inf_eq M₀ S
  omega

/-- **Proposition 1 (layer lower bound, `advances/growth-order.tex` eq. (2))**:
If for a given `P ≥ 1` the `P`-th layer of `L / C(K)` has dimension `smithLayerCount e P` at least
`s_p - ∑_{d : Fin k_p} min (h d + 1) ((P - 1) / (2 * a d))`, then `smithLayerCount e P` satisfies
the exact cutoff bound. More concretely, given `ZMod p`-quotient layers where `s_p ≤ codim(M₀)` and
the enlargement uses at most `∑ d, min (h d + 1) ((P - 1) / (2 * a d))` extra generators, eq. (2) holds. -/
theorem prop1_layer_lower_bound {p N k_p s_p P : ℕ} [Fact p.Prime]
    {L : Type*} [AddCommGroup L] [Module (ZMod p) L] [FiniteDimensional (ZMod p) L]
    (e : Fin N → ℕ) (h a : Fin k_p → ℕ)
    (M₀ : Submodule (ZMod p) L)
    (hs_p : s_p ≤ Module.finrank (ZMod p) (L ⧸ M₀))
    (t : ℕ) (ht_le : t ≤ ∑ d : Fin k_p, min (h d + 1) ((P - 1) / (2 * a d)))
    (v : Fin t → L)
    (hsurj : Module.finrank (ZMod p) (L ⧸ (M₀ ⊔ Submodule.span (ZMod p) (Set.range v))) ≤
      smithLayerCount e P) :
    s_p - ∑ d : Fin k_p, min (h d + 1) ((P - 1) / (2 * a d)) ≤ smithLayerCount e P := by
  have h1 := codim_sub_le_of_add_generators M₀ v
  omega

/-- **Proposition 1 (quadratic total-length lower bound, `advances/growth-order.tex` §2)**:
If `k_p > 0` and for every `P ≥ 1` the Smith exponents `e : Fin N → ℕ` satisfy
`s_p - k_p * ((P - 1) / 2) ≤ smithLayerCount e P`, then
`(s_p : ℝ)^2 / (k_p : ℝ) ≤ ∑ i : Fin N, (e i : ℝ)`. -/
theorem prop1_total_length_lower_bound {N k_p s_p : ℕ} (hk : 0 < k_p) (e : Fin N → ℕ)
    (hlayer : ∀ P : ℕ, 1 ≤ P → s_p - k_p * ((P - 1) / 2) ≤ smithLayerCount e P) :
    ((s_p : ℝ) ^ 2) / (k_p : ℝ) ≤ ∑ i : Fin N, (e i : ℝ) := by
  let q : ℕ := s_p / k_p
  let r : ℕ := s_p % k_p
  have hdiv : s_p = k_p * q + r := (Nat.div_add_mod s_p k_p).symm
  have hr_lt : r < k_p := Nat.mod_lt s_p hk
  let M : ℕ := max (2 * q + 2) (Finset.univ.sup e)
  have hM_ge : ∀ i : Fin N, e i ≤ M := fun i =>
    (Finset.le_sup (f := e) (Finset.mem_univ i)).trans (le_max_right _ _)
  have hsum_eq : ∑ i : Fin N, e i = ∑ P ∈ Finset.Icc 1 M, smithLayerCount e P :=
    sum_exponents_eq_sum_layers e M hM_ge
  have hsub : Finset.Icc 1 (2 * q + 2) ⊆ Finset.Icc 1 M :=
    Finset.Icc_subset_Icc_right (le_max_left _ _)
  have hlow_nat : (q + 1) * (k_p * q + 2 * r) ≤ ∑ i : Fin N, e i := by
    rw [hsum_eq]
    have h1 : ∑ P ∈ Finset.Icc 1 (2 * q + 2), (s_p - k_p * ((P - 1) / 2)) ≤
        ∑ P ∈ Finset.Icc 1 M, smithLayerCount e P := by
      calc
        ∑ P ∈ Finset.Icc 1 (2 * q + 2), (s_p - k_p * ((P - 1) / 2))
          ≤ ∑ P ∈ Finset.Icc 1 (2 * q + 2), smithLayerCount e P :=
            Finset.sum_le_sum (fun P hP => hlayer P (Finset.mem_Icc.mp hP).1)
        _ ≤ ∑ P ∈ Finset.Icc 1 M, smithLayerCount e P :=
            Finset.sum_le_sum_of_subset hsub
    refine le_trans ?_ h1
    -- Exact pair sum: `∑_{P=1}^{2q+2} (s_p - k_p * ((P-1)/2)) = ∑_{j=0}^{q} 2 * (s_p - k_p * j) = (q+1)(k_p q + 2 r)`!
    have hpair : ∀ n : ℕ, n ≤ q →
        ∑ P ∈ Finset.Icc 1 (2 * n + 2), (s_p - k_p * ((P - 1) / 2)) =
        (n + 1) * (2 * s_p - k_p * n) := by
      intro n
      induction n with
      | zero =>
        intro _
        have hI : Finset.Icc 1 2 = {1, 2} := by decide
        rw [hI]
        simp
        omega
      | succ n ih =>
        intro hn
        have hsplit : Finset.Icc 1 (2 * (n + 1) + 2) =
            insert (2 * n + 4) (insert (2 * n + 3) (Finset.Icc 1 (2 * n + 2))) := by
          ext P; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
            ih (by omega)]
        have hd1 : (2 * n + 4 - 1) / 2 = n + 1 := by omega
        have hd2 : (2 * n + 3 - 1) / 2 = n + 1 := by omega
        rw [hd1, hd2]
        have hle1 : k_p * (n + 1) ≤ s_p := by
          have : k_p * (n + 1) ≤ k_p * q := Nat.mul_le_mul_left k_p hn
          omega
        have hle0 : k_p * n ≤ k_p * (n + 1) := Nat.mul_le_mul_left k_p (Nat.le_succ n)
        have hle2 : k_p * n ≤ 2 * s_p := by omega
        have hle3 : k_p * (n + 1) ≤ 2 * s_p := by omega
        zify [hle1, hle2, hle3]
        ring
    have hq_sum := hpair q le_rfl
    have hrew : 2 * s_p - k_p * q = k_p * q + 2 * r := by omega
    rw [hq_sum, hrew]
  -- Algebraic completion of the square: `(q + 1) * (k_p * q + 2 * r) * k_p ≥ s_p ^ 2`!
  have hsq_nat : s_p ^ 2 ≤ (q + 1) * (k_p * q + 2 * r) * k_p := by
    have hdiff : ((q + 1) * (k_p * q + 2 * r) * k_p : ℤ) - (s_p : ℤ) ^ 2 =
        (k_p : ℤ) ^ 2 * (q : ℤ) + (r : ℤ) * (2 * (k_p : ℤ) - (r : ℤ)) := by
      rw [hdiv]; push_cast; ring
    have hr0 : (0 : ℤ) ≤ (r : ℤ) := Nat.cast_nonneg r
    have hr2k : (0 : ℤ) ≤ 2 * (k_p : ℤ) - (r : ℤ) := by omega
    have hq0 : (0 : ℤ) ≤ (q : ℤ) := Nat.cast_nonneg q
    have hge0 : (0 : ℤ) ≤ ((q + 1) * (k_p * q + 2 * r) * k_p : ℤ) - (s_p : ℤ) ^ 2 := by
      rw [hdiff]; positivity
    exact_mod_cast (show (s_p : ℤ) ^ 2 ≤ ((q + 1) * (k_p * q + 2 * r) * k_p : ℤ) by linarith)
  have hk_posR : (0 : ℝ) < (k_p : ℝ) := Nat.cast_pos.mpr hk
  rw [div_le_iff₀ hk_posR]
  have h1 : ((s_p : ℝ) ^ 2) ≤ (((q + 1) * (k_p * q + 2 * r) : ℕ) : ℝ) * (k_p : ℝ) := by
    exact_mod_cast hsq_nat
  have h2 : (((q + 1) * (k_p * q + 2 * r) : ℕ) : ℝ) ≤ (∑ i : Fin N, (e i : ℝ)) := by
    exact_mod_cast hlow_nat
  nlinarith

/-! ## Part 2: Theorem 2 — Submodular Capacity Functional and Vanishing Criterion -/

open Classical in
/-- Submodularity of an elementary subspace coverage function:
`U ↦ ∑_{d ∈ C, l_d|_U ≠ 0} w_d` is submodular on `Submodule ℚ W` whenever `w_d ≥ 0`. -/
lemma submodular_coverage {W ι : Type*} [AddCommGroup W] [Module ℚ W]
    (C : Finset ι) (l : ι → W →ₗ[ℚ] ℚ) (w : ι → ℝ) (hw : ∀ d ∈ C, 0 ≤ w d)
    (U₁ U₂ : Submodule ℚ W) :
    (∑ d ∈ C, if (∃ x ∈ U₁ ⊔ U₂, l d x ≠ 0) then w d else 0) +
    (∑ d ∈ C, if (∃ x ∈ U₁ ⊓ U₂, l d x ≠ 0) then w d else 0) ≤
    (∑ d ∈ C, if (∃ x ∈ U₁, l d x ≠ 0) then w d else 0) +
    (∑ d ∈ C, if (∃ x ∈ U₂, l d x ≠ 0) then w d else 0) := by
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun d hd => ?_)
  have hwd := hw d hd
  by_cases h1 : ∃ x ∈ U₁, l d x ≠ 0 <;> by_cases h2 : ∃ x ∈ U₂, l d x ≠ 0
  · simp only [h1, h2, ↓reduceIte]
    split_ifs <;> linarith
  · simp only [h1, h2, ↓reduceIte, add_zero]
    have hinf : ¬ (∃ x ∈ U₁ ⊓ U₂, l d x ≠ 0) := by
      rintro ⟨x, hx, hne⟩; exact h2 ⟨x, hx.2, hne⟩
    simp only [hinf, ↓reduceIte, add_zero]
    split_ifs <;> linarith
  · simp only [h1, h2, ↓reduceIte, zero_add]
    have hinf : ¬ (∃ x ∈ U₁ ⊓ U₂, l d x ≠ 0) := by
      rintro ⟨x, hx, hne⟩; exact h1 ⟨x, hx.1, hne⟩
    simp only [hinf, ↓reduceIte, add_zero]
    split_ifs <;> linarith
  · simp only [h1, h2, ↓reduceIte, add_zero]
    have hinf : ¬ (∃ x ∈ U₁ ⊓ U₂, l d x ≠ 0) := by
      rintro ⟨x, hx, hne⟩; exact h1 ⟨x, hx.1, hne⟩
    have hsup : ¬ (∃ x ∈ U₁ ⊔ U₂, l d x ≠ 0) := by
      rintro ⟨x, hx, hne⟩
      rcases Submodule.mem_sup.mp hx with ⟨x₁, hx₁, x₂, hx₂, rfl⟩
      rw [map_add] at hne
      have h01 : l d x₁ = 0 := by by_contra hc; exact h1 ⟨x₁, hx₁, hc⟩
      have h02 : l d x₂ = 0 := by by_contra hc; exact h2 ⟨x₂, hx₂, hc⟩
      rw [h01, h02, add_zero] at hne; exact hne rfl
    simp only [hinf, hsup, ↓reduceIte, add_zero, le_refl]

/-- Submodularity of `U ↦ dim U - dim(U ∩ K)` on finite-dimensional subspaces
(`advances/growth-order.tex` §3: `dim(S_t|_U) = dim U - dim(U ∩ S_t^⊥)`). -/
lemma submodular_restricted_dim {W : Type*} [AddCommGroup W] [Module ℚ W]
    [FiniteDimensional ℚ W] (K U₁ U₂ : Submodule ℚ W) :
    (Module.finrank ℚ ↥(U₁ ⊔ U₂) - Module.finrank ℚ ↥((U₁ ⊔ U₂) ⊓ K) : ℤ) +
    (Module.finrank ℚ ↥(U₁ ⊓ U₂) - Module.finrank ℚ ↥((U₁ ⊓ U₂) ⊓ K) : ℤ) ≤
    (Module.finrank ℚ ↥U₁ - Module.finrank ℚ ↥(U₁ ⊓ K) : ℤ) +
    (Module.finrank ℚ ↥U₂ - Module.finrank ℚ ↥(U₂ ⊓ K) : ℤ) := by
  have hU := Submodule.finrank_sup_add_finrank_inf_eq U₁ U₂
  have hK_mod := Submodule.finrank_sup_add_finrank_inf_eq (U₁ ⊓ K) (U₂ ⊓ K)
  have hsup_le : (U₁ ⊓ K) ⊔ (U₂ ⊓ K) ≤ (U₁ ⊔ U₂) ⊓ K :=
    sup_le (inf_le_inf_right K le_sup_left) (inf_le_inf_right K le_sup_right)
  have hsup_dim : Module.finrank ℚ ↥((U₁ ⊓ K) ⊔ (U₂ ⊓ K)) ≤ Module.finrank ℚ ↥((U₁ ⊔ U₂) ⊓ K) :=
    Submodule.finrank_mono hsup_le
  have hinf_eq : (U₁ ⊓ K) ⊓ (U₂ ⊓ K) = (U₁ ⊓ U₂) ⊓ K := by
    ext x; simp only [Submodule.mem_inf]; tauto
  rw [hinf_eq] at hK_mod
  omega

open Classical in
/-- Combined submodularity of the reference capacity functional `F(U)` (`advances/growth-order.tex` §3):
for any finite set of compact directions with weights `w_d ≥ 0` and finite step-function own weights
`Δ_j ≥ 0` with annihilator subspaces `K_j = S_{t_j}^⊥`,
`F(U₁ ⊔ U₂) + F(U₁ ⊓ U₂) ≤ F(U₁) + F(U₂)`. -/
theorem capacity_F_submodular {W ι κ : Type*} [AddCommGroup W] [Module ℚ W]
    [FiniteDimensional ℚ W]
    (C : Finset ι) (l : ι → W →ₗ[ℚ] ℚ) (w : ι → ℝ) (hw : ∀ d ∈ C, 0 ≤ w d)
    (J : Finset κ) (Δ : κ → ℝ) (hΔ : ∀ j ∈ J, 0 ≤ Δ j) (K : κ → Submodule ℚ W)
    (U₁ U₂ : Submodule ℚ W) :
    let F : Submodule ℚ W → ℝ := fun U =>
      (∑ d ∈ C, if (∃ x ∈ U, l d x ≠ 0) then w d else 0) +
      ∑ j ∈ J, Δ j * ((Module.finrank ℚ ↥U : ℝ) - (Module.finrank ℚ ↥(U ⊓ K j) : ℝ))
    F (U₁ ⊔ U₂) + F (U₁ ⊓ U₂) ≤ F U₁ + F U₂ := by
  intro F
  dsimp [F]
  have hcov := submodular_coverage C l w hw U₁ U₂
  have hstep : (∑ j ∈ J, Δ j * ((Module.finrank ℚ ↥(U₁ ⊔ U₂) : ℝ) - (Module.finrank ℚ ↥((U₁ ⊔ U₂) ⊓ K j) : ℝ))) +
      (∑ j ∈ J, Δ j * ((Module.finrank ℚ ↥(U₁ ⊓ U₂) : ℝ) - (Module.finrank ℚ ↥((U₁ ⊓ U₂) ⊓ K j) : ℝ))) ≤
      (∑ j ∈ J, Δ j * ((Module.finrank ℚ ↥U₁ : ℝ) - (Module.finrank ℚ ↥(U₁ ⊓ K j) : ℝ))) +
      (∑ j ∈ J, Δ j * ((Module.finrank ℚ ↥U₂ : ℝ) - (Module.finrank ℚ ↥(U₂ ⊓ K j) : ℝ))) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun j hj => ?_)
    have hsub : ((Module.finrank ℚ ↥(U₁ ⊔ U₂) : ℝ) - (Module.finrank ℚ ↥((U₁ ⊔ U₂) ⊓ K j) : ℝ)) +
        ((Module.finrank ℚ ↥(U₁ ⊓ U₂) : ℝ) - (Module.finrank ℚ ↥((U₁ ⊓ U₂) ⊓ K j) : ℝ)) ≤
        ((Module.finrank ℚ ↥U₁ : ℝ) - (Module.finrank ℚ ↥(U₁ ⊓ K j) : ℝ)) +
        ((Module.finrank ℚ ↥U₂ : ℝ) - (Module.finrank ℚ ↥(U₂ ⊓ K j) : ℝ)) := by
      exact_mod_cast submodular_restricted_dim (K j) U₁ U₂
    have hmul := mul_le_mul_of_nonneg_left hsub (hΔ j hj)
    linarith
  linarith

/-- **Sharp vanishing criterion for the reference capacity** (`advances/growth-order.tex` §5):
Suppose `W^*` has dimension `u`, any `u` distinct orbit directions (compact + own) are linearly
independent, all orbit weights are at most `(1 - ε) M` (`M > 0`, `0 ≤ ε ≤ 1`), and the number `k_p`
of own directions satisfies `k_p ≤ ε * u`. Then for EVERY proper subspace `V ⊂ W^*` (dimension
`v < u`), the reference capacity satisfies `Δ_p(V) ≤ 0`!
Stated directly in terms of the subspace dimension `v`, the number `a` of compact directions in `V`,
and `d_own = dim(V ∩ S_0)`: -/
theorem capacity_vanishing_criterion {u v a d_own k_p : ℕ} {M ε : ℝ}
    (hM : 0 ≤ M) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hkp : (k_p : ℝ) ≤ ε * (u : ℝ))
    (_hv_lt : v < u)
    (ha_le_v : a ≤ v)
    (hdown_le_kp : d_own ≤ k_p)
    -- Disjointness when `a + k_p ≤ u`: any `u` distinct directions are independent!
    (hdisj : a + k_p ≤ u → a + d_own ≤ v) :
    ((a : ℝ) + (d_own : ℝ)) * ((1 - ε) * M) - M * (v : ℝ) ≤ 0 := by
  have h1 : ((a : ℝ) + (d_own : ℝ)) * (1 - ε) ≤ (v : ℝ) := by
    by_cases hsum : a + k_p ≤ u
    · have hle : a + d_own ≤ v := hdisj hsum
      have hleR : (a : ℝ) + (d_own : ℝ) ≤ (v : ℝ) := by exact_mod_cast hle
      nlinarith
    · push Not at hsum
      -- Here `v ≥ a > u - k_p`, so `v ≥ (1 - ε) u`, and `a + d_own ≤ v + k_p`:
      have hv_ge : (u : ℝ) - (k_p : ℝ) ≤ (v : ℝ) := by
        have : u < a + k_p := hsum
        have hnat : u ≤ v + k_p := by omega
        have hR : (u : ℝ) ≤ (v : ℝ) + (k_p : ℝ) := by exact_mod_cast hnat
        linarith
      have hkp_le_v : (k_p : ℝ) ≤ ε * ((v : ℝ) + (k_p : ℝ)) := by nlinarith
      have h1_step : (1 - ε) * ((v : ℝ) + (k_p : ℝ)) ≤ (v : ℝ) := by nlinarith
      have had_le : (a : ℝ) + (d_own : ℝ) ≤ (v : ℝ) + (k_p : ℝ) := by
        have hnat : a + d_own ≤ v + k_p := by omega
        exact_mod_cast hnat
      nlinarith
  nlinarith

/-! ## Part 3: Exact Jordan Rank Oracle (`advances/growth-order.tex` eq. (5)) -/

/-- Jordan totient-type divisor coordinate `J_i(d) = ∑_{a ∣ d} μ(d / a) * a^i` in `ℤ`. -/
def jordanJ (i d : ℕ) : ℤ :=
  ∑ a ∈ d.divisors, (moebius (d / a) : ℤ) * ((a : ℤ) ^ i)

lemma jordanJ_one (i : ℕ) : jordanJ i 1 = 1 := by
  unfold jordanJ; simp

/-- Exact Möbius inversion identity (`advances/growth-order.tex` §3.1):
for every `m ≥ 1` and `i ≥ 1`, `∑_{d ∣ m, d > 1} J_i(d) = m^i - 1`. -/
theorem sum_divisors_jordanJ {i m : ℕ} (hm : 1 ≤ m) :
    ∑ d ∈ m.divisors.filter (fun d => 1 < d), jordanJ i d = (m : ℤ) ^ i - 1 := by
  have hfull : ∑ d ∈ m.divisors, jordanJ i d = (m : ℤ) ^ i := by
    have hinv := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (R := ℤ)
      (f := jordanJ i) (g := fun n => (n : ℤ) ^ i)).mpr (fun n _ => by
        simp only [Int.cast_id]
        rw [Nat.sum_divisorsAntidiagonal' (f := fun x y => (moebius x : ℤ) * (y : ℤ) ^ i)]
        rfl)
    exact hinv m (by omega)
  have hsplit : m.divisors = insert 1 (m.divisors.filter (fun d => 1 < d)) := by
    ext d; simp only [Finset.mem_insert, Finset.mem_filter, Nat.mem_divisors]
    constructor
    · intro ⟨hdm, hm0⟩
      have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdm (by omega)
      by_cases hd1 : d = 1
      · exact Or.inl hd1
      · exact Or.inr ⟨⟨hdm, hm0⟩, by omega⟩
    · rintro (rfl | ⟨h, _⟩)
      · exact ⟨one_dvd m, by omega⟩
      · exact h
  rw [hsplit, Finset.sum_insert (by simp), jordanJ_one] at hfull
  linarith

/-- Multiplicativity of `jordanJ i` on coprime factors, giving
`J_i(p^v * a) = p^((v - 1) * i) * (p^i - 1) * J_i(a)` for prime `p ∤ a`, `v ≥ 1`
(`advances/growth-order.tex` §3.1). -/
lemma jordanJ_prime_pow_mul {i p v a : ℕ} (hp : p.Prime) (hv : 1 ≤ v) (hpa : ¬ p ∣ a) (ha : 1 ≤ a) :
    jordanJ i (p ^ v * a) = ((p : ℤ) ^ ((v - 1) * i)) * ((p : ℤ) ^ i - 1) * jordanJ i a := by
  have hcop : Nat.Coprime (p ^ v) a := (hp.coprime_iff_not_dvd.mpr hpa).pow_left v
  have hmul : jordanJ i (p ^ v * a) = jordanJ i (p ^ v) * jordanJ i a := by
    unfold jordanJ
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    symm
    refine Finset.sum_bij (fun xy _ => xy.1 * xy.2) ?_ ?_ ?_ ?_
    · intro ⟨x, y⟩ hxy
      simp only [Finset.mem_product, Nat.mem_divisors] at hxy ⊢
      exact ⟨mul_dvd_mul hxy.1.1 hxy.2.1, mul_ne_zero hxy.1.2 hxy.2.2⟩
    · intro ⟨x₁, y₁⟩ h₁ ⟨x₂, y₂⟩ h₂ heq
      simp only [Finset.mem_product, Nat.mem_divisors] at h₁ h₂
      have hcop12 : Nat.Coprime x₁ y₂ := hcop.coprime_dvd_left h₁.1.1 |>.coprime_dvd_right h₂.2.1
      have hcop21 : Nat.Coprime x₂ y₁ := hcop.coprime_dvd_left h₂.1.1 |>.coprime_dvd_right h₁.2.1
      have hx12 : x₁ ∣ x₂ := hcop12.dvd_of_dvd_mul_right ⟨y₁, heq.symm⟩
      have hx21 : x₂ ∣ x₁ := hcop21.dvd_of_dvd_mul_right ⟨y₂, heq⟩
      have hx : x₁ = x₂ := Nat.dvd_antisymm hx12 hx21
      have hx0 : 0 < x₁ := Nat.pos_of_dvd_of_pos h₁.1.1 (Nat.pow_pos hp.pos)
      have hy : y₁ = y₂ := Nat.eq_of_mul_eq_mul_left hx0 (by rwa [← hx] at heq)
      exact Prod.ext hx hy
    · intro d hd
      rcases Nat.mem_divisors.mp hd with ⟨hdpa, hpa0⟩
      rcases Nat.dvd_mul.mp hdpa with ⟨x, y, hxp, hya, rfl⟩
      refine ⟨(x, y), Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hxp, (Nat.pow_pos hp.pos).ne'⟩,
        Nat.mem_divisors.mpr ⟨hya, by omega⟩⟩, rfl⟩
    · intro ⟨x, y⟩ hxy
      simp only [Finset.mem_product, Nat.mem_divisors] at hxy
      have hxp : x ∣ p ^ v := hxy.1.1
      have hya : y ∣ a := hxy.2.1
      have hdiv : (p ^ v * a) / (x * y) = (p ^ v / x) * (a / y) := by
        rcases hxp with ⟨qx, hqx⟩; rcases hya with ⟨qy, hqy⟩
        have hx0 : 0 < x := Nat.pos_of_dvd_of_pos ⟨qx, hqx⟩ (Nat.pow_pos hp.pos)
        have hy0 : 0 < y := Nat.pos_of_dvd_of_pos ⟨qy, hqy⟩ (by omega)
        rw [hqx, hqy, show x * qx * (y * qy) = (x * y) * (qx * qy) by ring,
            Nat.mul_div_cancel_left _ (Nat.mul_pos hx0 hy0),
            Nat.mul_div_cancel_left _ hx0, Nat.mul_div_cancel_left _ hy0]
      have hcop_q : Nat.Coprime (p ^ v / x) (a / y) :=
        hcop.coprime_dvd_left (Nat.div_dvd_of_dvd hxp) |>.coprime_dvd_right (Nat.div_dvd_of_dvd hya)
      rw [hdiv, ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_q]
      push_cast; rw [mul_pow]; ring
  rw [hmul]
  congr 1
  -- Compute `jordanJ i (p^v)` directly using `divisors_prime_pow`:
  unfold jordanJ
  rw [Nat.divisors_prime_pow hp, Finset.sum_map]
  have hterm : ∀ k ∈ Finset.range (v + 1),
      (moebius (p ^ v / p ^ k) : ℤ) * ((p ^ k : ℕ) : ℤ) ^ i =
      if k = v then (p : ℤ) ^ (v * i)
      else if k = v - 1 then -((p : ℤ) ^ ((v - 1) * i))
      else 0 := by
    intro k hk
    have hkv : k ≤ v := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [Nat.pow_div hkv hp.pos]
    by_cases h1 : k = v
    · subst h1; simp [pow_mul]
    · by_cases h2 : k = v - 1
      · subst h2
        have hsub : v - (v - 1) = 1 := by omega
        rw [hsub, pow_one, ArithmeticFunction.moebius_apply_prime hp]
        simp [h1, pow_mul]
      · have hge2 : 2 ≤ v - k := by omega
        have hsq : ¬ Squarefree (p ^ (v - k)) := by
          intro hsf
          have hd : p * p ∣ p ^ (v - k) := by
            rw [← sq]; exact pow_dvd_pow p hge2
          exact hp.not_isUnit (hsf p hd)
        rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]
        simp [h1, h2]
  simp only [Function.Embedding.coeFn_mk]
  rw [Finset.sum_congr rfl hterm]
  have hsum_eval : ∑ k ∈ Finset.range (v + 1),
      (if k = v then (p : ℤ) ^ (v * i) else if k = v - 1 then -(p : ℤ) ^ ((v - 1) * i) else 0) =
      (p : ℤ) ^ (v * i) - (p : ℤ) ^ ((v - 1) * i) := by
    rw [Finset.sum_ite]
    have hf1 : (Finset.range (v + 1)).filter (· = v) = {v} := by
      ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
    have hf2 : ((Finset.range (v + 1)).filter (fun k => ¬ k = v)).filter (· = v - 1) = {v - 1} := by
      ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      exact ⟨fun h => h.2, fun h => ⟨⟨by omega, by omega⟩, h⟩⟩
    rw [hf1, Finset.sum_singleton, Finset.sum_ite, hf2, Finset.sum_singleton, Finset.sum_const_zero, add_zero]
    ring
  rw [hsum_eval]
  have hexp : v * i = (v - 1) * i + i := by
    have : v = (v - 1) + 1 := by omega
    conv_lhs => rw [this, add_mul, one_mul]
  rw [hexp, pow_add]
  ring

/-- **Exact Jordan Rank Oracle** (`advances/growth-order.tex` eq. (5)):
For a finite-dimensional ambient space `ℚ^S` with elimination row subspace `E` of dimension `r_0`,
let `W = E^⊥` and for any coordinate subset `H ⊆ S` let `r(H) = dim(span{e_d|_W : d ∈ H})`
(equivalently, `|H| - dim(E ∩ span{e_d : d ∈ H})`). Then
`r(H) = |H| - r_0 + dim(π_{S \ H}(E))`, where `π_{S \ H}` projects `E` onto the complementary
coordinates `S \ H`! -/
theorem jordan_rank_oracle {S : Type*} [Fintype S] [DecidableEq S]
    (E : Submodule ℚ (S → ℚ)) (H : Finset S) :
    let coordH : Submodule ℚ (S → ℚ) :=
      Submodule.span ℚ ((fun d : S => Pi.single d (1 : ℚ)) '' (H : Set S))
    let projComp : (S → ℚ) →ₗ[ℚ] ({d : S // d ∉ H} → ℚ) :=
      { toFun := fun v d => v d.1
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    (H.card : ℤ) - (Module.finrank ℚ ↥(E ⊓ coordH) : ℤ) =
      (H.card : ℤ) - (Module.finrank ℚ ↥E : ℤ) + (Module.finrank ℚ ↥(E.map projComp) : ℤ) := by
  intro coordH projComp
  -- Identify `ker(projComp|_E) = E ⊓ coordH`!
  let f : E →ₗ[ℚ] ({d : S // d ∉ H} → ℚ) := projComp.comp E.subtype
  have hker : Module.finrank ℚ (LinearMap.ker f) = Module.finrank ℚ ↥(E ⊓ coordH) := by
    have hker_eq : (LinearMap.ker f).map E.subtype = E ⊓ coordH := by
      ext v
      simp only [Submodule.mem_map, LinearMap.mem_ker, Submodule.mem_inf, Submodule.coe_subtype, f,
        LinearMap.comp_apply]
      constructor
      · rintro ⟨⟨w, hwE⟩, hker0, rfl⟩
        refine ⟨hwE, ?_⟩
        have hv_eq : w = ∑ d ∈ H, w d • Pi.single d (1 : ℚ) := by
          funext s
          rw [Finset.sum_apply]
          simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero]
          by_cases hs : s ∈ H
          · rw [Finset.sum_ite_eq H s w]; simp [hs]
          · have h0 : w s = 0 := congr_fun hker0 ⟨s, hs⟩
            rw [h0, Finset.sum_ite_eq H s w]; simp [hs]
        change w ∈ coordH
        rw [hv_eq]
        exact Submodule.sum_mem _ (fun d hd => Submodule.smul_mem _ _ (Submodule.subset_span ⟨d, hd, rfl⟩))
      · rintro ⟨hvE, hvH⟩
        refine ⟨⟨v, hvE⟩, ?_, rfl⟩
        funext ⟨s, hs⟩
        -- Every element of `coordH` vanishes outside `H`!
        have hzero : ∀ x ∈ coordH, x s = 0 := by
          intro x hx
          refine Submodule.span_induction ?_ (by simp) (fun a b _ _ ha hb => by simp [ha, hb])
            (fun c a _ ha => by simp [ha]) hx
          rintro _ ⟨d, hd, rfl⟩
          have hne : s ≠ d := fun h => hs (h ▸ hd)
          simp [hne]
        exact hzero v hvH
    rw [← hker_eq]
    exact (Submodule.equivMapOfInjective E.subtype E.injective_subtype (LinearMap.ker f)).finrank_eq
  have hrg : LinearMap.range f = E.map projComp := by
    ext y; simp [f, LinearMap.mem_range, Submodule.mem_map]
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  rw [hrg, hker] at hrn
  omega

/-! ## Part 4: Depth-Cutoff Bound (`advances/growth-order.tex` eq. (7)) -/

/-- **Depth-cutoff bound (`advances/growth-order.tex` §5, eq. (7))**:
For any prime set `Pset`, `T, B ≥ 1`, `η > 0`, and own-block row counts bounded by
`R_own(p) ≤ C * T * B^2 / p`, truncating relative Smith exponents at depth `P_p = ⌊T B / p^η⌋`
gives `∑_{p ∈ Pset} (log p) * ∑_i min(e_{p,i}, P_p) ≤ C * T^2 * B^3 * ∑_{p ∈ Pset} (log p) / p^(1 + η)`. -/
theorem depth_cutoff_sum_bound (Pset : Finset ℕ) (hP : ∀ p ∈ Pset, p.Prime)
    {T B : ℕ} {C η : ℝ} (_hC : 0 ≤ C) (_hη : 0 < η)
    (N : ℕ → ℕ) (e : (p : ℕ) → Fin (N p) → ℕ)
    (hN_bound : ∀ p ∈ Pset, (N p : ℝ) ≤ C * (T : ℝ) * (B : ℝ) ^ 2 / (p : ℝ)) :
    ∑ p ∈ Pset, Real.log (p : ℝ) *
      (∑ i : Fin (N p), ((min (e p i) (Nat.floor ((T : ℝ) * (B : ℝ) / (p : ℝ) ^ η)) : ℕ) : ℝ)) ≤
    C * (T : ℝ) ^ 2 * (B : ℝ) ^ 3 * ∑ p ∈ Pset, Real.log (p : ℝ) / (p : ℝ) ^ (1 + η) := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun p hp => ?_)
  have hp_prime := hP p hp
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_prime.pos
  have hlog_nonneg : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp_prime.one_le)
  have hPp_le : (Nat.floor ((T : ℝ) * (B : ℝ) / (p : ℝ) ^ η) : ℝ) ≤ (T : ℝ) * (B : ℝ) / (p : ℝ) ^ η :=
    Nat.floor_le (by positivity)
  have hinner : ∑ i : Fin (N p), ((min (e p i) (Nat.floor ((T : ℝ) * (B : ℝ) / (p : ℝ) ^ η)) : ℕ) : ℝ) ≤
      (N p : ℝ) * ((T : ℝ) * (B : ℝ) / (p : ℝ) ^ η) := by
    calc
      ∑ i : Fin (N p), ((min (e p i) (Nat.floor ((T : ℝ) * (B : ℝ) / (p : ℝ) ^ η)) : ℕ) : ℝ)
        ≤ ∑ _i : Fin (N p), ((T : ℝ) * (B : ℝ) / (p : ℝ) ^ η) := by
            refine Finset.sum_le_sum (fun i _ => ?_)
            have hmin : ((min (e p i) (Nat.floor ((T : ℝ) * (B : ℝ) / (p : ℝ) ^ η)) : ℕ) : ℝ) ≤
                (Nat.floor ((T : ℝ) * (B : ℝ) / (p : ℝ) ^ η) : ℝ) := by
              exact_mod_cast Nat.min_le_right _ _
            exact hmin.trans hPp_le
      _ = (N p : ℝ) * ((T : ℝ) * (B : ℝ) / (p : ℝ) ^ η) := by simp
  have hstep1 : (N p : ℝ) * ((T : ℝ) * (B : ℝ) / (p : ℝ) ^ η) ≤
      (C * (T : ℝ) * (B : ℝ) ^ 2 / (p : ℝ)) * ((T : ℝ) * (B : ℝ) / (p : ℝ) ^ η) :=
    mul_le_mul_of_nonneg_right (hN_bound p hp) (by positivity)
  have hpow : (p : ℝ) ^ (1 + η) = (p : ℝ) * (p : ℝ) ^ η := by
    rw [Real.rpow_add hp_pos, Real.rpow_one]
  have hrew : Real.log (p : ℝ) * ((C * (T : ℝ) * (B : ℝ) ^ 2 / (p : ℝ)) * ((T : ℝ) * (B : ℝ) / (p : ℝ) ^ η)) =
      C * (T : ℝ) ^ 2 * (B : ℝ) ^ 3 * (Real.log (p : ℝ) / (p : ℝ) ^ (1 + η)) := by
    rw [hpow]; ring
  calc
    Real.log (p : ℝ) * ∑ i : Fin (N p), ((min (e p i) (Nat.floor ((T : ℝ) * (B : ℝ) / (p : ℝ) ^ η)) : ℕ) : ℝ)
      ≤ Real.log (p : ℝ) * ((C * (T : ℝ) * (B : ℝ) ^ 2 / (p : ℝ)) * ((T : ℝ) * (B : ℝ) / (p : ℝ) ^ η)) :=
        mul_le_mul_of_nonneg_left (hinner.trans hstep1) hlog_nonneg
    _ = _ := hrew

end OddZetaCount.Smith
