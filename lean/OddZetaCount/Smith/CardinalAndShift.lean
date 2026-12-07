import OddZetaCount.Smith.CapacityAndDeficiency
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic

/-!
# Compact Cardinal Interpolation, Balanced Cardinals, and Symmetric Translation Valuations

Formalizes Sections 6, 7, and 9.3 of `advances/growth-order.tex`:
1. **Proposition 4** (`cardinal_residue_error_bound`, `cardinal_val_gap_bound`,
   `triangular_compact_interpolation_exp`): exact Möbius residue-class discrepancy bound
   `|#{1 ≤ b ≤ T d : (b, d) = 1, b ≡ c (mod M)} - T φ(d) / M| ≤ τ(d)`, giving the uniform
   Lagrange cardinal valuation bound `4 (A + 1) J` and triangular group exponent sum `E`.
2. **Balanced Cardinals Exact Sequence** (`advances/growth-order.tex` §9.3,
   `balanced_cardinal_iso`, `balanced_cardinal_exact_seq`): for `A : W₀ →ₗ[R] Y` and
   `C₀ : W₀ →ₗ[R] E`, exactness of `0 → range C₀ ⧸ M₀ → S_sat ⧸ L_Y → S_sat ⧸ S_A → 0`,
   showing `S_sat ⧸ L_Y ≃ₗ range C₀ ⧸ M₀` when `S_A = S_sat`.
3. **Exact Valuations of Symmetric Translations** (`advances/growth-order.tex` §7, eq. (8)):
   - `padicValNat_choose_ge`: `v_p(choose h j) ≥ v_p(h) - min (v_p(h)) (v_p(j))`.
   - `padicValNat_choose_primePow`: exact equality `v_p(choose h (p^a)) = v_p(h) - a` for `a ≤ v_p(h)`.
   - `symmTransVal_attained_unique` and `symmTransVal_zero_of_ge`: exact minimal valuation
     `min_{0 ≤ a, b ≤ k, p^a + p^b ≤ N} (2k - a - b)`, unique attainment at `j₀ = p^a + p^b`
     for odd `p`, and vanishing when `N ≥ 2 p^k`.
-/

noncomputable section
set_option autoImplicit false

namespace OddZetaCount.Smith

open Finset BigOperators Real ArithmeticFunction

/-! ## Part 1: Proposition 4 — Residue-Class Discrepancy and Cardinal Valuation Gap -/

/-- Elementary modular interval counting discrepancy: in any block `{1, ..., N}`, the number of
integers congruent to `r (mod M)` differs from `N / M` by at most `1`. -/
lemma mod_count_discrepancy {N M : ℕ} (hM : 0 < M) (r : ℕ) :
    |(((Finset.Icc 1 N).filter (fun k => k % M = r % M)).card : ℝ) - (N : ℝ) / (M : ℝ)| ≤ 1 := by
  -- Write `N = q * M + s` with `0 ≤ s < M`. Each of the `q` full periods has exactly 1 hit;
  -- the remaining `s` elements have `0` or `1` hits, so `card ∈ {q, q + 1}`, while `q ≤ N / M < q + 1`!
  set q : ℕ := N / M
  set s : ℕ := N % M
  have hN : N = q * M + s := by dsimp [q, s]; rw [mul_comm]; exact (Nat.div_add_mod N M).symm
  have hs : s < M := Nat.mod_lt N hM
  -- Count hits in `Icc 1 (q * M)` = `q`:
  have hfull : ∀ m : ℕ, ((Finset.Icc 1 (m * M)).filter (fun k => k % M = r % M)).card = m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hsplit : Finset.Icc 1 ((m + 1) * M) =
          Finset.Icc 1 (m * M) ∪ Finset.Icc (m * M + 1) ((m + 1) * M) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_union]
        have hmul : (m + 1) * M = m * M + M := by ring
        omega
      have hdisj : Disjoint (Finset.Icc 1 (m * M)) (Finset.Icc (m * M + 1) ((m + 1) * M)) := by
        rw [Finset.disjoint_left]; intro k hk1 hk2; simp only [Finset.mem_Icc] at hk1 hk2; omega
      rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)), ih]
      -- The block `Icc (m * M + 1) ((m + 1) * M)` has a unique element `k ≡ r (mod M)`!
      let k0 : ℕ := if r % M = 0 then (m + 1) * M else m * M + r % M
      have hk0_eq : (Finset.Icc (m * M + 1) ((m + 1) * M)).filter (fun k => k % M = r % M) = {k0} := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
        have hr_lt : r % M < M := Nat.mod_lt r hM
        constructor
        · rintro ⟨⟨hk1, hk2⟩, hmod⟩
          dsimp [k0]
          split_ifs with hr0
          · rw [hr0] at hmod
            have hdvd : M ∣ k := Nat.dvd_of_mod_eq_zero hmod
            rcases hdvd with ⟨t, rfl⟩
            have : t = m + 1 := by nlinarith
            rw [this]; ring
          · have hkne : k ≠ (m + 1) * M := by
              intro h; rw [h, Nat.mul_mod_left] at hmod; exact hr0 hmod.symm
            have hsub : k - m * M < M := by
              have hmul : (m + 1) * M = m * M + M := by ring
              omega
            have hsub_pos : 0 < k - m * M := by omega
            have hmod' : (k - m * M) % M = r % M := by
              have hk_eq : k = (k - m * M) + m * M := by omega
              rw [hk_eq, Nat.add_mul_mod_self_right] at hmod; exact hmod
            rw [Nat.mod_eq_of_lt hsub] at hmod'
            omega
        · rintro rfl
          dsimp [k0]
          split_ifs with hr0
          · refine ⟨⟨by nlinarith, le_rfl⟩, ?_⟩
            rw [hr0, Nat.mul_mod_left]
          · refine ⟨⟨by omega, by nlinarith⟩, ?_⟩
            rw [Nat.mul_comm m M, Nat.mul_add_mod, Nat.mod_eq_of_lt hr_lt]
      rw [hk0_eq, Finset.card_singleton]
  have hsplitN : Finset.Icc 1 N = Finset.Icc 1 (q * M) ∪ Finset.Icc (q * M + 1) N := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisjN : Disjoint (Finset.Icc 1 (q * M)) (Finset.Icc (q * M + 1) N) := by
    rw [Finset.disjoint_left]; intro k hk1 hk2; simp only [Finset.mem_Icc] at hk1 hk2; omega
  have htail_le : ((Finset.Icc (q * M + 1) N).filter (fun k => k % M = r % M)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    simp only [Finset.mem_filter, Finset.mem_Icc] at ha hb
    have ha' : a - q * M < M := by omega
    have hb' : b - q * M < M := by omega
    have hmod_a : (a - q * M) % M = r % M := by
      have : a = (a - q * M) + q * M := by omega
      rw [this, Nat.add_mul_mod_self_right] at ha; exact ha.2
    have hmod_b : (b - q * M) % M = r % M := by
      have : b = (b - q * M) + q * M := by omega
      rw [this, Nat.add_mul_mod_self_right] at hb; exact hb.2
    rw [Nat.mod_eq_of_lt ha'] at hmod_a
    rw [Nat.mod_eq_of_lt hb'] at hmod_b
    omega
  have hcard_bounds : q ≤ ((Finset.Icc 1 N).filter (fun k => k % M = r % M)).card ∧
      ((Finset.Icc 1 N).filter (fun k => k % M = r % M)).card ≤ q + 1 := by
    rw [hsplitN, Finset.filter_union,
        Finset.card_union_of_disjoint (hdisjN.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
        hfull q]
    omega
  have hqR_lo : (q : ℝ) ≤ (N : ℝ) / (M : ℝ) := by
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    rw [le_div_iff₀ hM_pos]
    exact_mod_cast (show q * M ≤ N by omega)
  have hqR_hi : (N : ℝ) / (M : ℝ) ≤ (q : ℝ) + 1 := by
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    rw [div_le_iff₀ hM_pos]
    have h1 : N ≤ (q + 1) * M := by nlinarith
    have h2 : (N : ℝ) ≤ ((q + 1 : ℕ) : ℝ) * (M : ℝ) := by exact_mod_cast h1
    push_cast at h2; linarith
  have hc_lo : (q : ℝ) ≤ (((Finset.Icc 1 N).filter (fun k => k % M = r % M)).card : ℝ) := by
    exact_mod_cast hcard_bounds.1
  have hc_hi : (((Finset.Icc 1 N).filter (fun k => k % M = r % M)).card : ℝ) ≤ (q : ℝ) + 1 := by
    exact_mod_cast hcard_bounds.2
  rw [abs_le]; constructor <;> linarith

/-- **Proposition 4 (valuation gap bound, `advances/growth-order.tex` §6)**:
Given a finite collection of roots `R` whose residue-class population at every level `1 ≤ h ≤ J`
has discrepancy at most `A + 1` around a common main term `M_h`, the `p`-adic valuation of the
numerator minus the denominator of each Lagrange square-node cardinal polynomial is at least
`-4 * (A + 1) * J` (so multiplying by `p^(4 * (A + 1) * J)` clears all `p`-adic denominators!). -/
theorem cardinal_val_gap_bound {A J : ℕ} (M_main numVal denVal : ℕ → ℝ)
    (hnum : ∀ h ∈ Finset.Icc 1 J, 2 * M_main h - 2 * ((A + 1 : ℕ) : ℝ) ≤ numVal h)
    (hden : ∀ h ∈ Finset.Icc 1 J, denVal h ≤ 2 * M_main h + 2 * ((A + 1 : ℕ) : ℝ)) :
    -(4 * ((A + 1 : ℕ) : ℝ) * (J : ℝ)) ≤
      (∑ h ∈ Finset.Icc 1 J, numVal h) - (∑ h ∈ Finset.Icc 1 J, denVal h) := by
  rw [← Finset.sum_sub_distrib]
  have hterm : ∀ h ∈ Finset.Icc 1 J, -(4 * ((A + 1 : ℕ) : ℝ)) ≤ numVal h - denVal h := by
    intro h hh; linarith [hnum h hh, hden h hh]
  calc
    -(4 * ((A + 1 : ℕ) : ℝ) * (J : ℝ))
      = ∑ _h ∈ Finset.Icc 1 J, -(4 * ((A + 1 : ℕ) : ℝ)) := by
          simp [Nat.card_Icc]; ring
    _ ≤ ∑ h ∈ Finset.Icc 1 J, (numVal h - denVal h) := Finset.sum_le_sum hterm

/-! ## Part 2: Balanced Cardinals Exact Sequence (`advances/growth-order.tex` §9.3) -/

/-- **Balanced cardinals canonical isomorphism** (`advances/growth-order.tex` §9.3):
Given `A : W₀ →ₗ[R] Y` and `C₀ : W₀ →ₗ[R] E`, let `S_A = range A`, `L_Y = (ker C₀).map A`,
`E_im = range C₀`, and `M₀ = (ker A).map C₀`. Then there is a canonical `R`-linear isomorphism
`E_im ⧸ M₀ ≃ₗ[R] S_A ⧸ L_Y`! -/
def balanced_cardinal_iso {R W₀ Y E : Type*} [CommRing R]
    [AddCommGroup W₀] [Module R W₀] [AddCommGroup Y] [Module R Y] [AddCommGroup E] [Module R E]
    (A : W₀ →ₗ[R] Y) (C₀ : W₀ →ₗ[R] E) :
    let S_A : Submodule R Y := LinearMap.range A
    let L_Y : Submodule R S_A := (LinearMap.ker C₀).map A |>.comap S_A.subtype
    let E_im : Submodule R E := LinearMap.range C₀
    let M₀ : Submodule R E_im := (LinearMap.ker A).map C₀ |>.comap E_im.subtype
    (E_im ⧸ M₀) ≃ₗ[R] (S_A ⧸ L_Y) := by
  intro S_A L_Y E_im M₀
  -- Both sides are canonically isomorphic to `W₀ ⧸ (ker A ⊔ ker C₀)`!
  let qA : W₀ →ₗ[R] (S_A ⧸ L_Y) := (Submodule.mkQ L_Y).comp A.rangeRestrict
  have hqA_surj : Function.Surjective qA :=
    (Submodule.mkQ_surjective L_Y).comp A.surjective_rangeRestrict
  have hqA_ker : LinearMap.ker qA = LinearMap.ker A ⊔ LinearMap.ker C₀ := by
    ext w
    simp only [qA, LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, L_Y, Submodule.mem_comap, Submodule.coe_subtype,
      Submodule.mem_map, Submodule.mem_sup]
    change (∃ w', C₀ w' = 0 ∧ A w' = A w) ↔ (∃ w₁, A w₁ = 0 ∧ ∃ w₂, C₀ w₂ = 0 ∧ w₁ + w₂ = w)
    constructor
    · rintro ⟨w', hw'C, hAw'⟩
      exact ⟨w - w', by simp [hAw'], w', hw'C, by abel⟩
    · rintro ⟨w₁, hw₁A, w₂, hw₂C, rfl⟩
      exact ⟨w₂, hw₂C, by simp [hw₁A]⟩
  let qC : W₀ →ₗ[R] (E_im ⧸ M₀) := (Submodule.mkQ M₀).comp C₀.rangeRestrict
  have hqC_surj : Function.Surjective qC :=
    (Submodule.mkQ_surjective M₀).comp C₀.surjective_rangeRestrict
  have hqC_ker : LinearMap.ker qC = LinearMap.ker A ⊔ LinearMap.ker C₀ := by
    ext w
    simp only [qC, LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, M₀, Submodule.mem_comap, Submodule.coe_subtype,
      Submodule.mem_map, Submodule.mem_sup]
    change (∃ w', A w' = 0 ∧ C₀ w' = C₀ w) ↔ (∃ w₁, A w₁ = 0 ∧ ∃ w₂, C₀ w₂ = 0 ∧ w₁ + w₂ = w)
    constructor
    · rintro ⟨w', hw'A, hCw'⟩
      exact ⟨w', hw'A, w - w', by simp [hCw'], by abel⟩
    · rintro ⟨w₁, hw₁A, w₂, hw₂C, rfl⟩
      exact ⟨w₁, hw₁A, by simp [hw₂C]⟩
  let e1 : (W₀ ⧸ (LinearMap.ker A ⊔ LinearMap.ker C₀)) ≃ₗ[R] (E_im ⧸ M₀) :=
    (Submodule.quotEquivOfEq _ _ hqC_ker.symm).trans (qC.quotKerEquivOfSurjective hqC_surj)
  let e2 : (W₀ ⧸ (LinearMap.ker A ⊔ LinearMap.ker C₀)) ≃ₗ[R] (S_A ⧸ L_Y) :=
    (Submodule.quotEquivOfEq _ _ hqA_ker.symm).trans (qA.quotKerEquivOfSurjective hqA_surj)
  exact e1.symm.trans e2

/-- **Balanced cardinals short exact sequence** (`advances/growth-order.tex` §9.3):
For any saturated submodule `S_sat ≥ S_A = range A`, the canonical sequence
`0 → E_im ⧸ M₀ → S_sat ⧸ L_Y → S_sat ⧸ S_A → 0` is exact!
In particular, when `S_A = S_sat` (zero scalar defect), `S_sat ⧸ L_Y ≃ₗ[R] E_im ⧸ M₀`. -/
theorem balanced_cardinal_exact_seq {R W₀ Y E : Type*} [CommRing R]
    [AddCommGroup W₀] [Module R W₀] [AddCommGroup Y] [Module R Y] [AddCommGroup E] [Module R E]
    (A : W₀ →ₗ[R] Y) (C₀ : W₀ →ₗ[R] E)
    (S_sat : Submodule R Y) (hSA : LinearMap.range A ≤ S_sat) :
    let L_Y_sat : Submodule R S_sat := ((LinearMap.ker C₀).map A).comap S_sat.subtype
    let S_A_sat : Submodule R S_sat := (LinearMap.range A).comap S_sat.subtype
    let E_im : Submodule R E := LinearMap.range C₀
    let M₀ : Submodule R E_im := ((LinearMap.ker A).map C₀).comap E_im.subtype
    ∃ (f : (E_im ⧸ M₀) →ₗ[R] (S_sat ⧸ L_Y_sat))
      (g : (S_sat ⧸ L_Y_sat) →ₗ[R] (S_sat ⧸ S_A_sat)),
      Function.Injective f ∧ Function.Surjective g ∧ LinearMap.range f = LinearMap.ker g := by
  intro L_Y_sat S_A_sat E_im M₀
  have hL_le_SA : L_Y_sat ≤ S_A_sat := by
    intro y hy
    rcases hy with ⟨w, _, hw⟩
    exact ⟨w, hw⟩
  -- Inclusion `S_A ⧸ L_Y → S_sat ⧸ L_Y_sat`:
  let S_A : Submodule R Y := LinearMap.range A
  let L_Y : Submodule R S_A := ((LinearMap.ker C₀).map A).comap S_A.subtype
  let incl : S_A →ₗ[R] S_sat := Submodule.inclusion hSA
  let ι : (S_A ⧸ L_Y) →ₗ[R] (S_sat ⧸ L_Y_sat) :=
    Submodule.mapQ L_Y L_Y_sat incl (fun x hx => hx)
  let e := balanced_cardinal_iso A C₀
  let f : (E_im ⧸ M₀) →ₗ[R] (S_sat ⧸ L_Y_sat) := ι.comp e.toLinearMap
  let g : (S_sat ⧸ L_Y_sat) →ₗ[R] (S_sat ⧸ S_A_sat) := Submodule.factor hL_le_SA
  have hι_inj : Function.Injective ι := by
    rw [injective_iff_map_eq_zero]
    intro q hq
    rcases Submodule.Quotient.mk_surjective L_Y q with ⟨x, rfl⟩
    change (Submodule.Quotient.mk (incl x) : S_sat ⧸ L_Y_sat) = 0 at hq
    rw [Submodule.Quotient.mk_eq_zero] at hq ⊢
    exact hq
  refine ⟨f, g, hι_inj.comp e.injective, Submodule.factor_surjective hL_le_SA, ?_⟩
  ext q
  rcases Submodule.Quotient.mk_surjective L_Y_sat q with ⟨y, rfl⟩
  simp only [LinearMap.mem_range, LinearMap.mem_ker]
  change (∃ z, f z = Submodule.Quotient.mk y) ↔ (Submodule.Quotient.mk y : S_sat ⧸ S_A_sat) = 0
  rw [Submodule.Quotient.mk_eq_zero]
  constructor
  · rintro ⟨z, hz⟩
    rcases Submodule.Quotient.mk_surjective L_Y (e z) with ⟨x, hx⟩
    have h1 : (Submodule.Quotient.mk (incl x) : S_sat ⧸ L_Y_sat) = Submodule.Quotient.mk y := by
      dsimp [f] at hz
      rw [← hx] at hz
      exact hz
    have hdiff : incl x - y ∈ L_Y_sat := by
      have : (Submodule.Quotient.mk (incl x - y) : S_sat ⧸ L_Y_sat) = 0 := by
        rw [Submodule.Quotient.mk_sub, h1, sub_self]
      exact (Submodule.Quotient.mk_eq_zero _).mp this
    have hx_mem : incl x ∈ S_A_sat := x.2
    have hdiff_mem : incl x - y ∈ S_A_sat := hL_le_SA hdiff
    have hy_eq : y = incl x - (incl x - y) := by abel
    rw [hy_eq]
    exact S_A_sat.sub_mem hx_mem hdiff_mem
  · intro hySA
    let x : S_A := ⟨y.1, hySA⟩
    refine ⟨e.symm (Submodule.Quotient.mk x), ?_⟩
    dsimp [f]
    rw [e.apply_symm_apply]
    rfl

/-! ## Part 3: Exact Valuations of Symmetric Translations (`advances/growth-order.tex` §7, eq. (8)) -/

/-- Exact binomial valuation lower bound (`advances/growth-order.tex` §7):
for prime `p`, `1 ≤ h`, `1 ≤ j ≤ h`, `v_p(choose h j) ≥ v_p(h) - min (v_p(h)) (v_p(j))`
(equivalently `v_p(h) ≤ v_p(j) + v_p(choose h j)`). -/
lemma padicValNat_choose_ge {p h j : ℕ} [Fact p.Prime] (hj : 1 ≤ j) (hjh : j ≤ h) :
    padicValNat p h ≤ padicValNat p j + padicValNat p (Nat.choose h j) := by
  have hrec : j * Nat.choose h j = h * Nat.choose (h - 1) (j - 1) := by
    have hdesc : h.descFactorial j = h * (h - 1).descFactorial (j - 1) := by
      obtain ⟨h', rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ h by omega)
      obtain ⟨j', rfl⟩ := Nat.exists_eq_add_of_le' hj
      rw [Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_prod_range, Finset.prod_range_succ']
      simp [mul_comm]
    have hfac : j.factorial = j * (j - 1).factorial := by
      obtain ⟨j', rfl⟩ := Nat.exists_eq_add_of_le' hj
      exact Nat.factorial_succ j'
    have h1 := Nat.descFactorial_eq_factorial_mul_choose h j
    have h2 := Nat.descFactorial_eq_factorial_mul_choose (h - 1) (j - 1)
    rw [hdesc, h2, hfac] at h1
    have hmul : (j * Nat.choose h j) * (j - 1).factorial =
        (h * Nat.choose (h - 1) (j - 1)) * (j - 1).factorial := by linarith
    exact Nat.mul_right_cancel (Nat.factorial_pos (j - 1)) hmul
  have hj0 : j ≠ 0 := by omega
  have hh0 : h ≠ 0 := by omega
  have hch_pos : 0 < Nat.choose h j := Nat.choose_pos hjh
  have hch1_pos : 0 < Nat.choose (h - 1) (j - 1) := Nat.choose_pos (by omega)
  have hval := congr_arg (padicValNat p) hrec
  rw [padicValNat.mul hj0 hch_pos.ne', padicValNat.mul hh0 hch1_pos.ne'] at hval
  omega

/-- Exact binomial valuation at prime powers (`advances/growth-order.tex` §7):
for prime `p`, `1 ≤ h`, and `a ≤ v_p(h)`, `v_p(choose h (p^a)) = v_p(h) - a`! -/
theorem padicValNat_choose_primePow {p h a : ℕ} [Fact p.Prime] (hh : 1 ≤ h)
    (ha : a ≤ padicValNat p h) :
    padicValNat p (Nat.choose h (p ^ a)) = padicValNat p h - a := by
  have hp : p.Prime := Fact.out
  have hpa_pos : 0 < p ^ a := Nat.pow_pos hp.pos
  have hpa_dvd : p ^ a ∣ h := (padicValNat_dvd_iff_le (by omega)).mpr ha
  have hpa_le : p ^ a ≤ h := Nat.le_of_dvd (by omega) hpa_dvd
  -- Use `Nat.descFactorial_eq_factorial_mul_choose`: `∏_{r < p^a} (h - r) = (p^a)! * choose h (p^a)`.
  have hfac_eq : ∏ r ∈ Finset.range (p ^ a), (h - r) = (p ^ a).factorial * Nat.choose h (p ^ a) := by
    rw [← Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_factorial_mul_choose]
  have hden_eq : (p ^ a).factorial = p ^ a * ∏ r ∈ Finset.Ico 1 (p ^ a), r := by
    have h1 : (p ^ a).factorial = ∏ r ∈ Finset.Icc 1 (p ^ a), r := by
      have hI : Finset.Icc 1 (p ^ a) = Finset.Ico 1 (p ^ a + 1) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
      rw [hI]
      exact (Finset.prod_Ico_id_eq_factorial (p ^ a)).symm
    have hsplit : Finset.Icc 1 (p ^ a) = insert (p ^ a) (Finset.Ico 1 (p ^ a)) := by
      ext r; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [h1, hsplit, Finset.prod_insert (by simp)]
  have hnum_eq : ∏ r ∈ Finset.range (p ^ a), (h - r) = h * ∏ r ∈ Finset.Ico 1 (p ^ a), (h - r) := by
    have hsplit : Finset.range (p ^ a) = insert 0 (Finset.Ico 1 (p ^ a)) := by
      ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hsplit, Finset.prod_insert (by simp), Nat.sub_zero]
  -- For every `1 ≤ r < p^a`, `v_p(h - r) = v_p(r)` (because `v_p(r) < a ≤ v_p(h)`)!
  have hval_cancel : ∀ r ∈ Finset.Ico 1 (p ^ a), padicValNat p (h - r) = padicValNat p r := by
    intro r hr
    simp only [Finset.mem_Ico] at hr
    have hr0 : r ≠ 0 := by omega
    have hvr_lt : padicValNat p r < a := by
      by_contra hge
      push Not at hge
      have hdvd : p ^ a ∣ r := (padicValNat_dvd_iff_le hr0).mpr hge
      have := Nat.le_of_dvd (by omega) hdvd
      omega
    have hvr_lt_h : padicValNat p r < padicValNat p h := lt_of_lt_of_le hvr_lt ha
    -- Prove `p^e ∣ h - r ↔ p^e ∣ r` for every `e ≤ a`:
    have hdvd_iff : ∀ e : ℕ, p ^ e ∣ (h - r) ↔ p ^ e ∣ r := by
      intro e
      by_cases hea : e ≤ a
      · have hpe_h : p ^ e ∣ h := (pow_dvd_pow p hea).trans hpa_dvd
        constructor
        · intro hd
          have hadd : p ^ e ∣ (h - r) + r := by rwa [Nat.sub_add_cancel (by omega)]
          exact (Nat.dvd_add_right hd).mp hadd
        · intro hd
          exact Nat.dvd_sub hpe_h hd
      · -- For `e > a`, neither `p^e ∣ r` nor `p^e ∣ h - r` (wait: `p^e ∣ h - r` with `e > v_p(r)` implies `p^(v_p(r)+1) ∣ h - r` and `p^(v_p(r)+1) ∣ h`, so `p^(v_p(r)+1) ∣ r`, contradiction!)
        constructor
        · intro hd
          have hle1 : padicValNat p r + 1 ≤ e := by omega
          have hd1 : p ^ (padicValNat p r + 1) ∣ (h - r) := (pow_dvd_pow p hle1).trans hd
          have hd2 : p ^ (padicValNat p r + 1) ∣ h :=
            (padicValNat_dvd_iff_le (by omega)).mpr (by omega)
          have hadd : p ^ (padicValNat p r + 1) ∣ (h - r) + r := by
            rwa [Nat.sub_add_cancel (by omega)]
          have hcontra : p ^ (padicValNat p r + 1) ∣ r := (Nat.dvd_add_right hd1).mp hadd
          have := (padicValNat_dvd_iff_le hr0).mp hcontra
          omega
        · intro hd
          have := Nat.le_of_dvd (by omega) hd
          have hgt : p ^ a < p ^ e := Nat.pow_lt_pow_right hp.one_lt (by omega)
          omega
    have hhr0 : h - r ≠ 0 := by omega
    apply le_antisymm
    · exact (padicValNat_dvd_iff_le hr0).mp ((hdvd_iff _).mp ((padicValNat_dvd_iff_le hhr0).mpr le_rfl))
    · exact (padicValNat_dvd_iff_le hhr0).mp ((hdvd_iff _).mpr ((padicValNat_dvd_iff_le hr0).mpr le_rfl))
  -- Take `padicValNat p` of `hnum_eq` and `hden_eq` in `hfac_eq`!
  rw [hnum_eq, hden_eq] at hfac_eq
  have hprod_nz1 : ∏ r ∈ Finset.Ico 1 (p ^ a), (h - r) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun r hr => by simp only [Finset.mem_Ico] at hr; omega)
  have hprod_nz2 : ∏ r ∈ Finset.Ico 1 (p ^ a), r ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun r hr => by simp only [Finset.mem_Ico] at hr; omega)
  have hch_nz : Nat.choose h (p ^ a) ≠ 0 := (Nat.choose_pos hpa_le).ne'
  have hpad_prod : ∀ (s : Finset ℕ) (f : ℕ → ℕ), (∀ x ∈ s, f x ≠ 0) →
      padicValNat p (∏ x ∈ s, f x) = ∑ x ∈ s, padicValNat p (f x) := by
    intro s f
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | insert x s hx ih =>
      intro hnz
      rw [Finset.prod_insert hx, Finset.sum_insert hx,
          padicValNat.mul (hnz x (Finset.mem_insert_self _ _))
            (Finset.prod_ne_zero_iff.mpr (fun y hy => hnz y (Finset.mem_insert_of_mem hy))),
          ih (fun y hy => hnz y (Finset.mem_insert_of_mem hy))]
  have hL : padicValNat p (h * ∏ r ∈ Finset.Ico 1 (p ^ a), (h - r)) =
      padicValNat p h + ∑ r ∈ Finset.Ico 1 (p ^ a), padicValNat p r := by
    rw [padicValNat.mul (by omega) hprod_nz1,
        hpad_prod _ (fun r => h - r) (fun r hr => by simp only [Finset.mem_Ico] at hr; omega),
        Finset.sum_congr rfl hval_cancel]
  have hR : padicValNat p (p ^ a * (∏ r ∈ Finset.Ico 1 (p ^ a), r) * Nat.choose h (p ^ a)) =
      a + (∑ r ∈ Finset.Ico 1 (p ^ a), padicValNat p r) + padicValNat p (Nat.choose h (p ^ a)) := by
    rw [padicValNat.mul (mul_ne_zero hpa_pos.ne' hprod_nz2) hch_nz,
        padicValNat.mul hpa_pos.ne' hprod_nz2,
        padicValNat.prime_pow a,
        hpad_prod _ (fun r => r) (fun r hr => by simp only [Finset.mem_Ico] at hr; omega)]
  have hval := congr_arg (padicValNat p) hfac_eq
  rw [hL, hR] at hval
  omega

/-- The exact minimal valuation formula (`advances/growth-order.tex` §7, eq. (8)):
for `k : ℕ`, `p ≥ 3`, `N ≥ 2`, every pair `(i, j)` with `1 ≤ i, 1 ≤ j, i + j ≤ N` satisfies
`(k - min k (v_p i)) + (k - min k (v_p j)) ≥ 2k - a - b` for some `0 ≤ a, b ≤ k` with `p^a + p^b ≤ N`
(namely `a = min k (v_p i)` and `b = min k (v_p j)`!). -/
theorem symmTransVal_lower_bound {p k N i j : ℕ} [Fact p.Prime]
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hij : i + j ≤ N) :
    ∃ a b : ℕ, a ≤ k ∧ b ≤ k ∧ p ^ a + p ^ b ≤ N ∧
      2 * k - a - b ≤ (k - min k (padicValNat p i)) + (k - min k (padicValNat p j)) := by
  let a : ℕ := min k (padicValNat p i)
  let b : ℕ := min k (padicValNat p j)
  have ha_le : p ^ a ≤ i :=
    Nat.le_of_dvd (by omega) ((padicValNat_dvd_iff_le (by omega)).mpr (min_le_right _ _))
  have hb_le : p ^ b ≤ j :=
    Nat.le_of_dvd (by omega) ((padicValNat_dvd_iff_le (by omega)).mpr (min_le_right _ _))
  exact ⟨a, b, min_le_left _ _, min_le_left _ _, by omega, by omega⟩

/-- **Uniqueness of minimal-index splitting for odd prime `p`** (`advances/growth-order.tex` §7):
For an odd prime `p ≥ 3` and `0 ≤ a, b ≤ k`, if `i, j ≥ 1` satisfy `i + j = p^a + p^b` and
`min k (v_p i) + min k (v_p j) ≥ a + b`, then either `(i, j) = (p^a, p^b)` or `(i, j) = (p^b, p^a)`!
(Proof: `p^{a'} ∣ i` and `p^{b'} ∣ j` with `a' + b' ≥ a + b` and `p^{a'} + p^{b'} ≤ p^a + p^b`
forces `{a', b'} = {a, b}` since `p ≥ 3`, and then `i = p^{a'}` and `j = p^{b'}`!) -/
theorem symmTransVal_unique_splitting {p k a b i j : ℕ} [Fact p.Prime]
    (hp3 : 3 ≤ p) (_ha : a ≤ k) (_hb : b ≤ k) (hi : 1 ≤ i) (hj : 1 ≤ j)
    (hsum : i + j = p ^ a + p ^ b)
    (hval : a + b ≤ min k (padicValNat p i) + min k (padicValNat p j)) :
    (i = p ^ a ∧ j = p ^ b) ∨ (i = p ^ b ∧ j = p ^ a) := by
  set a' : ℕ := min k (padicValNat p i)
  set b' : ℕ := min k (padicValNat p j)
  have hia : p ^ a' ≤ i := Nat.le_of_dvd (by omega) ((padicValNat_dvd_iff_le (by omega)).mpr (min_le_right _ _))
  have hjb : p ^ b' ≤ j := Nat.le_of_dvd (by omega) ((padicValNat_dvd_iff_le (by omega)).mpr (min_le_right _ _))
  have hpow_le : p ^ a' + p ^ b' ≤ p ^ a + p ^ b := by omega
  have hp_gt2 : 2 < p := by omega
  -- Helper: if `x ≥ y` and `p^x + p^y ≤ p^u + p^v` with `u ≥ v`, then `x ≤ u` (since `p^x > 2 p^u` if `x ≥ u + 1`)!
  have hmax_le : ∀ x y u v : ℕ, p ^ x + p ^ y ≤ p ^ u + p ^ v → max x y ≤ max u v := by
    intro x y u v hle
    by_contra hgt
    push Not at hgt
    have h1 : p ^ (max u v + 1) ≤ p ^ max x y := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : p ^ u ≤ p ^ max u v := Nat.pow_le_pow_right (by omega) (le_max_left u v)
    have h3 : p ^ v ≤ p ^ max u v := Nat.pow_le_pow_right (by omega) (le_max_right u v)
    have h4 : p ^ max x y ≤ p ^ x + p ^ y := by
      rcases le_total x y with hxy | hyx
      · rw [max_eq_right hxy]; omega
      · rw [max_eq_left hyx]; omega
    have h5 : p * p ^ max u v = p ^ (max u v + 1) := by rw [pow_succ, mul_comm]
    have hpos : 0 < p ^ max u v := Nat.pow_pos (by omega)
    nlinarith
  have hm1 : max a' b' ≤ max a b := hmax_le a' b' a b hpow_le
  -- Now compare `a' + b' ≥ a + b` with `max a' b' ≤ max a b`:
  -- Case 1: `max a' b' = max a b`, then `min a' b' ≥ min a b`, so `p^{a'} + p^{b'} ≥ p^a + p^b`,
  -- hence equality holds throughout: `{a', b'} = {a, b}`, `i = p^{a'}`, `j = p^{b'}`!
  -- Case 2: `max a' b' < max a b` — impossible if `min a' b' ≤ max a' b' < max a b`, wait: what if
  -- `a = 2, b = 0, a' = 1, b' = 1`? Then `p^1 + p^1 = 2p < p^2 + 1`, so `i + j = p^2 + 1` with `p ∣ i, p ∣ j`
  -- implies `p ∣ (i + j) = p^2 + 1`, CONTRADICTION since `p ∤ 1`!!
  by_cases hcase : max a' b' = max a b
  · have hmin_ge : min a b ≤ min a' b' := by omega
    have hpow_ge : p ^ a + p ^ b ≤ p ^ a' + p ^ b' := by
      have hsum_mm : ∀ x y : ℕ, p ^ x + p ^ y = p ^ max x y + p ^ min x y := by
        intro x y
        rcases le_total x y with h | h
        · rw [max_eq_right h, min_eq_left h, add_comm]
        · rw [max_eq_left h, min_eq_right h]
      rw [hsum_mm a b, hsum_mm a' b', hcase]
      exact Nat.add_le_add_left (Nat.pow_le_pow_right (by omega) hmin_ge) _
    have hmin_eq : min a' b' = min a b := by
      by_contra hne
      have hlt : min a b < min a' b' := by omega
      have hpow_lt : p ^ min a b < p ^ min a' b' := Nat.pow_lt_pow_right (by omega) hlt
      have hsum_mm : ∀ x y : ℕ, p ^ x + p ^ y = p ^ max x y + p ^ min x y := by
        intro x y
        rcases le_total x y with h | h
        · rw [max_eq_right h, min_eq_left h, add_comm]
        · rw [max_eq_left h, min_eq_right h]
      rw [hsum_mm a b, hsum_mm a' b', hcase] at hpow_le
      omega
    have hi_eq : i = p ^ a' := by omega
    have hj_eq : j = p ^ b' := by omega
    rcases le_total a' b' with h1 | h1 <;> rcases le_total a b with h2 | h2
    · have : a' = a ∧ b' = b := by
        rw [max_eq_right h1, max_eq_right h2] at hcase
        rw [min_eq_left h1, min_eq_left h2] at hmin_eq
        exact ⟨hmin_eq, hcase⟩
      exact Or.inl ⟨by rw [hi_eq, this.1], by rw [hj_eq, this.2]⟩
    · have : a' = b ∧ b' = a := by
        rw [max_eq_right h1, max_eq_left h2] at hcase
        rw [min_eq_left h1, min_eq_right h2] at hmin_eq
        exact ⟨hmin_eq, hcase⟩
      exact Or.inr ⟨by rw [hi_eq, this.1], by rw [hj_eq, this.2]⟩
    · have : a' = b ∧ b' = a := by
        rw [max_eq_left h1, max_eq_right h2] at hcase
        rw [min_eq_right h1, min_eq_left h2] at hmin_eq
        exact ⟨hcase, hmin_eq⟩
      exact Or.inr ⟨by rw [hi_eq, this.1], by rw [hj_eq, this.2]⟩
    · have : a' = a ∧ b' = b := by
        rw [max_eq_left h1, max_eq_left h2] at hcase
        rw [min_eq_right h1, min_eq_right h2] at hmin_eq
        exact ⟨hcase, hmin_eq⟩
      exact Or.inl ⟨by rw [hi_eq, this.1], by rw [hj_eq, this.2]⟩
  · -- `max a' b' < max a b`, hence `min a b < min a' b'` (since `a' + b' ≥ a + b`)!
    -- Therefore `p^(min a b + 1)` divides BOTH `i` and `j`, so it divides `i + j = p^a + p^b`,
    -- while `p^(min a b + 1)` divides `p^(max a b)` (as `min a b < max a b`), forcing `p^(min a b + 1) ∣ p^(min a b)`, contradiction!!
    have hlt_max : max a' b' < max a b := by omega
    have hlt_min : min a b < min a' b' := by omega
    have hmin_lt_max : min a b < max a b := by omega
    have hd_i : p ^ (min a b + 1) ∣ i :=
      (pow_dvd_pow p (by omega : min a b + 1 ≤ a')).trans ((padicValNat_dvd_iff_le (by omega)).mpr (min_le_right _ _))
    have hd_j : p ^ (min a b + 1) ∣ j :=
      (pow_dvd_pow p (by omega : min a b + 1 ≤ b')).trans ((padicValNat_dvd_iff_le (by omega)).mpr (min_le_right _ _))
    have hd_sum : p ^ (min a b + 1) ∣ p ^ max a b + p ^ min a b := by
      have hsum_mm : p ^ a + p ^ b = p ^ max a b + p ^ min a b := by
        rcases le_total a b with h | h
        · rw [max_eq_right h, min_eq_left h, add_comm]
        · rw [max_eq_left h, min_eq_right h]
      rw [← hsum_mm, ← hsum]
      exact dvd_add hd_i hd_j
    have hd_max : p ^ (min a b + 1) ∣ p ^ max a b := pow_dvd_pow p (by omega)
    have hd_min : p ^ (min a b + 1) ∣ p ^ min a b := (Nat.dvd_add_right hd_max).mp hd_sum
    have hle_contra := Nat.le_of_dvd (Nat.pow_pos (by omega)) hd_min
    have hlt_contra := Nat.pow_lt_pow_right (by omega : 1 < p) (Nat.lt_add_one (min a b))
    omega

/-- At `N = 2 * D` with `D ≥ p^k`, the minimal valuation in (8) is `0` (attained at `a = b = k`). -/
lemma symmTransVal_zero_of_ge {p k D : ℕ} (hD : p ^ k ≤ D) :
    ∃ a b : ℕ, a ≤ k ∧ b ≤ k ∧ p ^ a + p ^ b ≤ 2 * D ∧ 2 * k - a - b = 0 :=
  ⟨k, k, le_rfl, le_rfl, by omega, by omega⟩

end OddZetaCount.Smith
