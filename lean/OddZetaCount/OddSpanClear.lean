import OddZetaCount.OddSpanReflection

/-!
# Clearing a common denominator on odd-span orbits

This is the odd-span counterpart of the project's Integerization lemma.
The regrouping and rational-part calculations below adapt that proof.
Here the polynomial input is arbitrary subject to its local expansions,
the degree bound, antisymmetry and the two finite sets of linear conditions.
The multiplier is uniform over the orbit set, all numerators and all n.
-/

noncomputable section
set_option autoImplicit false
namespace OddZetaCount.FixedSpan
open Finset BigOperators Polynomial Filter

def orbitTerm (n s : ℕ) (Q : ℚ[X]) (x : ℝ) : ℝ :=
  commonKernel n s x * (Q.map (algebraMap ℚ ℝ)).eval x

def orbitRow (n s : ℕ) (Bset : Finset ℕ) (Θ : ℕ → Finset ℚ) (N : ℕ → ℚ[X]) : ℝ :=
  ∑ b ∈ Bset, ∑ θ ∈ Θ b, ∑' ν : ℕ, orbitTerm n s (N b) ((ν : ℝ) + (θ : ℝ))

lemma sum_by_orbit (Bset : Finset ℕ) (Θ : ℕ → Finset ℚ) (f : ℕ → ℚ → ℝ) :
    ∑ b ∈ Bset, ∑ θ ∈ Θ b, f b θ =
      ∑ θ ∈ Bset.biUnion Θ, ∑ b ∈ Bset.filter (fun b => θ ∈ Θ b), f b θ := by
  set U := Bset.biUnion Θ
  have h1 : ∀ b ∈ Bset, ∑ θ ∈ Θ b, f b θ =
      ∑ θ ∈ U, if θ ∈ Θ b then f b θ else 0 := by
    intro b hb
    rw [← Finset.sum_filter]
    apply Finset.sum_congr
    · ext θ
      simp only [Finset.mem_filter, U, Finset.mem_biUnion]
      exact ⟨fun h => ⟨⟨b, hb, h⟩, h⟩, fun h => h.2⟩
    · intro _ _; rfl
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro θ _
  rw [Finset.sum_filter]

theorem integerization_oddSpan (s : ℕ) (hs_odd : Odd s) (hs3 : 3 ≤ s)
    (I : Finset ℕ)
    (hI_covers : ∀ i ∈ oddIndicesUpTo s, Irrational (zetaNat i) → i ∈ I) :
    ∃ A_s : ℕ, 0 < A_s ∧
      ∀ n : ℕ, Odd n →
        ∀ (Bset : Finset ℕ) (Θ : ℕ → Finset ℚ) (J : ℕ → ℕ → ℤ)
          (N : ℕ → ℚ[X]),
        (∀ b ∈ Bset, ∀ θ ∈ Θ b, (0 : ℚ) < θ ∧ θ ≤ 1) →
        (∀ b ∈ Bset, ∀ i ∈ Finset.Icc 2 s,
          ∑ θ ∈ Θ b, hurwitzZetaNat i (θ : ℝ) = (J i b : ℝ) * zetaNat i) →
        (∀ b ∈ Bset, N b = 0 ∨ (N b).natDegree + 2 ≤ (n + 1) * s) →
        (∀ b ∈ Bset, (N b).comp (C (-(n : ℚ)) - X) = -N b) →
        (∀ b ∈ Bset, ∀ k ≤ n, IsDnIntegral n ((N b).comp (X - C (k : ℚ)))) →
        (∀ i ∈ I, ∑ b ∈ Bset, C (J i b : ℚ) * N b = 0) →
        (∀ θ ∈ Bset.biUnion Θ, θ < 1 → ∀ k ∈ Finset.Icc 1 n,
          (aggregatePoly Bset Θ N θ).eval (-(k : ℚ) + θ) = 0) →
        ∃ z : ℤ, (A_s : ℝ) * (lcmUpTo n : ℝ) ^ s * orbitRow n s Bset Θ N = (z : ℝ) := by
  set R_idx : Finset ℕ := (oddIndicesUpTo s).filter (fun i => i ∉ I)
  have hrat : ∀ i ∈ R_idx, ∃ q : ℚ, (q : ℝ) = zetaNat i := by
    intro i hi
    simp only [R_idx, Finset.mem_filter] at hi
    have hnot : ¬ Irrational (zetaNat i) := fun hirr => hi.2 (hI_covers i hi.1 hirr)
    rw [Irrational, Set.mem_range, not_exists, not_forall] at hnot
    push Not at hnot
    exact hnot
  choose qVal hqVal using fun (i : R_idx) => hrat i.1 i.2
  let A_s : ℕ := ∏ i : R_idx, (qVal i).den
  have hAs_pos : 0 < A_s := Finset.prod_pos (fun i _ => (qVal i).pos)
  have hAs_clears : ∀ i ∈ R_idx, ∃ z : ℤ, (A_s : ℝ) * zetaNat i = (z : ℝ) := by
    intro i hi
    let idx : R_idx := ⟨i, hi⟩
    have hdvd : (qVal idx).den ∣ A_s := Finset.dvd_prod_of_mem _ (Finset.mem_univ idx)
    rcases hdvd with ⟨m, hm⟩
    refine ⟨(qVal idx).num * (m : ℤ), ?_⟩
    rw [← hqVal idx]
    have hq : ((qVal idx : ℚ) : ℝ) = ((qVal idx).num : ℝ) / ((qVal idx).den : ℝ) := by
      exact_mod_cast (Rat.num_div_den (qVal idx)).symm
    have hden_ne : ((qVal idx).den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (qVal idx).pos.ne'
    rw [hq, hm]
    push_cast
    field_simp
  refine ⟨A_s, hAs_pos, ?_⟩
  intro n hn Bset Θ J N hΘ_range hHurwitz hdegN hNsym hNint hElim hCentral
  have hs2 : 2 ≤ s := by omega
  have hs0 : 0 < s := by omega
  have hNlt : ∀ b ∈ Bset, N b = 0 ∨ (N b).natDegree < (n + 1) * s := by
    intro b hb
    rcases hdegN b hb with h | h
    · exact Or.inl h
    · exact Or.inr (by omega)
  have hLF_eq : orbitRow n s Bset Θ N =
      (∑ i ∈ Finset.Icc 2 s,
        (∑ b ∈ Bset, (J i b : ℝ) * ∑ k ∈ Finset.range (n + 1), (pfCoeff n s (N b) k i : ℝ)) *
          zetaNat i) -
      ∑ b ∈ Bset, ∑ θ ∈ Θ b, ∑ k ∈ Finset.range (n + 1), ∑ l ∈ Finset.range k,
        ∑ i ∈ Finset.Icc 1 s, (pfCoeff n s (N b) k i : ℝ) / ((l : ℝ) + (θ : ℝ)) ^ i := by
    unfold orbitRow
    have hsum1 : ∑ b ∈ Bset, ∑ θ ∈ Θ b,
        (∑' ν : ℕ, orbitTerm n s (N b) ((ν : ℝ) + θ)) =
        (∑ b ∈ Bset, ∑ θ ∈ Θ b, ∑ i ∈ Finset.Icc 2 s,
          (∑ k ∈ Finset.range (n + 1), (pfCoeff n s (N b) k i : ℝ)) * hurwitzZetaNat i (θ : ℝ)) -
        ∑ b ∈ Bset, ∑ θ ∈ Θ b, ∑ k ∈ Finset.range (n + 1), ∑ l ∈ Finset.range k,
          ∑ i ∈ Finset.Icc 1 s, (pfCoeff n s (N b) k i : ℝ) / ((l : ℝ) + (θ : ℝ)) ^ i := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun b hb => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun θ hθ => ?_
      have hθR : (0 : ℝ) < (θ : ℝ) := by exact_mod_cast (hΘ_range b hb θ hθ).1
      exact (hasSum_orbit_partialFrac hs2 (hdegN b hb) hθR).tsum_eq
    rw [hsum1]
    congr 1
    calc
      ∑ b ∈ Bset, ∑ θ ∈ Θ b, ∑ i ∈ Finset.Icc 2 s,
          (∑ k ∈ Finset.range (n + 1), (pfCoeff n s (N b) k i : ℝ)) * hurwitzZetaNat i (θ : ℝ)
        = ∑ b ∈ Bset, ∑ i ∈ Finset.Icc 2 s,
            (∑ k ∈ Finset.range (n + 1), (pfCoeff n s (N b) k i : ℝ)) *
              (∑ θ ∈ Θ b, hurwitzZetaNat i (θ : ℝ)) := by
            apply Finset.sum_congr rfl; intro b _
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro i _
            rw [Finset.mul_sum]
      _ = ∑ b ∈ Bset, ∑ i ∈ Finset.Icc 2 s,
            ((J i b : ℝ) * ∑ k ∈ Finset.range (n + 1), (pfCoeff n s (N b) k i : ℝ)) * zetaNat i := by
            apply Finset.sum_congr rfl; intro b hb
            apply Finset.sum_congr rfl; intro i hi
            rw [hHurwitz b hb i hi]; ring
      _ = ∑ i ∈ Finset.Icc 2 s,
            (∑ b ∈ Bset, (J i b : ℝ) * ∑ k ∈ Finset.range (n + 1), (pfCoeff n s (N b) k i : ℝ)) *
              zetaNat i := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro i _
            rw [Finset.sum_mul]
  have hzeta_int : ∃ z₁ : ℤ, (z₁ : ℝ) =
      (A_s : ℝ) * (lcmUpTo n : ℝ) ^ s *
        ∑ i ∈ Finset.Icc 2 s,
          (∑ b ∈ Bset, (J i b : ℝ) * ∑ k ∈ Finset.range (n + 1), (pfCoeff n s (N b) k i : ℝ)) *
            zetaNat i := by
    have hterm_int : ∀ i ∈ Finset.Icc 2 s, ∃ zi : ℤ, (zi : ℝ) =
        (A_s : ℝ) * (lcmUpTo n : ℝ) ^ s *
          ((∑ b ∈ Bset, (J i b : ℝ) * ∑ k ∈ Finset.range (n + 1), (pfCoeff n s (N b) k i : ℝ)) *
            zetaNat i) := by
      intro i hi
      simp only [Finset.mem_Icc] at hi
      by_cases hieven : Even i
      · refine ⟨0, ?_⟩
        have h0 : ∀ b ∈ Bset, ∑ k ∈ Finset.range (n + 1), (pfCoeff n s (N b) k i : ℝ) = 0 := by
          intro b hb
          exact_mod_cast pfCoeff_even_sum_zero_oddSpan hn hs_odd (hNsym b hb)
            (Finset.mem_Icc.mpr ⟨by omega, hi.2⟩) hieven
        have hsum0 : ∑ b ∈ Bset, (J i b : ℝ) * ∑ k ∈ Finset.range (n + 1), (pfCoeff n s (N b) k i : ℝ) = 0 :=
          Finset.sum_eq_zero (fun b hb => by rw [h0 b hb, mul_zero])
        rw [hsum0, zero_mul, mul_zero, Int.cast_zero]
      · have hodd : Odd i := Nat.not_even_iff_odd.mp hieven
        have hi3 : 3 ≤ i := by
          rcases hodd with ⟨m, rfl⟩
          omega
        have hi_mem : i ∈ oddIndicesUpTo s := by
          simp only [oddIndicesUpTo, Finset.mem_filter, Finset.mem_Icc]
          exact ⟨⟨hi3, hi.2⟩, hodd⟩
        by_cases hiI : i ∈ I
        · refine ⟨0, ?_⟩
          have hsumN0 := hElim i hiI
          have hcoeff0 : ∑ b ∈ Bset, (J i b : ℝ) * ∑ k ∈ Finset.range (n + 1), (pfCoeff n s (N b) k i : ℝ) = 0 := by
            have hQ0 : ∑ b ∈ Bset, (J i b : ℚ) * ∑ k ∈ Finset.range (n + 1), pfCoeff n s (N b) k i = 0 := by
              have hswap : ∑ b ∈ Bset, (J i b : ℚ) * ∑ k ∈ Finset.range (n + 1), pfCoeff n s (N b) k i =
                  ∑ k ∈ Finset.range (n + 1), pfCoeff n s (∑ b ∈ Bset, Polynomial.C (J i b : ℚ) * N b) k i := by
                simp_rw [Finset.mul_sum]
                rw [Finset.sum_comm]
                apply Finset.sum_congr rfl
                intro k _
                rw [pfCoeff_sum]
                apply Finset.sum_congr rfl
                intro b _
                rw [pfCoeff_C_mul]
              rw [hswap, hsumN0]
              simp [pfCoeff, laurentPart]
            exact_mod_cast hQ0
          rw [hcoeff0, zero_mul, mul_zero, Int.cast_zero]
        · have hiR : i ∈ R_idx := Finset.mem_filter.mpr ⟨hi_mem, hiI⟩
          rcases hAs_clears i hiR with ⟨zZeta, hzZeta⟩
          have hbk_int : ∀ b ∈ Bset, ∀ k ∈ Finset.range (n + 1),
              ∃ c : ℤ, (lcmUpTo n : ℝ) ^ s * ((J i b : ℝ) * (pfCoeff n s (N b) k i : ℝ)) = (c : ℝ) := by
            intro b hb k hk
            have hkle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
            rcases pfCoeff_dn_integral hkle (hNint b hb k hkle) (i := i) with ⟨c0, hc0⟩
            refine ⟨(J i b) * (lcmUpTo n : ℤ) ^ i * c0, ?_⟩
            have hc0R : (lcmUpTo n : ℝ) ^ (s - i) * (pfCoeff n s (N b) k i : ℝ) = (c0 : ℝ) := by
              exact_mod_cast hc0
            have hpow : (lcmUpTo n : ℝ) ^ s = (lcmUpTo n : ℝ) ^ i * (lcmUpTo n : ℝ) ^ (s - i) := by
              rw [← pow_add, Nat.add_sub_cancel' hi.2]
            push_cast
            rw [hpow]
            calc
              (lcmUpTo n : ℝ) ^ i * (lcmUpTo n : ℝ) ^ (s - i) * ((J i b : ℝ) * (pfCoeff n s (N b) k i : ℝ))
                = (J i b : ℝ) * (lcmUpTo n : ℝ) ^ i * ((lcmUpTo n : ℝ) ^ (s - i) * (pfCoeff n s (N b) k i : ℝ)) := by ring
              _ = (J i b : ℝ) * (lcmUpTo n : ℝ) ^ i * (c0 : ℝ) := by rw [hc0R]
          choose cbk hcbk using fun (b : Bset) (k : Finset.range (n + 1)) => hbk_int b.1 b.2 k.1 k.2
          refine ⟨(∑ b : Bset, ∑ k : Finset.range (n + 1), cbk b k) * zZeta, ?_⟩
          have hsum_eq : (lcmUpTo n : ℝ) ^ s *
              (∑ b ∈ Bset, (J i b : ℝ) * ∑ k ∈ Finset.range (n + 1), (pfCoeff n s (N b) k i : ℝ)) =
              ((∑ b : Bset, ∑ k : Finset.range (n + 1), cbk b k : ℤ) : ℝ) := by
            rw [Finset.mul_sum]
            push_cast
            rw [← Finset.sum_attach Bset]
            apply Finset.sum_congr rfl
            intro b _
            rw [← Finset.sum_attach (Finset.range (n + 1)), Finset.mul_sum, Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro k _
            exact hcbk b k
          rw [Int.cast_mul, ← hsum_eq, ← hzZeta]
          ring
    choose zI hzI using fun (i : Finset.Icc 2 s) => hterm_int i.1 i.2
    refine ⟨∑ i : Finset.Icc 2 s, zI i, ?_⟩
    rw [Finset.mul_sum, ← Finset.sum_attach (Finset.Icc 2 s)]
    push_cast
    exact Finset.sum_congr rfl (fun i _ => hzI i)
  set U := Bset.biUnion Θ
  have hhead_group :
      ∑ b ∈ Bset, ∑ θ ∈ Θ b, ∑ k ∈ Finset.range (n + 1), ∑ l ∈ Finset.range k,
        ∑ i ∈ Finset.Icc 1 s, (pfCoeff n s (N b) k i : ℝ) / ((l : ℝ) + (θ : ℝ)) ^ i =
      ∑ θ ∈ U, ∑ k ∈ Finset.range (n + 1), ∑ l ∈ Finset.range k,
        ∑ i ∈ Finset.Icc 1 s,
          (pfCoeff n s (aggregatePoly Bset Θ N θ) k i : ℝ) /
            ((l : ℝ) + (θ : ℝ)) ^ i := by
    rw [sum_by_orbit]
    apply Finset.sum_congr rfl
    intro θ _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro l _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_div]
    congr 1
    rw [aggregatePoly, pfCoeff_sum]
    push_cast
    rfl
  have hhead_int : ∃ z₂ : ℤ, (z₂ : ℝ) =
      (lcmUpTo n : ℝ) ^ s *
        ∑ θ ∈ U, ∑ k ∈ Finset.range (n + 1), ∑ l ∈ Finset.range k,
          ∑ i ∈ Finset.Icc 1 s,
            (pfCoeff n s (aggregatePoly Bset Θ N θ) k i : ℝ) /
              ((l : ℝ) + (θ : ℝ)) ^ i := by
    have hterm : ∀ θ ∈ U, ∀ k ∈ Finset.range (n + 1), ∀ l ∈ Finset.range k,
        ∃ z : ℤ, (z : ℝ) = (lcmUpTo n : ℝ) ^ s *
          ∑ i ∈ Finset.Icc 1 s,
            (pfCoeff n s (aggregatePoly Bset Θ N θ) k i : ℝ) /
              ((l : ℝ) + (θ : ℝ)) ^ i := by
      intro θ hθ k hk l hl
      have hkle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hlk : l < k := Finset.mem_range.mp hl
      rcases Finset.mem_biUnion.mp hθ with ⟨b₀, hb₀, hθb₀⟩
      have hθ_rg := hΘ_range b₀ hb₀ θ hθb₀
      set Nθ := aggregatePoly Bset Θ N θ
      have hNθ_eq : Nθ = ∑ b ∈ Bset.filter (fun b => θ ∈ Θ b), N b := by
        rfl
      have hNθ_lt : Nθ = 0 ∨ Nθ.natDegree < (n + 1) * s := by
        right
        rw [hNθ_eq]
        refine (Polynomial.natDegree_sum_le _ _).trans_lt ?_
        rw [Finset.fold_max_lt]
        refine ⟨by positivity, fun b hb => ?_⟩
        rw [Finset.mem_filter] at hb
        dsimp only [Function.comp_apply]
        rcases hNlt b hb.1 with h0 | hlt
        · rw [h0, Polynomial.natDegree_zero]; positivity
        · exact hlt
      have hNθ_int : ∀ h ≤ n, IsDnIntegral n (Nθ.comp (Polynomial.X - Polynomial.C (h : ℚ))) := by
        intro h hh
        rw [hNθ_eq, Polynomial.sum_comp]
        apply isDnIntegral_sum
        intro b hb
        rw [Finset.mem_filter] at hb
        exact hNint b hb.1 h hh
      have hNθ_zero : θ < 1 → Nθ.eval (-(k : ℚ) + (l : ℚ) + θ) = 0 := by
        intro hθlt
        have hkl_mem : k - l ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have hz := hCentral θ hθ hθlt (k - l) hkl_mem
        have harg : -(((k - l : ℕ) : ℚ)) + θ = -(k : ℚ) + (l : ℚ) + θ := by
          rw [Nat.cast_sub hlk.le]
          ring
        rwa [harg] at hz
      rcases finiteHead_dn_integral hs0 hNθ_lt hNθ_int hθ_rg.1 hθ_rg.2 hkle hlk hNθ_zero with ⟨z, hz⟩
      refine ⟨z, ?_⟩
      exact_mod_cast hz
    choose zkl hzkl using fun (θ : U) (k : Finset.range (n + 1)) (l : Finset.range k.1) =>
      hterm θ.1 θ.2 k.1 k.2 l.1 l.2
    refine ⟨∑ θ : U, ∑ k : Finset.range (n + 1), ∑ l : Finset.range k.1, zkl θ k l, ?_⟩
    rw [Finset.mul_sum, ← Finset.sum_attach U]
    push_cast
    apply Finset.sum_congr rfl
    intro θ _
    rw [Finset.mul_sum, ← Finset.sum_attach (Finset.range (n + 1))]
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.mul_sum, ← Finset.sum_attach (Finset.range k.1)]
    apply Finset.sum_congr rfl
    intro l _
    exact hzkl θ k l
  rcases hzeta_int with ⟨z₁, hz₁⟩
  rcases hhead_int with ⟨z₂, hz₂⟩
  refine ⟨z₁ - (A_s : ℤ) * z₂, ?_⟩
  rw [hLF_eq, mul_sub, hhead_group, ← hz₁]
  push_cast
  have h2 : (A_s : ℝ) * (lcmUpTo n : ℝ) ^ s *
      ∑ θ ∈ U, ∑ k ∈ Finset.range (n + 1), ∑ l ∈ Finset.range k,
        ∑ i ∈ Finset.Icc 1 s,
          (pfCoeff n s (aggregatePoly Bset Θ N θ) k i : ℝ) /
            ((l : ℝ) + (θ : ℝ)) ^ i = (A_s : ℝ) * (z₂ : ℝ) := by
    rw [mul_assoc, ← hz₂]
  rw [h2]

end OddZetaCount.FixedSpan

#print axioms OddZetaCount.FixedSpan.integerization_oddSpan
