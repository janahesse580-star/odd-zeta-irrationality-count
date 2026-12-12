import OddZetaCount.Round50

/-!
# Exact first-moment tail products for both sets of primes
-/

noncomputable section
set_option autoImplicit false
namespace OddZetaCount

open Filter Finset Real

theorem tailZ_limit (ps : List ℕ) (L : ℕ)
    (hps : ∀ p ∈ ps, p.Prime ∧ p < L) :
    Tendsto (fun N : ℕ =>
      ∏ p ∈ (Nat.primesBelow N).filter (fun p => p ∉ ps.toFinset),
        (1 - 1 / (p : ℝ) ^ 2))
      atTop (nhds ((6 / Real.pi ^ 2) /
        ∏ p ∈ ps.toFinset, (1 - 1 / (p : ℝ) ^ 2))) := by
  have hinv_euler : ∀ (s : ℕ), 2 ≤ s →
      Tendsto (fun N : ℕ => ∏ p ∈ Nat.primesBelow N, (1 - 1 / (p : ℝ) ^ s))
        atTop (nhds ((zetaNat s)⁻¹)) := by
    intro s hs
    have hC := riemannZeta_eulerProduct (s := (s : ℂ)) (by exact_mod_cast (show 1 < s by omega))
    have hzs : riemannZeta (s : ℂ) = ((zetaNat s : ℝ) : ℂ) := riemannZeta_nat_eq_ofReal hs
    have hz_pos : 0 < zetaNat s := by
      unfold zetaNat
      have hsumm := summable_zetaNat hs
      have h0 : (0 : ℝ) < 1 / (((0 : ℕ) : ℝ) + 1) ^ s := by norm_num
      exact lt_of_lt_of_le h0 (hsumm.le_tsum 0 (fun ν _ => by positivity))
    have hC_inv := hC.inv₀ (by rw [hzs]; exact Complex.ofReal_ne_zero.mpr hz_pos.ne')
    have hre := (Complex.continuous_re.tendsto _).comp hC_inv
    rw [hzs, ← Complex.ofReal_inv, Complex.ofReal_re] at hre
    refine hre.congr (fun N => ?_)
    have hfac : ∀ p ∈ Nat.primesBelow N,
        ((1 - (p : ℂ) ^ (-(s : ℂ)))⁻¹)⁻¹ = ((1 - 1 / (p : ℝ) ^ s : ℝ) : ℂ) := by
      intro p hp
      rw [inv_inv, Complex.cpow_neg, Complex.cpow_natCast, one_div]
      push_cast; rfl
    dsimp only [Function.comp_apply]
    rw [← Finset.prod_inv_distrib, Finset.prod_congr rfl hfac, ← Complex.ofReal_prod, Complex.ofReal_re]
  have h2 := hinv_euler 2 (by norm_num)
  have hz2 : (zetaNat 2)⁻¹ = 6 / Real.pi ^ 2 := by
    have h := riemannZeta_nat_eq_ofReal (s := 2) (by norm_num)
    rw [Nat.cast_ofNat, riemannZeta_two] at h
    have hR : zetaNat 2 = Real.pi ^ 2 / 6 := by exact_mod_cast h.symm
    rw [hR]; field_simp [Real.pi_ne_zero]
  rw [hz2] at h2
  let f : ℕ → ℝ := fun p => 1 - 1 / (p : ℝ) ^ 2
  have hp : 0 < ∏ p ∈ ps.toFinset, f p := by
    refine Finset.prod_pos (fun p hm => ?_)
    have ht : (2 : ℝ) ≤ (p : ℝ) := by
      exact_mod_cast (hps p (List.mem_toFinset.mp hm)).1.two_le
    have hsq : (4 : ℝ) ≤ (p : ℝ) ^ 2 := by nlinarith
    have hle := one_div_le_one_div_of_le (by norm_num) hsq
    unfold f
    linarith
  refine (h2.div_const (∏ p ∈ ps.toFinset, f p)).congr' ?_
  filter_upwards [eventually_ge_atTop L] with N hN
  have hsub : ps.toFinset ⊆ Nat.primesBelow N := by
    intro p hm
    have h := hps p (List.mem_toFinset.mp hm)
    exact Nat.mem_primesBelow.mpr ⟨lt_of_lt_of_le h.2 hN, h.1⟩
  have he : (Nat.primesBelow N).filter (fun p => p ∈ ps.toFinset) = ps.toFinset := by
    ext p
    simp only [Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨hsub h, h⟩⟩
  change (∏ p ∈ Nat.primesBelow N, f p) / (∏ p ∈ ps.toFinset, f p) =
    ∏ p ∈ (Nat.primesBelow N).filter (fun p => p ∉ ps.toFinset), f p
  rw [← Finset.prod_filter_mul_prod_filter_not (Nat.primesBelow N)
    (fun p => p ∈ ps.toFinset), he, mul_div_cancel_left₀ _ hp.ne']

theorem tailZ15_eulerProduct :
    Tendsto (fun N : ℕ =>
      ∏ p ∈ (Nat.primesBelow N).filter (fun p => p ∉ capPrimes15.toFinset),
        (1 - 1 / (p : ℝ) ^ 2)) atTop (nhds tailZ15) :=
  tailZ_limit capPrimes15 48 (by decide)

theorem Z15_lower : (1516025 / 10000000 : ℝ) ≤ Z15 := by
  have hnd : capPrimes15.Nodup := by decide
  have hp : 0 < ∏ p ∈ capPrimes15.toFinset, (1 - 1 / (p : ℝ) ^ 2) := by
    rw [List.prod_toFinset _ hnd]
    norm_num [capPrimes15]
  have hq : ∏ p ∈ capPrimes15.toFinset, (1 - 1 / (p : ℝ) ^ 2) ≤
      61028899779 / 100000000000 := by
    rw [List.prod_toFinset _ hnd]
    norm_num [capPrimes15]
  have hpi : Real.pi < (314159265358979323847 / 100000000000000000000 : ℝ) :=
    by linarith [Real.pi_lt_d20]
  have hpi2 := pow_lt_pow_left₀ hpi Real.pi_pos.le (show (2 : ℕ) ≠ 0 by norm_num)
  have htail : (9961298 / 10000000 : ℝ) ≤ tailZ15 := by
    unfold tailZ15
    rw [le_div_iff₀ hp, le_div_iff₀ (pow_pos Real.pi_pos 2)]
    nlinarith
  have hz : (304383112318 / 1000000000000 : ℝ) ≤
      (rawMomentSum 1 capPrimes15 1 capVal15 : ℝ) := by
    simpa using (Rat.cast_le (K := ℝ)).mpr cap15_rawMoment_bounds.2.2.1
  unfold Z15
  nlinarith

theorem cap15_strict : (capVal15 : ℝ) * (gammaVal15 : ℝ) < Z15 := by
  refine lt_of_lt_of_le ?_ Z15_lower
  norm_num [capVal15, gammaVal15]

namespace Round50

theorem tailZ8_eulerProduct :
    Tendsto (fun N : ℕ =>
      ∏ p ∈ (Nat.primesBelow N).filter (fun p => p ∉ capPrimes8.toFinset),
        (1 - 1 / (p : ℝ) ^ 2)) atTop (nhds tailZ8) :=
  tailZ_limit capPrimes8 20 (by decide)

end Round50
end OddZetaCount
