import OddZetaCount.MainCountingTheorem
import OddZetaCount.ZetaTail
import OddZetaCount.Correction

/-!
# Eight-prime numerical certificate for the Round 50 coefficient

We enclose the three capped moments at scale 10^21. The comparison product
for the third moment is multiplied by a directed lower bound on the
correction factors from primes 23 through 1297.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace OddZetaCount.Round50

open Finset BigOperators Filter Real

def capVal8 : ℚ := 396157 / 1000000
def gammaVal8 : ℚ := 330480387709 / 1000000000000

theorem cap8_rawMoment_bounds :
    (707880018184071691740 / 1000000000000000000000 : ℚ) ≤ rawMomentSum 0 capPrimes8 1 capVal8 ∧
    rawMomentSum 0 capPrimes8 1 capVal8 ≤ (707880018184071691767 / 1000000000000000000000 : ℚ) ∧
    (264560525401489219777 / 1000000000000000000000 : ℚ) ≤ rawMomentSum 1 capPrimes8 1 capVal8 ∧
    rawMomentSum 1 capPrimes8 1 capVal8 ≤ (264560525401489219804 / 1000000000000000000000 : ℚ) ∧
    (100065155055054350608 / 1000000000000000000000 : ℚ) ≤ rawMomentSum 2 capPrimes8 1 capVal8 ∧
    rawMomentSum 2 capPrimes8 1 capVal8 ≤ (100065155055054350635 / 1000000000000000000000 : ℚ) := by
  have hps : ∀ p ∈ capPrimes8, 2 ≤ p := by decide
  have h0 := prunedMomentBounds_sound (S := 1000000000000000000000) (k := 0) (cn := 396157) (cd := 1000000)
    (by norm_num) (by norm_num) (by norm_num) hps one_pos one_pos one_pos (wn := 1)
  have h1 := prunedMomentBounds_sound (S := 1000000000000000000000) (k := 1) (cn := 396157) (cd := 1000000)
    (by norm_num) (by norm_num) (by norm_num) hps one_pos one_pos one_pos (wn := 1)
  have h2 := prunedMomentBounds_sound (S := 1000000000000000000000) (k := 2) (cn := 396157) (cd := 1000000)
    (by norm_num) (by norm_num) (by norm_num) hps one_pos one_pos one_pos (wn := 1)
  have hc0 : prunedMomentBounds 1000000000000000000000 0 396157 1000000 capPrimes8 1 1 1 1 =
      (707880018184071691740, 707880018184071691767) := by decide
  have hc1 : prunedMomentBounds 1000000000000000000000 1 396157 1000000 capPrimes8 1 1 1 1 =
      (264560525401489219777, 264560525401489219804) := by decide
  have hc2 : prunedMomentBounds 1000000000000000000000 2 396157 1000000 capPrimes8 1 1 1 1 =
      (100065155055054350608, 100065155055054350635) := by decide
  rw [hc0] at h0; rw [hc1] at h1; rw [hc2] at h2
  have hcast : ((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ) = 1 := by norm_num
  have hcap : ((396157 : ℕ) : ℚ) / ((1000000 : ℕ) : ℚ) = capVal8 := by unfold capVal8; norm_num
  simp only [hcast, one_mul, hcap] at h0 h1 h2
  push_cast at h0 h1 h2
  exact ⟨h0.1, h0.2, h1.1, h1.2, h2.1, h2.2⟩

def tailZ8 : ℝ :=
  (6 / Real.pi ^ 2) / ∏ p ∈ capPrimes8.toFinset, (1 - 1 / (p : ℝ) ^ 2)

def tailW8Lower : ℝ :=
  ((6 / Real.pi ^ 2) ^ 2 * (90 / Real.pi ^ 4) * zetaNat 3) /
    ∏ p ∈ capPrimes8.toFinset, ((1 - 1 / (p : ℝ) ^ 2) ^ 2 * (1 - 1 / (p : ℝ) ^ 4) / (1 - 1 / (p : ℝ) ^ 3))

def K8 : ℝ := (rawMomentSum 0 capPrimes8 1 capVal8 : ℝ)
def Z8 : ℝ := (1 / 2 : ℝ) * tailZ8 * (rawMomentSum 1 capPrimes8 1 capVal8 : ℝ)
def W8Lower : ℝ := (1 / 3 : ℝ) * (1000000532872520988585 / 1000000000000000000000) * tailW8Lower * (rawMomentSum 2 capPrimes8 1 capVal8 : ℝ)

theorem tailW8Lower_eulerProduct :
    Tendsto (fun N : ℕ =>
        ∏ p ∈ (Nat.primesBelow N).filter (fun p => p ∉ capPrimes8.toFinset),
          ((1 - 1 / (p : ℝ) ^ 2) ^ 2 * (1 - 1 / (p : ℝ) ^ 4) / (1 - 1 / (p : ℝ) ^ 3)))
      atTop (nhds tailW8Lower) := by
  -- From `riemannZeta_eulerProduct` at `s = 2, 3, 4`:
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
  have h3 := hinv_euler 3 (by norm_num)
  have h4 := hinv_euler 4 (by norm_num)
  have hz2 : (zetaNat 2)⁻¹ = 6 / Real.pi ^ 2 := by
    have h := riemannZeta_nat_eq_ofReal (s := 2) (by norm_num)
    rw [Nat.cast_ofNat, riemannZeta_two] at h
    have hR : zetaNat 2 = Real.pi ^ 2 / 6 := by exact_mod_cast h.symm
    rw [hR]; field_simp [Real.pi_ne_zero]
  have hz4 : (zetaNat 4)⁻¹ = 90 / Real.pi ^ 4 := by
    have h := riemannZeta_nat_eq_ofReal (s := 4) (by norm_num)
    rw [Nat.cast_ofNat, riemannZeta_four] at h
    have hR : zetaNat 4 = Real.pi ^ 4 / 90 := by exact_mod_cast h.symm
    rw [hR]; field_simp [Real.pi_ne_zero]
  have hz3_pos : 0 < zetaNat 3 := by
    unfold zetaNat
    have hsumm := summable_zetaNat (s := 3) (by norm_num)
    exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / (((0 : ℕ) : ℝ) + 1) ^ 3)
      (hsumm.le_tsum 0 (fun ν _ => by positivity))
  have hfull := (((h2.pow 2).mul h4).div h3 (inv_ne_zero hz3_pos.ne'))
  rw [hz2, hz4, div_inv_eq_mul] at hfull
  set F8 : ℝ := ∏ p ∈ capPrimes8.toFinset,
    ((1 - 1 / (p : ℝ) ^ 2) ^ 2 * (1 - 1 / (p : ℝ) ^ 4) / (1 - 1 / (p : ℝ) ^ 3))
  have hF8_pos : 0 < F8 := by
    dsimp [F8]
    refine Finset.prod_pos (fun p hp => ?_)
    have hp2 : 2 ≤ p := by
      have : ∀ q ∈ capPrimes8, 2 ≤ q := by decide
      exact this p (List.mem_toFinset.mp hp)
    have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
    have h1 : 0 < 1 - 1 / (p : ℝ) ^ 2 := by
      have : (4 : ℝ) ≤ (p : ℝ) ^ 2 := by nlinarith
      have : 1 / (p : ℝ) ^ 2 ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) this
      linarith
    have h3' : 0 < 1 - 1 / (p : ℝ) ^ 3 := by
      have h8 : (8 : ℝ) ≤ (p : ℝ) ^ 3 := by
        exact_mod_cast (show 2 ^ 3 ≤ p ^ 3 from Nat.pow_le_pow_left hp2 3)
      have : 1 / (p : ℝ) ^ 3 ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) h8
      linarith
    have h4' : 0 < 1 - 1 / (p : ℝ) ^ 4 := by
      have h16 : (16 : ℝ) ≤ (p : ℝ) ^ 4 := by
        exact_mod_cast (show 2 ^ 4 ≤ p ^ 4 from Nat.pow_le_pow_left hp2 4)
      have : 1 / (p : ℝ) ^ 4 ≤ 1 / 16 := one_div_le_one_div_of_le (by norm_num) h16
      linarith
    positivity
  have hdiv := hfull.div_const F8
  refine hdiv.congr' ?_
  filter_upwards [eventually_ge_atTop 20] with N hN
  have hsub : capPrimes8.toFinset ⊆ Nat.primesBelow N := by
    intro p hp
    have h1 : p.Prime ∧ p < 20 := by
      have hall : ∀ q ∈ capPrimes8, q.Prime ∧ q < 20 := by decide
      exact hall p (List.mem_toFinset.mp hp)
    exact Nat.mem_primesBelow.mpr ⟨lt_of_lt_of_le h1.2 hN, h1.1⟩
  have hprod_eq : (∏ p ∈ Nat.primesBelow N, (1 - 1 / (p : ℝ) ^ 2)) ^ 2 *
      (∏ p ∈ Nat.primesBelow N, (1 - 1 / (p : ℝ) ^ 4)) /
      (∏ p ∈ Nat.primesBelow N, (1 - 1 / (p : ℝ) ^ 3)) =
      ∏ p ∈ Nat.primesBelow N,
        ((1 - 1 / (p : ℝ) ^ 2) ^ 2 * (1 - 1 / (p : ℝ) ^ 4) / (1 - 1 / (p : ℝ) ^ 3)) := by
    rw [← Finset.prod_pow, ← Finset.prod_mul_distrib, ← Finset.prod_div_distrib]
  dsimp only [Pi.div_apply]
  rw [hprod_eq]
  have hsplit : ∏ p ∈ Nat.primesBelow N,
        ((1 - 1 / (p : ℝ) ^ 2) ^ 2 * (1 - 1 / (p : ℝ) ^ 4) / (1 - 1 / (p : ℝ) ^ 3)) =
      F8 * ∏ p ∈ (Nat.primesBelow N).filter (fun p => p ∉ capPrimes8.toFinset),
        ((1 - 1 / (p : ℝ) ^ 2) ^ 2 * (1 - 1 / (p : ℝ) ^ 4) / (1 - 1 / (p : ℝ) ^ 3)) := by
    have hfilt : (Nat.primesBelow N).filter (fun p => p ∈ capPrimes8.toFinset) = capPrimes8.toFinset := by
      ext p; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hsub h, h⟩⟩
    rw [← Finset.prod_filter_mul_prod_filter_not (Nat.primesBelow N) (fun p => p ∈ capPrimes8.toFinset), hfilt]
  rw [hsplit, mul_div_cancel_left₀ _ hF8_pos.ne']

theorem countingFormulaCube_gt {W : ℝ} (hW : W8Lower ≤ W)
    (hden : 0 < Z8 ^ 2 / (gammaVal8 : ℝ) - W) :
    ((1730833924012 / 1000000000000 : ℚ) : ℝ) ^ 3 < countingFormulaCube K8 Z8 W (gammaVal8 : ℝ) := by
  have hm := cap8_rawMoment_bounds
  have hK_lo : (707880018184071691740 / 1000000000000000000000 : ℝ) ≤ K8 := by
    unfold K8; simpa using (Rat.cast_le (K := ℝ)).mpr hm.1
  have hZsum_hi : (rawMomentSum 1 capPrimes8 1 capVal8 : ℝ) ≤ 264560525401489219804 / 1000000000000000000000 := by
    simpa using (Rat.cast_le (K := ℝ)).mpr hm.2.2.2.1
  have hWsum_lo : (100065155055054350608 / 1000000000000000000000 : ℝ) ≤ (rawMomentSum 2 capPrimes8 1 capVal8 : ℝ) := by
    simpa using (Rat.cast_le (K := ℝ)).mpr hm.2.2.2.2.1
  -- Rational evaluations of the two finite eight-prime products:
  have hnd8 : capPrimes8.Nodup := by decide
  have hprodZ8 : (614233541119018455472 / 1000000000000000000000 : ℚ) ≤ ∏ p ∈ capPrimes8.toFinset, (1 - 1 / (p : ℚ) ^ 2) := by
    rw [List.prod_toFinset _ hnd8]
    norm_num [capPrimes8]
  have hprodW8 : ∏ p ∈ capPrimes8.toFinset,
      ((1 - 1 / (p : ℚ) ^ 2) ^ 2 * (1 - 1 / (p : ℚ) ^ 4) / (1 - 1 / (p : ℚ) ^ 3)) ≤
      418917131342297097048 / 1000000000000000000000 := by
    rw [List.prod_toFinset _ hnd8]
    norm_num [capPrimes8]
  have hprodZ8R : (614233541119018455472 / 1000000000000000000000 : ℝ) ≤ ∏ p ∈ capPrimes8.toFinset, (1 - 1 / (p : ℝ) ^ 2) := by
    have hcast : ((∏ p ∈ capPrimes8.toFinset, (1 - 1 / (p : ℚ) ^ 2) : ℚ) : ℝ) =
        ∏ p ∈ capPrimes8.toFinset, (1 - 1 / (p : ℝ) ^ 2) := by push_cast; rfl
    rw [← hcast]
    simpa using (Rat.cast_le (K := ℝ)).mpr hprodZ8
  have hprodW8R : ∏ p ∈ capPrimes8.toFinset,
        ((1 - 1 / (p : ℝ) ^ 2) ^ 2 * (1 - 1 / (p : ℝ) ^ 4) / (1 - 1 / (p : ℝ) ^ 3)) ≤
      (418917131342297097048 / 1000000000000000000000 : ℝ) := by
    have hcast : ((∏ p ∈ capPrimes8.toFinset,
        ((1 - 1 / (p : ℚ) ^ 2) ^ 2 * (1 - 1 / (p : ℚ) ^ 4) / (1 - 1 / (p : ℚ) ^ 3)) : ℚ) : ℝ) =
        ∏ p ∈ capPrimes8.toFinset,
          ((1 - 1 / (p : ℝ) ^ 2) ^ 2 * (1 - 1 / (p : ℝ) ^ 4) / (1 - 1 / (p : ℝ) ^ 3)) := by
      push_cast; rfl
    rw [← hcast]
    simpa using (Rat.cast_le (K := ℝ)).mpr hprodW8
  have hprodW8_pos : 0 < ∏ p ∈ capPrimes8.toFinset,
      ((1 - 1 / (p : ℝ) ^ 2) ^ 2 * (1 - 1 / (p : ℝ) ^ 4) / (1 - 1 / (p : ℝ) ^ 3)) := by
    have hQ : (0 : ℚ) < ∏ p ∈ capPrimes8.toFinset,
        ((1 - 1 / (p : ℚ) ^ 2) ^ 2 * (1 - 1 / (p : ℚ) ^ 4) / (1 - 1 / (p : ℚ) ^ 3)) := by
      rw [List.prod_toFinset _ hnd8]
      norm_num [capPrimes8]
    have hcast : ((∏ p ∈ capPrimes8.toFinset,
        ((1 - 1 / (p : ℚ) ^ 2) ^ 2 * (1 - 1 / (p : ℚ) ^ 4) / (1 - 1 / (p : ℚ) ^ 3)) : ℚ) : ℝ) =
        ∏ p ∈ capPrimes8.toFinset,
          ((1 - 1 / (p : ℝ) ^ 2) ^ 2 * (1 - 1 / (p : ℝ) ^ 4) / (1 - 1 / (p : ℝ) ^ 3)) := by
      push_cast; rfl
    rw [← hcast]
    simpa using (Rat.cast_lt (K := ℝ)).mpr hQ
  -- Certified `π` and `ζ(3)` bounds:
  have hpi_lo : (314159265358979323846 / 100000000000000000000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d20]
  have hpi_hi : Real.pi < (314159265358979323847 / 100000000000000000000 : ℝ) := by linarith [Real.pi_lt_d20]
  have hz3_lo := zetaNat_three_round50
  have htailZ_hi : tailZ8 ≤ 989732831500046910870 / 1000000000000000000000 := by
    unfold tailZ8
    have hpi2 : (314159265358979323846 / 100000000000000000000 : ℝ) ^ 2 < Real.pi ^ 2 :=
      pow_lt_pow_left₀ hpi_lo (by norm_num) (by norm_num)
    rw [div_le_iff₀ (by linarith)]
    rw [div_le_iff₀ (pow_pos Real.pi_pos 2)]
    nlinarith
  have htailW_lo : (979812407292659537231 / 1000000000000000000000 : ℝ) ≤ tailW8Lower := by
    unfold tailW8Lower
    have hpi8 : Real.pi ^ 8 < (314159265358979323847 / 100000000000000000000 : ℝ) ^ 8 :=
      pow_lt_pow_left₀ hpi_hi Real.pi_pos.le (by norm_num)
    have hrew : (6 / Real.pi ^ 2) ^ 2 * (90 / Real.pi ^ 4) * zetaNat 3 =
        3240 * zetaNat 3 / Real.pi ^ 8 := by field_simp [Real.pi_ne_zero]; ring
    rw [hrew, le_div_iff₀ hprodW8_pos, le_div_iff₀ (pow_pos Real.pi_pos 8)]
    nlinarith
  have hZ8_hi : Z8 ≤ 130922118954378005299 / 1000000000000000000000 := by
    unfold Z8
    have htz0 : 0 ≤ tailZ8 := by
      unfold tailZ8; exact div_nonneg (by positivity) (by linarith)
    nlinarith
  have hZ8_nonneg : 0 ≤ Z8 := by
    unfold Z8
    have htz0 : 0 ≤ tailZ8 := by
      unfold tailZ8; exact div_nonneg (by positivity) (by linarith)
    have hzs0 : (0 : ℝ) ≤ (rawMomentSum 1 capPrimes8 1 capVal8 : ℝ) := by
      have : (0 : ℚ) ≤ rawMomentSum 1 capPrimes8 1 capVal8 := le_trans (by norm_num) hm.2.2.1
      simpa using (Rat.cast_le (K := ℝ)).mpr this
    positivity
  have hW8_lo : (32681710902045079442 / 1000000000000000000000 : ℝ) ≤ W := by
    refine le_trans ?_ hW
    unfold W8Lower
    nlinarith
  -- Final rational cube comparison:
  unfold countingFormulaCube
  rw [mul_div_assoc', lt_div_iff₀ (by positivity)]
  have hKγ_lo : (377399630475071691740 / 1000000000000000000000 : ℝ) ≤ K8 - (gammaVal8 : ℝ) := by
    have hγ : ((gammaVal8 : ℚ) : ℝ) = 330480387709 / 1000000000000 := by unfold gammaVal8; push_cast; rfl
    linarith
  have hKγ3 : (377399630475071691740 / 1000000000000000000000 : ℝ) ^ 3 ≤ (K8 - (gammaVal8 : ℝ)) ^ 3 :=
    pow_le_pow_left₀ (by norm_num) hKγ_lo 3
  have hpi2 : (314159265358979323846 / 100000000000000000000 : ℝ) ^ 2 < Real.pi ^ 2 :=
    pow_lt_pow_left₀ hpi_lo (by norm_num) (by norm_num)
  have hZ2 : Z8 ^ 2 ≤ (130922118954378005299 / 1000000000000000000000 : ℝ) ^ 2 :=
    pow_le_pow_left₀ hZ8_nonneg hZ8_hi 2
  have hγ_eq : (gammaVal8 : ℝ) = 330480387709 / 1000000000000 := by unfold gammaVal8; push_cast; rfl
  have hV_hi : Z8 ^ 2 / (gammaVal8 : ℝ) - W ≤
      (130922118954378005299 / 1000000000000000000000 : ℝ) ^ 2 / (330480387709 / 1000000000000 : ℝ) - 32681710902045079442 / 1000000000000000000000 := by
    rw [hγ_eq]
    have hdiv : Z8 ^ 2 / (330480387709 / 1000000000000 : ℝ) ≤
        (130922118954378005299 / 1000000000000000000000 : ℝ) ^ 2 / (330480387709 / 1000000000000 : ℝ) :=
      div_le_div_of_nonneg_right hZ2 (by norm_num)
    linarith
  push_cast
  nlinarith

theorem counting_constant_gt {W : ℝ}
    (hW : W8Lower ≤ W) (hW_lt : W < Z8 ^ 2 / (gammaVal8 : ℝ)) :
    (1730833924012 / 1000000000000 : ℝ) <
      (K8 - (gammaVal8 : ℝ)) *
        (3 * Real.pi ^ 2 / (16 * (Z8 ^ 2 / (gammaVal8 : ℝ) - W))) ^ ((1 : ℝ) / 3) := by
  have hV_pos : 0 < Z8 ^ 2 / (gammaVal8 : ℝ) - W := sub_pos.mpr hW_lt
  have hcube := countingFormulaCube_gt hW hV_pos
  push_cast at hcube
  have hKγ_pos : 0 < K8 - (gammaVal8 : ℝ) := by
    have h1 : (0 : ℝ) < (1730833924012 / 1000000000000 : ℝ) ^ 3 := by norm_num
    have h2 : 0 < countingFormulaCube K8 Z8 W (gammaVal8 : ℝ) := h1.trans hcube
    unfold countingFormulaCube at h2
    have hfac : 0 < 3 * Real.pi ^ 2 / (16 * (Z8 ^ 2 / (gammaVal8 : ℝ) - W)) :=
      div_pos (mul_pos (by norm_num) (sq_pos_of_pos Real.pi_pos)) (by positivity)
    have hpow : 0 < (K8 - (gammaVal8 : ℝ)) ^ 3 := by nlinarith
    by_contra hle; push Not at hle
    have : (K8 - (gammaVal8 : ℝ)) ^ 3 ≤ 0 := by nlinarith [sq_nonneg (K8 - (gammaVal8 : ℝ))]
    linarith
  have hrpow := Real.rpow_lt_rpow (by positivity) hcube (show (0 : ℝ) < 1 / 3 by norm_num)
  rw [← Real.rpow_natCast (1730833924012 / 1000000000000 : ℝ) 3, ← Real.rpow_mul (by positivity),
      show ((3 : ℕ) : ℝ) * (1 / 3) = 1 by norm_num, Real.rpow_one] at hrpow
  unfold countingFormulaCube at hrpow
  rw [Real.mul_rpow (pow_nonneg hKγ_pos.le 3)
        (div_nonneg (mul_nonneg (by norm_num) (sq_nonneg Real.pi)) (by positivity)),
      ← Real.rpow_natCast (K8 - (gammaVal8 : ℝ)) 3, ← Real.rpow_mul hKγ_pos.le,
      show ((3 : ℕ) : ℝ) * (1 / 3) = 1 by norm_num, Real.rpow_one] at hrpow
  exact hrpow



theorem MainCountingStatement_of_fixedSpan {W : ℝ}
    (hW : W8Lower ≤ W) (hW_lt : W < Z8 ^ 2 / (gammaVal8 : ℝ))
    (hstep : ∀ r β : ℝ, 0 < r → r < 1 → 0 < β →
      (2 * (Z8 ^ 2 / (gammaVal8 : ℝ) - W) / 3) * β ^ 3 < fixedSpanF r →
      ∀ᶠ k : ℕ in atTop, (K8 - (gammaVal8 : ℝ)) * β ≤ normalizedCountRatio (2 * k + 3)) :
    MainCountingStatement (1730833924012 / 1000000000000 : ℝ) := by
  have hconst := counting_constant_gt hW hW_lt
  have hV_pos : 0 < Z8 ^ 2 / (gammaVal8 : ℝ) - W := sub_pos.mpr hW_lt
  have hKγ_pos : 0 < K8 - (gammaVal8 : ℝ) := by
    have hfac : 0 < (3 * Real.pi ^ 2 / (16 * (Z8 ^ 2 / (gammaVal8 : ℝ) - W))) ^ ((1 : ℝ) / 3) :=
      Real.rpow_pos_of_pos (div_pos (mul_pos (by norm_num) (sq_pos_of_pos Real.pi_pos)) (by positivity)) _
    by_contra hle; push Not at hle
    have : (K8 - (gammaVal8 : ℝ)) *
        (3 * Real.pi ^ 2 / (16 * (Z8 ^ 2 / (gammaVal8 : ℝ) - W))) ^ ((1 : ℝ) / 3) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hle hfac.le
    linarith
  exact fixedSpan_budget_implies_MainCountingStatement hKγ_pos hV_pos hconst hstep

end OddZetaCount.Round50
