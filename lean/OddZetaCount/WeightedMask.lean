import OddZetaCount.DirectedEuler

/-!
# The first three power sums on a divisibility mask

The base case uses exact power sums over the multiples of a single
integer. Excluding a prime amounts to subtracting the sum with the
prime required, so each exclusion contributes a factor `1 - 1/p`.
-/

noncomputable section
set_option autoImplicit false

namespace OddZetaCount.Round50

open Filter Finset
open scoped Topology

private def powerMoment (k : ℕ) (x u : ℝ) : ℝ :=
  if k = 0 then x else if k = 1 then x * (x + u) / 2
  else x * (x + u) * (2 * x + u) / 6

private lemma powerMoment_sum (n : ℕ) {k : ℕ} (hk : k ≤ 2) :
    ∑ i ∈ Icc 1 n, (i : ℝ) ^ k = powerMoment k n 1 := by
  induction n with
  | zero => simp [powerMoment]
  | succ n ih =>
    have e : Icc 1 (n + 1) = insert (n + 1) (Icc 1 n) := by
      ext i
      simp only [mem_Icc, mem_insert]
      omega
    rw [e, sum_insert (by simp), ih]
    interval_cases k <;> norm_num [powerMoment] <;> ring

private lemma floor_div_tendsto {t : ℝ} (ht : 0 ≤ t) {D : ℕ} (hD : 0 < D) :
    Tendsto (fun B : ℕ => ((⌊t * B⌋₊ / D : ℕ) : ℝ) / B)
      atTop (𝓝 (t / D)) := by
  have hDR : 0 < (D : ℝ) := by positivity
  have hlo : Tendsto (fun B : ℕ => t / D - 1 / (B : ℝ)) atTop (𝓝 (t / D)) := by
    simpa using (tendsto_const_nhds (x := t / (D : ℝ))).sub
      (tendsto_const_div_atTop_nhds_zero_nat 1)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with B hB
    have hBR : 0 < (B : ℝ) := by positivity
    have hnat : ⌊t * B⌋₊ + 1 ≤ (⌊t * B⌋₊ / D + 1) * D := by
      have := Nat.div_add_mod ⌊t * B⌋₊ D
      have := Nat.mod_lt ⌊t * B⌋₊ hD
      nlinarith
    have hcast : (⌊t * B⌋₊ : ℝ) + 1 ≤ (((⌊t * B⌋₊ / D : ℕ) : ℝ) + 1) * D := by
      exact_mod_cast hnat
    have hlt := Nat.lt_floor_add_one (t * B)
    field_simp
    linarith
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with B hB
    have hBR : 0 < (B : ℝ) := by positivity
    have hcast : ((⌊t * B⌋₊ / D : ℕ) : ℝ) * D ≤ (⌊t * B⌋₊ : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self ⌊t * B⌋₊ D
    field_simp
    linarith [Nat.floor_le (show 0 ≤ t * B by positivity)]

private lemma multiples_sum (X : ℕ) {D k : ℕ} (hD : 0 < D) (hk : k ≤ 2) :
    (∑ m ∈ (Icc 1 X).filter (fun m => D ∣ m), (m : ℝ) ^ k) =
      (D : ℝ) ^ k * powerMoment k (X / D : ℕ) 1 := by
  have hbij : (Icc 1 X).filter (fun m => D ∣ m) =
      (Icc 1 (X / D)).image (fun i => D * i) := by
    ext m
    simp only [mem_filter, mem_Icc, mem_image]
    constructor
    · rintro ⟨⟨hm1, hmX⟩, ⟨i, rfl⟩⟩
      refine ⟨i, ⟨?_, (Nat.le_div_iff_mul_le hD).mpr (by rw [mul_comm]; exact hmX)⟩, rfl⟩
      by_contra! h
      rw [show i = 0 by omega, mul_zero] at hm1
      omega
    · rintro ⟨i, ⟨hi1, hiX⟩, rfl⟩
      exact ⟨⟨by nlinarith, by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hD).mp hiX⟩,
        dvd_mul_right D i⟩
  rw [hbij, sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hD h),
    ← powerMoment_sum _ hk, mul_sum]
  exact sum_congr rfl (fun i _ => by rw [Nat.cast_mul, mul_pow])

private lemma multiples_pow_div_tendsto {t : ℝ} (ht : 0 ≤ t)
    {D k : ℕ} (hD : 0 < D) (hk : k ≤ 2) :
    Tendsto (fun B : ℕ =>
      (∑ m ∈ (Icc 1 ⌊t * B⌋₊).filter (fun m => D ∣ m), (m : ℝ) ^ k) / (B : ℝ) ^ (k + 1))
      atTop (𝓝 (t ^ (k + 1) / ((k : ℝ) + 1) * (1 / D))) := by
  have hpoly : Continuous (fun z : ℝ × ℝ => powerMoment k z.1 z.2) := by
    unfold powerMoment
    split_ifs <;> fun_prop
  have htend := ((hpoly.tendsto (t / D, 0)).comp
    ((floor_div_tendsto ht hD).prodMk_nhds
      (tendsto_const_div_atTop_nhds_zero_nat 1))).const_mul ((D : ℝ) ^ k)
  have hDR : 0 < (D : ℝ) := by positivity
  have heq : (D : ℝ) ^ k * powerMoment k (t / D) 0 =
      t ^ (k + 1) / ((k : ℝ) + 1) * (1 / D) := by
    interval_cases k <;> norm_num [powerMoment] <;> field_simp
    ring
  rw [← heq]
  refine htend.congr (fun B => ?_)
  change (D : ℝ) ^ k * powerMoment k (((⌊t * B⌋₊ / D : ℕ) : ℝ) / B) (1 / B) = _
  rw [multiples_sum _ hD hk]
  interval_cases k <;> norm_num [powerMoment] <;> ring

private lemma mask_primes_dvd {S : Finset ℕ} {q : ℕ}
    (hprime : ∀ p ∈ S, p.Prime) (hdvd : ∀ p ∈ S, p ∣ q) :
    (∏ p ∈ S, p) ∣ q := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert p s hps ih =>
    rw [Finset.prod_insert hps]
    have hp := hprime p (Finset.mem_insert_self _ _)
    have hs_prime : ∀ r ∈ s, r.Prime := fun r hr => hprime r (Finset.mem_insert_of_mem hr)
    have hcop : Nat.Coprime p (∏ r ∈ s, r) := by
      refine Nat.Coprime.prod_right (fun r hr => ?_)
      have hrp := hs_prime r hr
      exact (Nat.coprime_primes hp hrp).mpr (fun h => hps (h ▸ hr))
    exact hcop.mul_dvd_of_dvd_of_dvd (hdvd p (Finset.mem_insert_self _ _))
      (ih hs_prime (fun r hr => hdvd r (Finset.mem_insert_of_mem hr)))

private def maskedSet (M S : Finset ℕ) (X : ℕ) : Finset ℕ :=
  (Icc 1 X).filter (fun m => (∀ p ∈ M, p ∣ m) ∧ (∀ p ∈ S, ¬ p ∣ m))

private lemma maskedSet_split (M S : Finset ℕ) (p X k : ℕ) :
    (∑ m ∈ maskedSet M (insert p S) X, (m : ℝ) ^ k) =
      (∑ m ∈ maskedSet M S X, (m : ℝ) ^ k) -
        (∑ m ∈ maskedSet (insert p M) S X, (m : ℝ) ^ k) := by
  have hp : maskedSet (insert p M) S X = (maskedSet M S X).filter (fun m => p ∣ m) := by
    ext m
    simp only [maskedSet, mem_filter, forall_mem_insert]
    tauto
  have hn : maskedSet M (insert p S) X = (maskedSet M S X).filter (fun m => ¬ p ∣ m) := by
    ext m
    simp only [maskedSet, mem_filter, forall_mem_insert]
    tauto
  rw [hp, hn, eq_sub_iff_add_eq, add_comm]
  exact sum_filter_add_sum_filter_not _ _ _

private lemma maskedSet_tendsto {t : ℝ} (ht : 0 ≤ t) {k : ℕ} (hk : k ≤ 2)
    (M S : Finset ℕ) (hM : ∀ p ∈ M, Nat.Prime p) (hS : ∀ p ∈ S, Nat.Prime p)
    (hdisj : Disjoint M S) :
    Tendsto (fun B : ℕ =>
      (∑ m ∈ maskedSet M S ⌊t * B⌋₊, (m : ℝ) ^ k) / (B : ℝ) ^ (k + 1))
      atTop (𝓝 (t ^ (k + 1) / ((k : ℝ) + 1) * (∏ p ∈ M, 1 / (p : ℝ)) *
        ∏ p ∈ S, (1 - 1 / (p : ℝ)))) := by
  induction S using Finset.induction_on generalizing M with
  | empty =>
    let D := ∏ p ∈ M, p
    have hD : 0 < D := prod_pos (fun p hp => (hM p hp).pos)
    have heq (X : ℕ) : maskedSet M ∅ X = (Icc 1 X).filter (fun m => D ∣ m) := by
      ext m
      simp only [maskedSet, mem_filter, notMem_empty, false_implies, implies_true, and_true]
      exact and_congr_right' ⟨mask_primes_dvd hM,
        fun h p hp => (dvd_prod_of_mem _ hp).trans h⟩
    have hcast : (D : ℝ) = ∏ p ∈ M, (p : ℝ) := by simp [D]
    simp_rw [heq, prod_empty, mul_one, prod_div_distrib, prod_const_one, ← hcast]
    exact multiples_pow_div_tendsto ht hD hk
  | @insert p S hp ih =>
    have hnot : p ∉ M := fun h => disjoint_left.mp hdisj h (mem_insert_self _ _)
    have hrest : Disjoint M S := disjoint_left.mpr
      (fun _ h h' => disjoint_left.mp hdisj h (mem_insert_of_mem h'))
    have hmore : Disjoint (insert p M) S := by
      rw [disjoint_insert_left]
      exact ⟨hp, hrest⟩
    have hS' : ∀ q ∈ S, Nat.Prime q := fun q h => hS q (mem_insert_of_mem h)
    have hM' : ∀ q ∈ insert p M, Nat.Prime q := by
      rw [forall_mem_insert]
      exact ⟨hS p (mem_insert_self _ _), hM⟩
    have hdiff := (ih M hM hS' hrest).sub (ih (insert p M) hM' hS' hmore)
    rw [prod_insert hnot] at hdiff
    rw [prod_insert hp]
    convert hdiff using 2
    · rw [maskedSet_split, sub_div]
    · ring

/-- Power-weighted density of a finite divisibility mask, for k = 0, 1, 2. -/
theorem mask_multiples_pow_div_tendsto {P M : Finset ℕ} (hMP : M ⊆ P)
    (hP : ∀ p ∈ P, Nat.Prime p) {t : ℝ} (ht : 0 ≤ t) {k : ℕ} (hk : k ≤ 2) :
    Tendsto (fun B : ℕ =>
      (∑ m ∈ (Icc 1 ⌊t * B⌋₊).filter (fun m => ∀ p ∈ P, p ∣ m ↔ p ∈ M), (m : ℝ) ^ k) /
        (B : ℝ) ^ (k + 1))
      atTop (𝓝 (t ^ (k + 1) / ((k : ℝ) + 1) * (∏ p ∈ M, 1 / (p : ℝ)) *
        ∏ p ∈ P \ M, (1 - 1 / (p : ℝ)))) := by
  have hM := fun p hp => hP p (hMP hp)
  have hS : ∀ p ∈ P \ M, Nat.Prime p := fun p hp => hP p (mem_sdiff.mp hp).1
  have hdisj : Disjoint M (P \ M) := disjoint_left.mpr (fun _ h h' => (mem_sdiff.mp h').2 h)
  refine (maskedSet_tendsto ht hk M (P \ M) hM hS hdisj).congr (fun B => ?_)
  congr 2
  ext m
  simp only [maskedSet, mem_filter]
  refine and_congr_right' ⟨?_, ?_⟩
  · rintro ⟨h, hn⟩ p hp
    exact ⟨fun hpm => Classical.byContradiction (fun hnot => hn p (mem_sdiff.mpr ⟨hp, hnot⟩) hpm), h p⟩
  · intro h
    exact ⟨fun p hp => (h p (hMP hp)).mpr hp,
      fun p hp hpm => (mem_sdiff.mp hp).2 ((h p (mem_sdiff.mp hp).1).mp hpm)⟩

end OddZetaCount.Round50
