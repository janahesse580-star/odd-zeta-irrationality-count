import OddZetaCount.FiniteMask
import OddZetaCount.TotientTail
import OddZetaCount.MaskFactorization
import OddZetaCount.FirstMomentTail
import OddZetaCount.ActualEight

/-!
# The first two totient moments for both weighted caps

The finite sums are over the actual scales in the counting argument.
We first fix a prime cutoff, pass to the scale limit, then use the uniform
totient-tail bound to remove the prime cutoff.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace OddZetaCount

open Round50 Filter Finset Topology

theorem cap_moment_tendsto {ps : List ℕ} (hnd : ps.Nodup)
    {L : ℕ} (hp : ∀ p ∈ ps, p.Prime ∧ p < L) {c : ℚ} (hc : 0 < c)
    (k : ℕ) (hk : k ≤ 2) {w : ℝ}
    (hw : Tendsto (fun N : ℕ =>
      ∏ p ∈ (Nat.primesBelow N).filter (fun p => p ∉ ps.toFinset), (primeMoment p k : ℝ))
        atTop (𝓝 w)) :
    Tendsto (fun B : ℕ => (∑ m ∈ capScales ps c B, (Nat.totient m : ℝ) ^ k) /
        (B : ℝ) ^ (k+1)) atTop
      (𝓝 (w * (rawMomentSum k ps 1 c : ℝ) / ((k : ℝ) + 1))) := by
  have hS : ∀ B, capScales ps c B ⊆ Icc 2 B :=
    fun _ _ hm => (Finset.mem_filter.mp hm).1
  have h2 : ∀ p ∈ ps, 2 ≤ p := fun p h => (hp p h).1.two_le
  refine totient_moment_tendsto_of_mask (k := k) hS ?_
    ((hw.mul_const (rawMomentSum k ps 1 c : ℝ)).div_const ((k : ℝ) + 1))
  filter_upwards [eventually_ge_atTop L] with N hN
  have hsub : ps.toFinset ⊆ Nat.primesBelow N := by
    intro p hm
    have h := hp p (List.mem_toFinset.mp hm)
    exact Nat.mem_primesBelow.mpr ⟨h.2.trans_le hN, h.1⟩
  have hQ : ∀ p ∈ Nat.primesBelow N, p.Prime := fun _ h => (Nat.mem_primesBelow.mp h).2
  have hlim := capScales_finiteMask_div_tendsto ps c (Nat.primesBelow N) hsub hQ hc k hk
  have hid :
      ((cappedMask ps c k (Nat.primesBelow N)) : ℝ) =
      (∏ p ∈ (Nat.primesBelow N).filter (fun p => p ∉ ps.toFinset), (primeMoment p k : ℝ)) *
        (rawMomentSum k ps 1 c : ℝ) := by
    rw [cappedMask_factorization hnd h2 hc k hsub, Rat.cast_mul, Rat.cast_prod]
  unfold cappedMask at hid
  rw [Rat.cast_sum] at hid
  rw [hid] at hlim
  exact hlim

theorem first_moment_tendsto {ps : List ℕ} (hnd : ps.Nodup)
    {L : ℕ} (hp : ∀ p ∈ ps, p.Prime ∧ p < L) {c : ℚ} (hc : 0 < c)
    {z : ℝ} (hz : Tendsto (fun N : ℕ =>
      ∏ p ∈ (Nat.primesBelow N).filter (fun p => p ∉ ps.toFinset), (1 - 1 / (p : ℝ)^2))
      atTop (𝓝 z)) :
    Tendsto (fun B : ℕ => (∑ m ∈ capScales ps c B, (Nat.totient m : ℝ)) / (B : ℝ)^2)
      atTop (𝓝 ((1 / 2 : ℝ) * z * (rawMomentSum 1 ps 1 c : ℝ))) := by
  have h := cap_moment_tendsto hnd hp hc 1 (by norm_num) (w := z)
    (hz.congr fun N => Finset.prod_congr rfl (fun p hm =>
      (primeMoment_one (Nat.mem_primesBelow.mp (Finset.mem_filter.mp hm).1).2.two_le).symm))
  simp only [pow_one, Nat.cast_one, show 1 + 1 = 2 by norm_num, show (1:ℝ) + 1 = 2 by norm_num] at h
  convert h using 2
  ring

theorem second_moment_tendsto {ps : List ℕ} (hnd : ps.Nodup)
    {L : ℕ} (hp : ∀ p ∈ ps, p.Prime ∧ p < L) {c : ℚ} (hc : 0 < c) :
    Tendsto (fun B : ℕ => (∑ m ∈ capScales ps c B, (Nat.totient m : ℝ)^2) / (B : ℝ)^3)
      atTop (𝓝 ((1 / 3 : ℝ) * tailWActual ps * (rawMomentSum 2 ps 1 c : ℝ))) := by
  have h := cap_moment_tendsto hnd hp hc 2 (by norm_num) (w := tailWActual ps)
    ((tailWPartial_tendsto ps).congr fun N => Finset.prod_congr rfl (fun p hm =>
      (primeMoment_two (Nat.mem_primesBelow.mp (Finset.mem_filter.mp hm).1).2.two_le).symm))
  norm_num only [Nat.cast_ofNat, Nat.reduceAdd] at h
  convert h using 2
  ring

theorem totient_sum_tendsto15 :
    Tendsto (fun B : ℕ =>
      (∑ m ∈ capScales capPrimes15 capVal15 B, (Nat.totient m : ℝ)) / (B : ℝ)^2)
      atTop (𝓝 Z15) :=
  first_moment_tendsto (ps := capPrimes15) (c := capVal15) (L := 48) (by decide) (by decide)
    (by norm_num [capVal15]) tailZ15_eulerProduct

theorem totient_sq_sum_tendsto15 :
    Tendsto (fun B : ℕ =>
      (∑ m ∈ capScales capPrimes15 capVal15 B, (Nat.totient m : ℝ)^2) / (B : ℝ)^3)
      atTop (𝓝 W15Actual) :=
  second_moment_tendsto (ps := capPrimes15) (c := capVal15) (L := 48) (by decide) (by decide)
    (by norm_num [capVal15])

namespace Round50

theorem totient_sum_tendsto8 :
    Tendsto (fun B : ℕ =>
      (∑ m ∈ capScales capPrimes8 capVal8 B, (Nat.totient m : ℝ)) / (B : ℝ)^2)
      atTop (𝓝 Z8) :=
  first_moment_tendsto (ps := capPrimes8) (c := capVal8) (L := 20) (by decide) (by decide)
    (by norm_num [capVal8]) tailZ8_eulerProduct

theorem totient_sq_sum_tendsto8 :
    Tendsto (fun B : ℕ =>
      (∑ m ∈ capScales capPrimes8 capVal8 B, (Nat.totient m : ℝ)^2) / (B : ℝ)^3)
      atTop (𝓝 W8Actual) :=
  second_moment_tendsto (ps := capPrimes8) (c := capVal8) (L := 20) (by decide) (by decide)
    (by norm_num [capVal8])

end Round50
end OddZetaCount
