import OddZetaCount.RampLayers
import OddZetaCount.SupportHalf

/-!
# A majorant for the actual clipped loss

If the support has at least i+1 elements, the multiplier count forces
x ≤ 1/(i+1). Starting with the third layer the masked weight is at most
half the cap. These two facts suffice without sorting the multipliers.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace OddZetaCount.Round50.Layers
open Finset RankAllocation

abbrev primes := capPrimes8.toFinset
def pattern (m : ℕ) := primes.filter (fun p => p ∣ m)

lemma pattern_mem (m : ℕ) : pattern m ∈ primes.powerset :=
  mem_powerset.mpr (filter_subset _ _)

lemma factor_pattern (m : ℕ) : factor (pattern m) = maskFactor capPrimes8 m := rfl

lemma primes_prime : ∀ p ∈ primes, Nat.Prime p :=
  fun p h => (show ∀ p ∈ capPrimes8, p.Prime by decide) p (List.mem_toFinset.mp h)

lemma pattern_cap {B m : ℕ} (hm : m ∈ scales B) :
    (factor (pattern m):ℝ) * m ≤ (capVal8:ℝ) * B := by
  rw [mul_comm, factor_pattern]
  exact_mod_cast (mem_filter.mp hm).2

lemma can_charge {B m i : ℕ} (hm : m ∈ scales B)
    (hi : i < supportSize (scales B) m) :
    m ∈ fiber primes (pattern m) (cut (factor (pattern m)) i) B := by
  let f := factor (pattern m)
  have hf : 0 < f := factor_pos (mem_powerset.mp (pattern_mem m)) primes_prime
  have hfr : (0:ℝ) < f := by exact_mod_cast hf
  have hs : ∀ d ∈ scales B, 0 < d ∧ d ≤ B := by
    intro d hd
    have hh := mem_Icc.mp (mem_filter.mp hd).1
    omega
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨(hs m hm).1, ?_⟩, ?_⟩
  · have hcut : (0:ℝ) ≤ cut f i := by exact_mod_cast cut_nonneg hf i
    apply (Nat.le_floor_iff (mul_nonneg hcut (Nat.cast_nonneg B))).mpr
    change (m:ℝ) ≤ (cut f i:ℝ) * B
    rw [cut, Rat.cast_min, min_mul_of_nonneg _ _ (Nat.cast_nonneg B)]
    refine le_min ?_ ?_
    · have h : (i+1) * m ≤ B :=
        (Nat.mul_le_mul_right _ hi).trans (supportSize_mul_le hs (hs m hm).1)
      push_cast
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity), mul_comm]
      exact_mod_cast h
    · rw [Rat.cast_div, div_mul_eq_mul_div, le_div_iff₀ hfr, mul_comm]
      split_ifs with h
      · exact pattern_cap hm
      · rw [Rat.cast_div, Rat.cast_ofNat]
        rw [mul_comm (f:ℝ)]
        exact support_half hm (by omega)
  · intro p hp
    simp [pattern, hp]

def charge (q B m : ℕ) : ℝ :=
  max ((Nat.totient m:ℝ) / B - discount (scales B) capVal8 q m) 0

theorem charge_le {q B m : ℕ} (hb : 0 < B) (hq : 0 < q) (hm : m ∈ scales B) :
    charge q B m * B ≤
      ∑ i ∈ range q,
        if m ∈ fiber primes (pattern m) (cut (factor (pattern m)) i) B
        then step q i (factor (pattern m)) B m else 0 := by
  let t := supportSize (scales B) m
  let f := factor (pattern m)
  have hb' : (0:ℝ) < B := by exact_mod_cast hb
  have hp : 0 < m := by
    have := (mem_Icc.mp (mem_filter.mp hm).1).1
    omega
  have hphi : (Nat.totient m:ℝ) ≤ (f:ℝ) * m := by
    rw [mul_comm]
    exact_mod_cast totient_le_mul_maskFactor (P:=capPrimes8) (by decide) hp
  calc
    _ ≤ ramp f (fee q (min q t)) B m := by
      rw [charge, max_mul_of_nonneg _ _ hb'.le, zero_mul, sub_mul, div_mul_cancel₀ _ hb'.ne',
        ramp, line, fee_support]
      exact max_le_max (sub_le_sub hphi (le_refl _)) le_rfl
    _ = ∑ i ∈ range (min q t), step q i f B m := (step_sum hq (pattern_cap hm)).symm
    _ ≤ _ := by
      refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
        (range_mono (min_le_left q t)) (fun i _ _ => ite_nonneg (step_nonneg ..) le_rfl))
      refine sum_le_sum (fun i hi => ?_)
      have he := can_charge hm ((mem_range.mp hi).trans_le (min_le_right _ _))
      rw [ite_eq_left he]


theorem clipped_le_bill {q B : ℕ} (hb : 0 < B) (hq : 0 < q) :
    clippedLoss B q * B ≤ bill primes q B := by
  change (∑ m ∈ scales B, charge q B m) * B ≤ _
  rw [sum_mul, ← sum_fiberwise_of_maps_to (s := scales B) (t := primes.powerset)
    (g := pattern) (fun m _ => pattern_mem m) (fun m => charge q B m * B)]
  refine sum_le_sum (fun M _ => ?_)
  let S := (scales B).filter (fun m => pattern m = M)
  let F := fun i => fiber primes M (cut (factor M) i) B
  calc
    _ ≤ ∑ m ∈ S, ∑ i ∈ range q,
          if m ∈ F i then step q i (factor M) B m else 0 := by
        refine sum_le_sum (fun m hm => ?_)
        obtain ⟨h, e⟩ := mem_filter.mp hm
        have hc := charge_le hb hq h
        rw [e] at hc
        exact hc
    _ ≤ _ := by
        rw [sum_comm]
        refine sum_le_sum (fun i _ => ?_)
        rw [← sum_filter]
        exact sum_le_sum_of_subset_of_nonneg (fun m h => (mem_filter.mp h).2)
          (fun _ _ _ => step_nonneg ..)

open Filter
theorem eventual_from_bill {q Q : ℕ} (hq : 0 < q) (hQ : 0 < Q)
    (he : (amount primes q : ℝ) * Q < Z8) :
    ∀ᶠ B : ℕ in atTop, clippedLoss B q ≤ totalWeight B / Q := by
  have lim := (bill_limit primes_prime q).mul_const (Q:ℝ)
  filter_upwards [lim.eventually_lt weight_ratio he, eventually_gt_atTop (0:ℕ)]
    with B h hb
  have hb' : (0:ℝ) < B := by exact_mod_cast hb
  have hq' : (0:ℝ) < Q := by exact_mod_cast hQ
  rw [le_div_iff₀ hq']
  have hh : clippedLoss B q / (B:ℝ) ≤ bill primes q B / (B:ℝ)^2 := by
    rw [sq, ← div_div]
    exact div_le_div_of_nonneg_right ((le_div_iff₀ hb').mpr (clipped_le_bill hb hq)) hb'.le
  apply (div_le_div_iff_of_pos_right hb').mp
  rw [mul_div_right_comm]
  exact (mul_le_mul_of_nonneg_right hh hq'.le).trans h.le

end OddZetaCount.Round50.Layers
