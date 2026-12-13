import OddZetaCount.DirectIdentity
import OddZetaCount.TreeAverage

/-!
# Integrating the bare three-support allocation

The masks are exact. At B ≥ 6 the possible spurious input m = 1
gets zero from the lower branch of every price tree.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace OddZetaCount.Round50.Direct
open AffineTree Finset Filter RankAllocation Layers
open scoped Topology

lemma endpoint_bounds {M : Finset ℕ} (hM : M ∈ primes.powerset) :
    0 ≤ endpoint M ∧ endpoint M ≤ 1 :=
  ⟨le_min zero_le_one (div_nonneg (by norm_num [capVal8]) (factor_pos
    (mem_powerset.mp hM) primes_prime).le), min_le_left ..⟩

lemma mask_eq {M : Finset ℕ} (hM : M ∈ primes.powerset) (m : ℕ) :
    pattern m = M ↔ (∀ p ∈ primes, p ∣ m ↔ p ∈ M) := by
  constructor
  · intro he p hp
    rw [← he]
    simp [pattern, hp]
  · intro he
    ext p
    have hs := mem_powerset.mp hM
    exact mem_filter.trans ⟨fun h => (he p h.1).mp h.2,
      fun h => ⟨hs h, (he p (hs h)).mpr h⟩⟩

lemma cap_fiber_eq {M : Finset ℕ} (hM : M ∈ primes.powerset) (B : ℕ) :
    (scales B).filter (fun m => pattern m = M) = (fiber primes M (endpoint M) B).erase 1 := by
  have hp := factor_pos (mem_powerset.mp hM) primes_prime
  have ht : (0:ℝ) ≤ endpoint M := by exact_mod_cast (endpoint_bounds hM).1
  ext m
  simp only [mem_erase, fiber, mem_filter, mem_Icc, ← mask_eq hM,
    Nat.le_floor_iff (mul_nonneg ht (Nat.cast_nonneg B))]
  rw [← and_assoc]
  refine and_congr_left (fun e => ?_)
  have hcast : (m:ℝ) ≤ (endpoint M:ℝ) * B ↔ (m:ℚ) ≤ endpoint M * B := by
    simpa only [Rat.cast_mul, Rat.cast_natCast] using
      (Rat.cast_le (K:=ℝ) (p:=(m:ℚ)) (q:=endpoint M * B))
  have hef : maskFactor capPrimes8 m = factor M := by rw [← e, factor_pattern]
  rw [hcast, endpoint, min_mul_of_nonneg _ _ (Nat.cast_nonneg B), le_min_iff, one_mul,
    div_mul_eq_mul_div, le_div_iff₀ hp, Nat.cast_le, scales, capScales, mem_filter, mem_Icc, hef]
  grind

lemma tree_zero_at_one {B : ℕ} (hb : 6 ≤ B) (M : Finset ℕ) :
    (tree M).eval (1 / (B:ℝ)) = 0 := by
  have hb' : (6:ℝ) ≤ B := by exact_mod_cast hb
  have h : 1 / (B:ℝ) ≤ ((1/6:ℚ):ℝ) := by
    push_cast
    exact one_div_le_one_div_of_le (by norm_num) hb'
  rw [tree, price, eval, ite_eq_left h, eval_const, Rat.cast_zero]

def bareSum (B : ℕ) : ℝ := ∑ m ∈ scales B, gross B m
def maskedSum (B : ℕ) : ℝ := ∑ m ∈ scales B, maskedWeight capPrimes8 B m

theorem bare_limit :
    Tendsto (fun B : ℕ => bareSum B / B) atTop (𝓝 (directBudget:ℝ)) := by
  rw [directBudget, Rat.cast_sum]
  have h := tendsto_finsetSum primes.powerset (fun M hM =>
    avg_tree (mem_powerset.mp hM) primes_prime (tree M)
      (endpoint_bounds hM).1 (endpoint_bounds hM).2)
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 6] with B hb
  rw [bareSum, ← sum_fiberwise_of_maps_to (s := scales B) (t := primes.powerset)
    (g := pattern) (fun m _ => pattern_mem m) (gross B), sum_div]
  refine sum_congr rfl (fun M hM => ?_)
  have hf := cap_fiber_eq hM B
  let F := fun m : ℕ => (tree M).eval ((m:ℝ) / B)
  have h0 : F 1 = 0 := by simpa [F] using tree_zero_at_one hb M
  have he : ∑ m ∈ fiber primes M (endpoint M) B, F m =
      ∑ m ∈ (scales B).filter (fun m => pattern m = M), F m := by
    rw [hf]
    by_cases h1 : 1 ∈ fiber primes M (endpoint M) B
    · simpa [h0] using (sum_erase_add _ F h1).symm
    · rw [erase_eq_of_notMem h1]
  unfold avg
  rw [he]
  refine congrArg (fun z : ℝ => z / B) (sum_congr rfl (fun m hm => ?_))
  obtain ⟨hm, hpat⟩ := mem_filter.mp hm
  unfold F
  rw [← hpat]
  exact eval_price (by omega) hm

def maskedMean : ℝ := (rawMomentSum 1 capPrimes8 1 capVal8 : ℝ) / 2

theorem masked_limit :
    Tendsto (fun B : ℕ => maskedSum B / B) atTop (𝓝 maskedMean) := by
  have hc : 0 < capVal8 := by norm_num [capVal8]
  have h := capScales_finiteMask_div_tendsto capPrimes8 capVal8 primes
    (by exact Finset.Subset.refl _) primes_prime hc 1 (by decide)
  have he : ∀ m : ℕ, maskFactor primes.toList m = maskFactor capPrimes8 m := by
    intro m
    rw [maskFactor, maskFactor, toList_toFinset]
  have hbase := cappedMask_base (ps:=capPrimes8) (by decide) (by decide) hc 1
  unfold cappedMask at hbase
  simp only [he, pow_one, Nat.cast_one, one_add_one_eq_two, ← Rat.cast_sum] at h
  unfold maskedMean
  rw [← hbase]
  simp only [pow_one, one_add_one_eq_two]
  refine h.congr (fun B => ?_)
  unfold maskedSum maskedWeight scales
  rw [← sum_div, div_div, sq]



lemma budget_margin : maskedMean < (directBudget:ℝ) + Z8 / 3 := by
  have h₁ : (rawMomentSum 1 capPrimes8 1 capVal8 : ℝ) ≤
      264560525401489219804 / 1000000000000000000000 := by
    simpa using (Rat.cast_le (K:=ℝ)).mpr cap8_rawMoment_bounds.2.2.2.1
  have h₂ : (89 : ℝ) / 1000 < directBudget := by
    simpa using (Rat.cast_lt (K:=ℝ)).mpr directBudget_lower
  unfold maskedMean
  linarith only [h₁, h₂, Z8_lower]

theorem eventual_direct :
    ∀ᶠ B : ℕ in atTop, (1 - 1 / (3:ℝ)) * totalWeight B ≤ directTotal B := by
  have h := masked_limit.eventually_lt (bare_limit.add (weight_ratio.div_const 3)) budget_margin
  filter_upwards [h, eventually_gt_atTop (0:ℕ)] with B he hb
  have hb' : (0:ℝ) < B := by exact_mod_cast hb
  have hsum := sum_le_sum (s:=scales B) (fun m hm => direct_deficit hm)
  rw [sum_sub_distrib, sum_add_distrib, sum_sub_distrib, sum_sub_distrib] at hsum
  change maskedSum B - directTotal B ≤ maskedSum B - bareSum B +
      (maskedSum B - totalWeight B) at hsum
  change maskedSum B / B < bareSum B / B + totalWeight B / B / 3 at he
  rw [div_right_comm (totalWeight B), ← add_div, div_lt_div_iff_of_pos_right hb'] at he
  linarith only [he, hsum]

end OddZetaCount.Round50.Direct
