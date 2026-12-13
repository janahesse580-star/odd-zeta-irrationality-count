import OddZetaCount.PriceProbability
import OddZetaCount.PriceAffineLimit
import OddZetaCount.EulerMoments

/-!
# Reduction of the greedy price limit to the finite price trees

We group the actual decreasing-price traversal by the truncated type
and the interpolation mask. The residual Euler limit on each type gives
the limiting weighted mass. The strict half-mass inequality then needs
only a faithful affine-tree model and ten rational integral bounds.
-/

noncomputable section
set_option autoImplicit false

namespace OddZetaCount.PriceCubic

open Filter Round50 RankAllocation Finset

variable {k : ℕ}

def typeSum (T : PriceModel k) (A : Finset ℕ) (i : priceNodes) (z : PriceType k)
    (B : ℕ) : ℝ :=
  pricePrefix (typePrimes z ∪ extraPrimes) (z.2.2.val ∪ A) (scaleDiv z) (T z i).eval 1 B

private lemma scaled_one {P M : Finset ℕ} {B d n : ℕ} (hB : 0 < B) (hd : 0 < d) :
    n ∈ scaledFiber P M d 1 B ↔
      0 < n ∧ (∀ p ∈ P, p ∣ n ↔ p ∈ M) ∧ d*n ≤ B := by
  have hb : 0 < (B : ℝ) := by exact_mod_cast hB
  rw [scaledFiber_iff hB hd zero_le_one, Rat.cast_one, div_le_iff₀ hb, one_mul]
  exact and_congr_right' (and_congr_right' (by norm_cast))

open Classical in
lemma type_image {B : ℕ} (hB : 0 < B) {A : Finset ℕ} (hA : A ∈ extraPrimes.powerset)
    (z : PriceType k) :
    ((Icc 1 B).filter (fun m => Matches z m ∧ scaleMask m = A)) =
      (scaledFiber (typePrimes z ∪ extraPrimes) (z.2.2.val ∪ A) (scaleDiv z) 1 B).image
        (fun n => scaleDiv z * n) := by
  ext m
  have hd := scaleDiv_pos z
  constructor
  · intro hm
    obtain ⟨hmb,hz,ha⟩ := mem_filter.mp hm
    obtain ⟨n,rfl⟩ := scaleDiv_dvd hz
    obtain ⟨hn,hnb⟩ := mem_Icc.mp hmb
    have hn0 : 0 < n := by
      by_contra! h
      simp [Nat.eq_zero_of_le_zero h] at hn
    exact mem_image.mpr ⟨n,(scaled_one hB hd).mpr
      ⟨hn0,(combined_iff z hA n).mpr ⟨hz,ha⟩,hnb⟩,rfl⟩
  · intro hm
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hm
    obtain ⟨hn0,hmask,hnb⟩ := (scaled_one hB hd).mp hn
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨mul_pos hd hn0,hnb⟩,(combined_iff z hA n).mp hmask⟩

open Classical in
lemma typeSum_eq (T : PriceModel k) {B : ℕ} (hB : 0 < B)
    {A : Finset ℕ} (hA : A ∈ extraPrimes.powerset) (i : priceNodes) (z : PriceType k) :
    typeSum T A i z B =
      ∑ m ∈ Icc 1 B, if Matches z m ∧ scaleMask m = A then
        omitted m * (T z i).eval ((m : ℝ) / B) else 0 := by
  rw [← sum_filter, type_image hB hA z,
    sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left (scaleDiv_pos z) h)]
  unfold typeSum pricePrefix
  refine sum_congr rfl fun n hn => ?_
  have hn0 := ((scaled_one hB (scaleDiv_pos z)).mp hn).1
  rw [omitted, omitted, outsideMask_unchanged z hn0, Nat.cast_mul]

private lemma nodeSum_extended (B : ℕ) (A : Finset ℕ) (i : priceNodes) :
    maskedNodeSum B A i = ∑ m ∈ Icc 1 B, if scaleMask m = A then
      omitted m * (if m ∈ scales B then barePrice B i m else 0) else 0 := by
  let f (m : ℕ) := if scaleMask m = A then
      omitted m * (if m ∈ scales B then barePrice B i m else 0) else 0
  have hS : scales B ⊆ Icc 1 B := by
    intro m hm
    obtain ⟨h1,h2⟩ := mem_Icc.mp (mem_filter.mp hm).1
    exact mem_Icc.mpr ⟨by omega,h2⟩
  calc
    _ = ∑ m ∈ scales B, f m := by
      refine sum_congr rfl fun m hm => ?_
      simp only [f,ite_eq_left hm,omitted]
    _ = _ := sum_subset hS fun m _ hm => by simp [f,hm]

/-- No multiplicity is lost when the summation variable is divided by
the indicated powers of two and three. -/
theorem nodeSum_grouped {T : PriceModel k} (hT : ModelsPrices T)
    {A : Finset ℕ} (hA : A ∈ extraPrimes.powerset) (i : priceNodes) :
    ∀ᶠ B : ℕ in atTop, maskedNodeSum B A i = ∑ z : PriceType k, typeSum T A i z B := by
  classical
  filter_upwards [hT, eventually_gt_atTop (0 : ℕ)] with B hmodel hB
  simp_rw [typeSum_eq T hB hA i]
  rw [nodeSum_extended]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun m hm => ?_
  obtain ⟨z,hz,hu⟩ := type_unique k m
  rw [sum_eq_single_of_mem z (mem_univ z)]
  · simp only [hz,true_and,hmodel m hm z hz i]
  · intro z' _ hn
    exact ite_eq_right (fun h => hn (hu z' h.1))

theorem type_limit (T : PriceModel k) {A : Finset ℕ} (hA : A ∈ extraPrimes.powerset)
    (i : priceNodes) (z : PriceType k) :
    Tendsto (fun B : ℕ => typeSum T A i z B / B) atTop
      (nhds (residual * prob extraPrimes A *
        ((typeDensity z : ℝ) * ((T z i).mass 0 1 : ℝ)))) := by
  have hs : z.2.2.val ∪ A ⊆ typePrimes z ∪ extraPrimes :=
    union_subset_union (typeMask_sub z) (mem_powerset.mp hA)
  have h := tree_limit (combined_sub z) hs (scaleDiv_pos z) (T z i)
  rw [mul_div_assoc, prob_combined z hA] at h
  unfold typeSum
  convert h using 2
  ring

/-- The masked limits follow from the tree representations. -/
theorem masked_limits_of_model {T : PriceModel k} (hT : ModelsPrices T) :
    MaskedNodeLimits (fun i => (typeIntegral T i : ℝ)) := by
  intro A hA i
  have h := tendsto_finsetSum univ (fun z _ => type_limit T hA i z)
  have he : residual * prob extraPrimes A * (typeIntegral T i : ℝ) =
      ∑ z : PriceType k, residual * prob extraPrimes A *
        ((typeDensity z : ℝ) * ((T z i).mass 0 1 : ℝ)) := by
    unfold typeIntegral
    push_cast
    rw [mul_sum]
  rw [he]
  refine h.congr' ?_
  filter_upwards [nodeSum_grouped hT hA i] with B hB
  rw [hB,sum_div]

/-- The full greedy field of PriceLimits from a faithful finite model and
ten rational mass bounds. All Euler and interpolation inputs are proved. -/
theorem greedy_of_price_model {T : PriceModel k} (hT : ModelsPrices T)
    (hI : ∀ i : priceNodes, integralFloor i.val ≤ typeIntegral T i) :
    ∃ a : ℝ, Z8 / 2 < a ∧ Tendsto (fun B : ℕ => greedyTotal B / B) atTop (nhds a) :=
  greedy_price_limit (masked_limits_of_model hT)
    (fun i => (Rat.cast_le (K := ℝ)).mpr (hI i)) interpolation_weightedTable_above_half

end OddZetaCount.PriceCubic
