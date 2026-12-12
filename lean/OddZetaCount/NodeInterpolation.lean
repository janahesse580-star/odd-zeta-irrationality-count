import OddZetaCount.GreedyAllocation
import OddZetaCount.Round50

/-!
# The ten interpolation nodes in Round 50

The Euler products determine the interpolation parameter. On each
interval the two adjacent nodes have the affine barycentric weights,
multiplied by the omitted Euler factor Y. At and beyond 0.40 the last
node receives all the weight. We prove the hypotheses on the node
weights in the greedy allocation theorem and apply it to the eight-prime
cap with the interpolation cutoff 100000.
-/

noncomputable section
set_option autoImplicit false

namespace OddZetaCount.RankAllocation

open Finset Polynomial Round50

/-- The ten thresholds are indexed by their rational offsets. -/
def priceNodes : Finset ℚ :=
  {0, 1/100, 2/100, 3/100, 5/100, 8/100, 12/100, 20/100, 30/100, 40/100}

lemma priceNodes_nonneg (i : priceNodes) : 0 ≤ i.val := by
  have h := i.property
  simp only [priceNodes, mem_insert, mem_singleton] at h
  rcases h with h|h|h|h|h|h|h|h|h|h <;> rw [h] <;> norm_num

/-- Threshold of the decreasing greedy traversal at node i. -/
def nodePrice (c : ℝ) (i : priceNodes) : ℝ := (1 + (i.val : ℝ)) * c / 2

lemma nodePrice_nonneg {c : ℝ} (hc : 0 ≤ c) (i : priceNodes) :
    0 ≤ nodePrice c i := by
  have hi : 0 ≤ (i.val : ℝ) := by exact_mod_cast priceNodes_nonneg i
  unfold nodePrice
  positivity

def clampedOffset (t : ℚ) : ℚ := min (40/100) (max 0 t)

private lemma lower_nonempty (t : ℚ) :
    (priceNodes.filter (fun i => i ≤ clampedOffset t)).Nonempty := by
  refine ⟨0, mem_filter.mpr ⟨mem_insert_self _ _, ?_⟩⟩
  exact le_min (by norm_num) (le_max_left _ _)

private lemma upper_nonempty (t : ℚ) :
    (priceNodes.filter (fun i => clampedOffset t ≤ i)).Nonempty := by
  exact ⟨40/100, mem_filter.mpr ⟨by simp [priceNodes], min_le_left _ _⟩⟩

/-- Greatest node at or below the clamped offset. -/
def lowerNode (t : ℚ) : priceNodes :=
  ⟨_, (mem_filter.mp (max'_mem _ (lower_nonempty t))).1⟩

/-- Least node at or above the clamped offset. -/
def upperNode (t : ℚ) : priceNodes :=
  ⟨_, (mem_filter.mp (min'_mem _ (upper_nonempty t))).1⟩

lemma adjacent_bounds (t : ℚ) :
    (lowerNode t).val ≤ clampedOffset t ∧ clampedOffset t ≤ (upperNode t).val :=
  ⟨(mem_filter.mp (max'_mem _ (lower_nonempty t))).2,
   (mem_filter.mp (min'_mem _ (upper_nonempty t))).2⟩

/-- The upper node gets zero share when the parameter equals a node. -/
def upperShare (t : ℚ) : ℚ :=
  (clampedOffset t - (lowerNode t).val) / ((upperNode t).val - (lowerNode t).val)

lemma upperShare_spec (t : ℚ) :
    0 ≤ upperShare t ∧ upperShare t ≤ 1 ∧
      (1 - upperShare t) * (lowerNode t).val + upperShare t * (upperNode t).val =
      clampedOffset t := by
  obtain ⟨hl,hu⟩ := adjacent_bounds t
  unfold upperShare
  rcases (hl.trans hu).eq_or_lt with heq|hlt
  · have he : clampedOffset t = (lowerNode t).val := le_antisymm (hu.trans_eq heq.symm) hl
    simp [he, heq]
  · have hd := sub_pos.mpr hlt
    refine ⟨div_nonneg (sub_nonneg.mpr hl) hd.le, (div_le_iff₀ hd).mpr (by linarith), ?_⟩
    field_simp
    ring

/-- Weights with the common Euler factor included. -/
def offsetWeight (Y t : ℚ) (i : priceNodes) : ℝ :=
  (if i = lowerNode t then (Y : ℝ) * (1 - (upperShare t : ℝ)) else 0) +
  (if i = upperNode t then (Y : ℝ) * (upperShare t : ℝ) else 0)

theorem offsetWeight_nonneg {Y : ℚ} (hY : 0 ≤ Y) (t : ℚ) (i : priceNodes) :
    0 ≤ offsetWeight Y t i := by
  have hy : 0 ≤ (Y : ℝ) := by exact_mod_cast hY
  have h0 : 0 ≤ (upperShare t : ℝ) := by exact_mod_cast (upperShare_spec t).1
  have h1 : (upperShare t : ℝ) ≤ 1 := by exact_mod_cast (upperShare_spec t).2.1
  exact add_nonneg (ite_nonneg (mul_nonneg hy (sub_nonneg.mpr h1)) le_rfl)
    (ite_nonneg (mul_nonneg hy h0) le_rfl)

theorem offsetWeight_total (Y t : ℚ) : ∑ i, offsetWeight Y t i = (Y : ℝ) := by
  simp [offsetWeight, sum_add_distrib]
  ring

/-- Affine interpolation is exact for any real table of node prices. -/
theorem offsetWeight_apply (Y t : ℚ) (f : priceNodes → ℝ) :
    ∑ i, offsetWeight Y t i * f i =
      (Y : ℝ) * (1 - (upperShare t : ℝ)) * f (lowerNode t) +
      (Y : ℝ) * (upperShare t : ℝ) * f (upperNode t) := by
  simp [offsetWeight, add_mul, ite_mul, sum_add_distrib]

theorem offsetWeight_price (Y t : ℚ) (c : ℝ) :
    ∑ i, offsetWeight Y t i * nodePrice c i =
      (Y : ℝ) * (1 + (clampedOffset t : ℝ)) * c / 2 := by
  have he := congrArg (fun x : ℚ => (x : ℝ)) (upperShare_spec t).2.2
  push_cast at he
  rw [offsetWeight_apply, ← he]
  unfold nodePrice
  ring

/-- Product over the additional primes of the interpolation mask. -/
def finiteMask (P Q : List ℕ) (m : ℕ) : ℚ :=
  ∏ p ∈ (m.primeFactors \ P.toFinset).filter (fun p => p ∈ Q.toFinset),
    (1 - 1 / (p : ℚ))

lemma outsideMask_split {P Q : List ℕ} (hPQ : P ⊆ Q) (m : ℕ) :
    outsideMask P m = finiteMask P Q m * outsideMask Q m := by
  have htail : (m.primeFactors \ P.toFinset).filter (fun p => p ∉ Q.toFinset) =
      m.primeFactors \ Q.toFinset := by
    ext p
    simp only [mem_filter, mem_sdiff, List.mem_toFinset]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, fun hp => h.2 (hPQ hp)⟩, h.2⟩⟩
  unfold outsideMask finiteMask
  rw [← htail, prod_filter_mul_prod_filter_not]

private lemma partial_product_unit {T : Finset ℕ} {m : ℕ} (hT : T ⊆ m.primeFactors) :
    0 < ∏ p ∈ T, (1 - 1 / (p : ℚ)) ∧ ∏ p ∈ T, (1 - 1 / (p : ℚ)) ≤ 1 := by
  have hp : ∀ p ∈ T, 0 < 1 - 1 / (p : ℚ) := by
    intro p h
    have h2 : (1 : ℚ) < (p : ℚ) := by
      exact_mod_cast (Nat.prime_of_mem_primeFactors (hT h)).one_lt
    have h0 : 0 < (p : ℚ) := lt_trans zero_lt_one h2
    exact sub_pos.mpr ((div_lt_iff₀ h0).mpr (by simpa using h2))
  refine ⟨prod_pos hp, ?_⟩
  exact prod_le_one₀ (fun p h => (hp p h).le) (fun p _ => sub_le_self _ (by positivity))

/-- Given Y and the product W beyond the interpolation cutoff, the
parameter W/Y - 1 is exactly 1/V - 1 for the intervening product V. -/
theorem interpolation_parameter {P Q : List ℕ} (hPQ : P ⊆ Q) (m : ℕ) :
    outsideMask Q m / outsideMask P m - 1 = 1 / finiteMask P Q m - 1 := by
  have hW : 0 < outsideMask Q m := (partial_product_unit (m := m)
    (show m.primeFactors \ Q.toFinset ⊆ m.primeFactors from sdiff_subset)).1
  have hV : 0 < finiteMask P Q m := (partial_product_unit (m := m)
    (show (m.primeFactors \ P.toFinset).filter (fun p => p ∈ Q.toFinset) ⊆ m.primeFactors
      from (filter_subset _ _).trans sdiff_subset)).1
  rw [outsideMask_split hPQ m]
  field_simp

/-- On the final half-line the clamped price can only decrease. -/
theorem clamped_offset_bound {P Q : List ℕ} (hPQ : P ⊆ Q) (m : ℕ) :
    outsideMask P m * (1 + clampedOffset (outsideMask Q m / outsideMask P m - 1)) ≤ 1 := by
  have hW : 0 < outsideMask Q m ∧ outsideMask Q m ≤ 1 :=
    partial_product_unit (m := m) sdiff_subset
  have hV : 0 < finiteMask P Q m ∧ finiteMask P Q m ≤ 1 :=
    partial_product_unit (m := m) ((filter_subset _ _).trans sdiff_subset)
  rw [interpolation_parameter hPQ, outsideMask_split hPQ]
  have ht : 0 ≤ 1 / finiteMask P Q m - 1 :=
    sub_nonneg.mpr ((le_div_iff₀ hV.1).mpr (by simpa using hV.2))
  have hcl : clampedOffset (1 / finiteMask P Q m - 1) ≤ 1 / finiteMask P Q m - 1 := by
    unfold clampedOffset
    rw [max_eq_right ht]
    exact min_le_right _ _
  calc
    _ ≤ finiteMask P Q m * outsideMask Q m * (1 + (1 / finiteMask P Q m - 1)) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl hcl) (mul_pos hV.1 hW.1).le
    _ = outsideMask Q m := by
      have hpos := hV.1
      field_simp
      ring
    _ ≤ 1 := hW.2

/-- The coefficient table passed to the greedy allocation. -/
def interpolationWeight (Y W : ℚ) : priceNodes → ℝ := offsetWeight Y (W / Y - 1)

/-- All three scalar conditions on interpolation weights. -/
theorem interpolation_bounds {P Q : List ℕ} (hPQ : P ⊆ Q) {c : ℝ} (hc : 0 ≤ c) (m : ℕ) :
    let A := nodeWeights P Q interpolationWeight m
    (∀ i, 0 ≤ A i) ∧ (∑ i, A i = (outsideMask P m : ℝ)) ∧
      ∑ i, A i * nodePrice c i ≤ c / 2 := by
  intro A
  have hY : 0 < outsideMask P m := (partial_product_unit (m := m)
    (show m.primeFactors \ P.toFinset ⊆ m.primeFactors from sdiff_subset)).1
  refine ⟨offsetWeight_nonneg hY.le _, offsetWeight_total _ _, ?_⟩
  unfold A nodeWeights interpolationWeight
  rw [offsetWeight_price]
  have hbound := (Rat.cast_le (K := ℝ)).mpr (clamped_offset_bound hPQ m)
  push_cast at hbound
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_left hc hbound) (by norm_num)

/-- All primes through the cutoff used for interpolation. -/
def interpolationPrimes : List ℕ := (Nat.primesBelow 100001).toList

lemma capPrimes8_subset_interpolationPrimes : capPrimes8 ⊆ interpolationPrimes := by
  have h : ∀ p ∈ capPrimes8, p < 100001 ∧ p.Prime := by decide
  intro p hp
  rw [interpolationPrimes, mem_toList, Nat.mem_primesBelow]
  exact h p hp

/-- For the eight-prime mask this is exactly the finite product V over
19 < p ≤ 100000 dividing m. -/
theorem finiteMask_round50 {m : ℕ} (hm : 0 < m) :
    finiteMask capPrimes8 interpolationPrimes m =
      ∏ p ∈ (Nat.primesBelow 100001).filter (fun p => 19 < p ∧ p ∣ m),
        (1 - 1 / (p : ℚ)) := by
  have hall : ∀ p : Fin 20, p.val.Prime → p.val ∈ capPrimes8 := by decide
  have hsmall : ∀ p ∈ capPrimes8, p ≤ 19 := by decide
  unfold finiteMask
  refine prod_congr ?_ (fun p _ => rfl)
  ext p
  simp only [mem_filter, mem_sdiff, List.mem_toFinset, interpolationPrimes, mem_toList]
  constructor
  · rintro ⟨⟨hp, hn⟩, hQ⟩
    obtain ⟨hp', hdiv, _⟩ := Nat.mem_primeFactors.mp hp
    refine ⟨hQ, ?_, hdiv⟩
    by_contra! h
    exact hn (hall ⟨p, by omega⟩ hp')
  · rintro ⟨hQ, hgt, hdiv⟩
    have hp := (Nat.mem_primesBelow.mp hQ).2
    exact ⟨⟨Nat.mem_primeFactors.mpr ⟨hp, hdiv, hm.ne'⟩,
      fun h => not_le_of_gt hgt (hsmall p h)⟩, hQ⟩

/-- The exact q = 2 price, including the finite-product interpolation. -/
def round50GreedyPrice (B : ℕ) : ℕ → ℝ :=
  greedyBlend (capScales capPrimes8 capVal8 B) B (maskedWeight capPrimes8 B)
    (nodePrice capVal8) (nodeWeights capPrimes8 interpolationPrimes interpolationWeight)

/-- The eight-prime orbit-loss inequality with all threshold and interpolation
conditions discharged. The remaining arithmetic estimates concern the slope,
the two price totals, and the clipped losses for larger support. -/
theorem round50_rank_loss {r B u : ℕ} {ε : ℝ}
    (hB : 0 < B) (hu : 0 < u) (hε : 0 ≤ ε)
    {idx : Fin r → ℕ} (hidx : StrictMono idx) (hexp : ∀ i, 0 < idx i) :
    let S := capScales capPrimes8 capVal8 B
    let w := fun m => (Nat.totient m : ℝ) / B
    let Z := ∑ m ∈ S, (Nat.totient m : ℝ)
    let D := Z / (B * (u : ℝ))
    r + u = S.card →
    (capVal8 : ℝ) ≤ D →
    (∑ m ∈ S, w m) / 2 - ε ≤ ∑ m ∈ S, round50GreedyPrice B m →
    (1 - 1 / (3 : ℝ)) * ∑ m ∈ S, w m - ε ≤
      ∑ m ∈ S, capDirectPrice capPrimes8 capVal8 B 3 m →
    (∀ q : ℕ, 4 ≤ q → ∑ m ∈ S,
      max (w m - discount S capVal8 q m) 0 ≤ (∑ m ∈ S, w m) / q + ε) →
    ∀ R : ℕ → ℚ[X], Eliminates S idx R → (∃ m ∈ S, R m ≠ 0) →
      let J := S.filter (fun m => combinedPoly S R m ≠ 0)
      Z - ∑ d ∈ J, (Nat.totient d : ℝ) ≤
        Z / u * ((u : ℝ) - polynomialRank S R + 1) + B * ε := by
  intro S w Z D hr hD
  have hc : 0 ≤ (capVal8 : ℝ) := by norm_num [capVal8]
  have hP : ∀ p ∈ capPrimes8, p.Prime := by decide
  have hPQ := capPrimes8_subset_interpolationPrimes
  have h := interpolation_bounds hPQ hc
  exact cap_rank_loss_of_prices (c := capVal8) hP (by decide) (by decide) (by decide)
    hPQ hB hu hε hc hidx hexp interpolationWeight (nodePrice capVal8)
    (nodePrice_nonneg hc) hr hD (fun m _ => (h m).1) (fun m _ => (h m).2.1)
    (fun m _ => (h m).2.2)

end OddZetaCount.RankAllocation
