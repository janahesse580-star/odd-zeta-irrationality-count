import OddZetaCount.FullGridRank

/-!
# Support order statistics and Möbius allocations

The finite rank estimate for the new full-grid method.  The conditions on
the allocation are pointwise row capacities and a total lower bound.
The argument includes the quotient-rank obstruction, the choice of the
order statistic, and the Möbius inversion which routes surviving weights.
-/

noncomputable section
set_option autoImplicit false

namespace OddZetaCount.RankAllocation

open Finset Polynomial ArithmeticFunction

/-- The support size counts all multiples, including non-squarefree multipliers. -/
def supportSize (S : Finset ℕ) (m : ℕ) : ℕ :=
  (S.filter (fun d => m ∣ d)).card

/-- Möbius inversion can route a cancelled raw column only through such proper multiples. -/
def routes (m d : ℕ) : Prop :=
  m ∣ d ∧ m ≠ d ∧ moebius (d / m) ≠ 0

instance (m d : ℕ) : Decidable (routes m d) := by unfold routes; infer_instance

/-- The unspent part of a cancelled column's price. -/
def charge (D : ℝ) (q t : ℕ) (a : ℝ) : ℝ :=
  max (a - D / q * max ((q : ℝ) - t) 0) 0

/-- Sum of the Möbius function over a divisibility interval of a closed scale set. -/
lemma interval_moebius {S : Finset ℕ}
    (hpos : ∀ i ∈ S, 0 < i)
    (hclosed : ∀ i ∈ S, ∀ j : ℕ, 2 ≤ j → j ∣ i → j ∈ S)
    {m k : ℕ} (hm : 2 ≤ m) (hk : k ∈ S) :
    ∑ d ∈ (S.filter (fun d => m ∣ d)).filter (fun d => d ∣ k), moebius (d / m) =
      if k = m then (1 : ℤ) else 0 := by
  have hmp : 0 < m := by omega
  by_cases hmk : m ∣ k
  · have hn : k / m ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (hpos k hk) hmk) hmp).ne'
    have hid : k / m = 1 ↔ k = m := by
      constructor
      · intro h
        simpa [h] using (Nat.div_mul_cancel hmk).symm
      · intro h
        subst k
        exact Nat.div_self hmp
    have heq : ∑ d ∈ (S.filter (fun d => m ∣ d)).filter (fun d => d ∣ k),
        moebius (d / m) = ∑ a ∈ (k / m).divisors, moebius a := by
      symm
      refine sum_bij (fun a _ => m * a) ?_ ?_ ?_ ?_
      · intro a ha
        have hdiv : m * a ∣ k := by
          have h := Nat.mul_dvd_mul_left m (Nat.mem_divisors.mp ha).1
          rwa [Nat.mul_div_cancel' hmk] at h
        have hge : m ≤ m * a := Nat.le_mul_of_pos_right _ (Nat.pos_of_mem_divisors ha)
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨hclosed k hk _ (hm.trans hge) hdiv,
          dvd_mul_right _ _⟩, hdiv⟩
      · intro a _ b _ hab
        exact Nat.mul_left_cancel hmp hab
      · intro d hd
        obtain ⟨hs, hdk⟩ := mem_filter.mp hd
        have hmd := (mem_filter.mp hs).2
        refine ⟨d / m, Nat.mem_divisors.mpr ⟨?_, hn⟩, Nat.mul_div_cancel' hmd⟩
        apply (Nat.mul_dvd_mul_iff_left hmp).mp
        rwa [Nat.mul_div_cancel' hmd, Nat.mul_div_cancel' hmk]
      · intro a _
        rw [Nat.mul_div_cancel_left _ hmp]
    rw [heq, ← coe_mul_zeta_apply, moebius_mul_coe_zeta, ArithmeticFunction.one_apply]
    simp only [hid]
  · have hne : k ≠ m := by rintro rfl; exact hmk (dvd_refl _)
    rw [ite_eq_right hne]
    apply sum_eq_zero
    intro d hd
    obtain ⟨hs, hdk⟩ := mem_filter.mp hd
    exact (hmk (dvd_trans (mem_filter.mp hs).2 hdk)).elim

/-- Inversion of the combined polynomial transform on a closed finite set. -/
theorem combinedPoly_inversion {S : Finset ℕ}
    (hpos : ∀ i ∈ S, 0 < i)
    (hclosed : ∀ i ∈ S, ∀ j : ℕ, 2 ≤ j → j ∣ i → j ∈ S)
    (P : ℕ → ℚ[X]) {m : ℕ} (hm : m ∈ S) (hm2 : 2 ≤ m) :
    ∑ d ∈ S.filter (fun d => m ∣ d), moebius (d / m) • combinedPoly S P d = P m := by
  calc
    _ = ∑ d ∈ S.filter (fun d => m ∣ d),
          ∑ k ∈ S, if d ∣ k then moebius (d / m) • P k else 0 := by
      refine sum_congr rfl fun d _ => ?_
      rw [combinedPoly, smul_sum, sum_filter]
    _ = ∑ k ∈ S, if k = m then P m else 0 := by
      rw [sum_comm]
      refine sum_congr rfl fun k hk => ?_
      rw [← sum_filter, ← sum_smul, interval_moebius hpos hclosed hm2 hk]
      by_cases h : k = m <;> simp [h]
    _ = P m := by simp [hm]

/-- Every cancelled raw column can be routed to a surviving combined row. -/
theorem route_exists {S : Finset ℕ}
    (hpos : ∀ i ∈ S, 2 ≤ i)
    (hclosed : ∀ i ∈ S, ∀ j : ℕ, 2 ≤ j → j ∣ i → j ∈ S)
    (P : ℕ → ℚ[X]) {m : ℕ} (hm : m ∈ S) (hp : P m ≠ 0) (hq : combinedPoly S P m = 0) :
    ∃ d ∈ S, combinedPoly S P d ≠ 0 ∧ routes m d := by
  by_contra! h
  apply hp
  have hpositive : ∀ i ∈ S, 0 < i := fun i hi => lt_of_lt_of_le (by decide) (hpos i hi)
  rw [← combinedPoly_inversion hpositive hclosed P hm (hpos m hm)]
  apply sum_eq_zero
  intro d hd
  obtain ⟨hdS, hmd⟩ := mem_filter.mp hd
  by_cases hz : combinedPoly S P d = 0
  · rw [hz, smul_zero]
  have hne : m ≠ d := by rintro rfl; exact hz hq
  have hh : moebius (d / m) = 0 := by
    by_contra hμ
    exact h d hdS hz ⟨hmd, hne, hμ⟩
  rw [hh, zero_smul]

/-- The cheapest h+1 rows yield a deficit estimate, including multiplicities of ties. -/
lemma support_order {I : Finset ℕ} {t : ℕ → ℕ} {h u b : ℕ}
    (hbig : h < I.card) (htwo : ∀ m ∈ I, 2 ≤ t m)
    (hmin : ∀ T ⊆ I, T.card = h + 1 → u ≤ b + ∑ m ∈ T, t m) :
    ∃ q : ℕ, 2 ≤ q ∧
      ∑ m ∈ I, max ((q : ℝ) - t m) 0 ≤ q * ((h : ℝ) + 1) - (u - (b : ℝ)) := by
  obtain ⟨T, hT, hbest⟩ := exists_min_image (I.powersetCard (h+1))
    (fun R => ∑ m ∈ R, t m) (powersetCard_nonempty.mpr hbig)
  obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hT
  have hne : T.Nonempty := card_pos.mp (by omega)
  obtain ⟨j, hj, hmax⟩ := exists_max_image T t hne
  have hout : ∀ i ∈ I, i ∉ T → t j ≤ t i := by
    intro i hi hiT
    have hi' : i ∉ T.erase j := fun hm => hiT (mem_of_mem_erase hm)
    have hswap : insert i (T.erase j) ∈ I.powersetCard (h+1) := by
      apply mem_powersetCard.mpr
      constructor
      · exact insert_subset hi ((erase_subset _ _).trans hsub)
      · rw [card_insert_of_notMem hi', card_erase_of_mem hj]
        omega
    have hle := hbest _ hswap
    rw [sum_insert hi'] at hle
    have hsum := add_sum_erase T t hj
    omega
  refine ⟨t j, htwo j (hsub hj), ?_⟩
  have hs : (u : ℝ) ≤ b + ∑ m ∈ T, (t m : ℝ) := by
    exact_mod_cast hmin T hsub hcard
  calc
    _ = ∑ m ∈ T, max ((t j : ℝ) - t m) 0 := by
      symm
      refine sum_subset hsub ?_
      intro i hi hiT
      have hle : (t j : ℝ) ≤ t i := by exact_mod_cast hout i hi hiT
      exact max_eq_right (sub_nonpos.mpr hle)
    _ = ∑ m ∈ T, ((t j : ℝ) - t m) := by
      apply sum_congr rfl
      intro i hi
      have hle : (t i : ℝ) ≤ t j := by exact_mod_cast hmax i hi
      exact max_eq_left (sub_nonneg.mpr hle)
    _ ≤ _ := by
      rw [sum_sub_distrib, sum_const, nsmul_eq_mul, hcard]
      push_cast
      linarith

/-- The actual restricted support row of a full grid. -/
def row (A : Finset ℕ) (d m : A) : ℚ := if d.val ∣ m.val then 1 else 0

/-- Indices of raw columns whose own combined row vanishes. -/
def cancelled (A J : Finset ℕ) : Finset A :=
  univ.filter (fun d : A => d.val ∉ J)

/-- Quotient rank of the restricted cancelled rows. -/
def cancelledRank (A J : Finset ℕ) (E : Submodule ℚ (A → ℚ)) : ℕ :=
  Module.finrank ℚ ↥((Submodule.span ℚ (row A '' (cancelled A J : Set A))).map E.mkQ)

/-- If h+1 rows had total support at most u-b, triangular independence modulo the
elimination subspace would contradict their actual quotient rank. -/
lemma support_lower_bound {S A J : Finset ℕ} (hAS : A ⊆ S) (hpos : ∀ m ∈ A, 0 < m)
    (E : Submodule ℚ (A → ℚ)) (u : ℕ)
    (hmin : ∀ w ∈ E, w ≠ 0 → u - (S \ A).card + 1 ≤
      (univ.filter (fun m : A => w m ≠ 0)).card)
    (T : Finset ℕ) (hT : T ⊆ A \ J) (hc : T.card = cancelledRank A J E + 1) :
    u ≤ (S \ A).card + ∑ m ∈ T, supportSize S m := by
  classical
  by_contra! hsmall
  let C := univ.filter (fun d : A => d.val ∈ T)
  have hC : C ⊆ cancelled A J := by
    intro d hd
    exact mem_filter.mpr ⟨mem_univ _, (mem_sdiff.mp (hT (mem_filter.mp hd).2)).2⟩
  have hval : C.image Subtype.val = T := by
    ext d
    constructor
    · intro hd
      obtain ⟨e, he, rfl⟩ := mem_image.mp hd
      exact (mem_filter.mp he).2
    · intro hd
      have hdA := (mem_sdiff.mp (hT hd)).1
      exact mem_image.mpr ⟨⟨d,hdA⟩, mem_filter.mpr ⟨mem_univ _, hd⟩, rfl⟩
  have hcard : C.card = T.card := by
    rw [← hval, card_image_of_injective _ Subtype.val_injective]
  have hrank : Module.finrank ℚ ↥((Submodule.span ℚ (row A '' (C : Set A))).map E.mkQ)
      ≤ cancelledRank A J E :=
    Submodule.finrank_mono (Submodule.map_mono (Submodule.span_mono
      (Set.image_mono (coe_subset.mpr hC))))
  have hle : C.card ≤ cancelledRank A J E := by
    refine high_support_rows_le_h hpos E hmin C (row A) ?_ ?_ ?_ hrank
    · intro d _
      simp [row]
    · intro d _ m h
      by_contra hnd
      simp [row, hnd] at h
    · intro U hUC _
      let V := univ.filter (fun m : A => ∃ d ∈ U, row A d m ≠ 0)
      have hinc : V.image Subtype.val ⊆ T.biUnion (fun d => S.filter (fun m => d ∣ m)) := by
        intro m hm
        obtain ⟨i, hi, rfl⟩ := mem_image.mp hm
        obtain ⟨d, hd, hdi⟩ := (mem_filter.mp hi).2
        have hdT : d.val ∈ T := (mem_filter.mp (hUC hd)).2
        have hdiv : d.val ∣ i.val := by
          by_contra hnd
          simp [row, hnd] at hdi
        exact mem_biUnion.mpr ⟨d.val, hdT, mem_filter.mpr ⟨hAS i.property, hdiv⟩⟩
      have hsize := (card_le_card hinc).trans card_biUnion_le
      rw [card_image_of_injective _ Subtype.val_injective] at hsize
      change V.card ≤ _
      have hsize' : V.card ≤ ∑ m ∈ T, supportSize S m := hsize
      omega
  omega

/-- The only arithmetic assumptions on the new prices.  The last inequality
is a scalar lower bound on their sum, with allowed error ε. -/
structure Allocation (S : Finset ℕ) (w a : ℕ → ℝ) (D ε : ℝ) (q : ℕ) : Prop where
  nonneg : ∀ m ∈ S, 0 ≤ a m
  cap : ∀ m ∈ S, a m ≤ D * (1 - 1 / q)
  capacity : ∀ d ∈ S, a d +
    ∑ m ∈ S.filter (fun m => routes m d), charge D q (supportSize S m) (a m) ≤ w d
  total : (1 - 1/(q : ℝ)) * ∑ m ∈ S, w m - ε ≤ ∑ m ∈ S, a m

/-- All discounted charges from raw-but-cancelled columns can be paid by
the surplus of the surviving rows. The double sum counts every admissible
route, so it suffices that each of these columns has at least one route. -/
lemma route_charges {S I J : Finset ℕ} {w a : ℕ → ℝ} {D ε : ℝ} {q : ℕ}
    (hIS : I ⊆ S) (hJS : J ⊆ S) (hroute : ∀ m ∈ I, ∃ d ∈ J, routes m d)
    (ha : Allocation S w a D ε q) :
    (∑ d ∈ J, a d) + ∑ m ∈ I, charge D q (supportSize S m) (a m) ≤ ∑ d ∈ J, w d := by
  let g := fun m => charge D q (supportSize S m) (a m)
  have hg : ∀ m, 0 ≤ g m := fun _ => le_max_right _ _
  have hle : ∑ m ∈ I, g m ≤ ∑ d ∈ J, ∑ m ∈ S.filter (fun m => routes m d), g m := by
    simp only [sum_filter]
    rw [sum_comm]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hIS ?_)
    · refine sum_le_sum ?_
      intro m hm
      obtain ⟨d, hd, hmd⟩ := hroute m hm
      have h1 : ∀ i ∈ J, 0 ≤ if routes m i then g m else 0 :=
        fun i _ => ite_nonneg (hg m) le_rfl
      simpa only [ite_eq_left hmd] using (single_le_sum h1 hd)
    · intro m _ _
      exact sum_nonneg fun _ _ => ite_nonneg (hg m) le_rfl
  refine le_trans (add_le_add le_rfl hle) ?_
  rw [← sum_add_distrib]
  exact sum_le_sum (fun d hd => ha.capacity d (hJS hd))

/-- The weighted loss bound in the nontrivial rank branch. -/
lemma allocated_loss {S A J : Finset ℕ} {w a : ℕ → ℝ} {D ε : ℝ} {q u h : ℕ}
    (hAS : A ⊆ S) (hJS : J ⊆ S) (hD : 0 ≤ D) (hq : 2 ≤ q)
    (hz : ∑ m ∈ S, w m = D * u)
    (hroute : ∀ m ∈ A \ J, ∃ d ∈ J, routes m d)
    (hdeficit : ∑ m ∈ A \ J, max ((q : ℝ) - supportSize S m) 0
      ≤ q * ((h : ℝ) + 1) - (u - ((S \ A).card : ℝ)))
    (ha : Allocation S w a D ε q) :
    (∑ m ∈ S, w m) - ∑ d ∈ J, w d ≤ D * (((S \ A).card : ℝ) + h + 1) + ε := by
  let g := fun m => charge D q (supportSize S m) (a m)
  have hq0 : 0 < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hI : A \ J ⊆ A := sdiff_subset
  have hon : A \ (A \ J) ⊆ J := by
    intro m hm
    obtain ⟨hmA, hn⟩ := mem_sdiff.mp hm
    by_contra hmJ
    exact hn (mem_sdiff.mpr ⟨hmA, hmJ⟩)
  have hactive : ∑ m ∈ A \ (A \ J), a m ≤ ∑ d ∈ J, a d :=
    sum_le_sum_of_subset_of_nonneg hon fun i hi _ => ha.nonneg i (hJS hi)
  have hzero : ∑ m ∈ S \ A, a m ≤ ((S \ A).card : ℝ) * (D * (1 - 1 / q)) := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun m hm => ha.cap m (mem_sdiff.mp hm).1
  have hcost : ∑ m ∈ A \ J, a m ≤ (∑ m ∈ A \ J, g m) +
      D / q * (q * ((h : ℝ) + 1) - (u - ((S \ A).card : ℝ))) := by
    refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left hdeficit
      (div_nonneg hD hq0.le)))
    rw [mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro m _
    exact sub_le_iff_le_add.mp (le_max_left _ _)
  have hcharge : (∑ d ∈ J, a d) + ∑ m ∈ A \ J, g m ≤ ∑ d ∈ J, w d :=
    route_charges (hI.trans hAS) hJS hroute ha
  have hid : (1 - 1 / (q : ℝ)) * (∑ m ∈ S, w m) -
      ((S \ A).card : ℝ) * (D * (1 - 1 / q)) -
      D / q * (q * ((h : ℝ) + 1) - (u - ((S \ A).card : ℝ))) =
      (∑ m ∈ S, w m) - D * (((S \ A).card : ℝ) + h + 1) := by
    rw [hz]
    field_simp
    ring
  have hprice := ha.total
  rw [← sum_sdiff (f := a) hAS, ← sum_sdiff (f := a) hI] at hprice
  linarith only [hprice, hid, hcharge, hzero, hcost, hactive]

/-- The overlapping prices for q=2 have no need for a discount.  A plain
Möbius capacity then suffices even with no estimate on a row's length. -/
theorem allocation_two {S : Finset ℕ} {w a : ℕ → ℝ} {D ε : ℝ}
    (hD : 0 ≤ D) (ha : ∀ m ∈ S, 0 ≤ a m ∧ a m ≤ D / 2)
    (hcap : ∀ d ∈ S, a d + ∑ m ∈ S.filter (fun m => routes m d), a m ≤ w d)
    (htotal : (∑ m ∈ S, w m) / 2 - ε ≤ ∑ m ∈ S, a m) :
    Allocation S w a D ε 2 := by
  refine ⟨fun m hm => (ha m hm).1, ?_, ?_, ?_⟩
  · intro m hm
    push_cast
    linarith [(ha m hm).2]
  · intro d hd
    refine le_trans (add_le_add le_rfl (sum_le_sum ?_)) (hcap d hd)
    intro m hm
    have h0 := (ha m (mem_filter.mp hm).1).1
    unfold charge
    refine max_le (sub_le_self _ ?_) h0
    exact mul_nonneg (by positivity) (le_max_right _ _)
  · push_cast
    linarith

/-- The large-support branch needs only the scalar upper bound on its
positive-part losses.  These clipped prices never charge a proper multiple. -/
theorem clipped_allocation {S : Finset ℕ} {w : ℕ → ℝ} {D c ε : ℝ} {q : ℕ}
    (hq : 2 ≤ q) (hc : 0 ≤ c) (hD : c ≤ D) (hw : ∀ m ∈ S, 0 ≤ w m)
    (hloss : ∑ m ∈ S,
      max (w m - c / q * max ((q : ℝ) - supportSize S m) 0) 0 ≤
      (∑ m ∈ S, w m) / q + ε) :
    ∃ a, Allocation S w a D ε q := by
  let r (m : ℕ) := c / q * max ((q : ℝ) - supportSize S m) 0
  let a (m : ℕ) := min (w m) (r m)
  have hq0 : 0 < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hq1 : 1 ≤ (q : ℝ) := by exact_mod_cast (show 1 ≤ q by omega)
  refine ⟨a, ?_, ?_, ?_, ?_⟩
  · intro m hm
    exact le_min (hw m hm) (mul_nonneg (div_nonneg hc hq0.le) (le_max_right _ _))
  · intro m hm
    have ht : 1 ≤ supportSize S m := card_pos.mpr ⟨m, mem_filter.mpr ⟨hm, dvd_refl _⟩⟩
    have ht' : 1 ≤ (supportSize S m : ℝ) := by exact_mod_cast ht
    calc
      a m ≤ r m := min_le_right _ _
      _ ≤ D / q * ((q : ℝ) - 1) := by
        exact mul_le_mul (div_le_div_of_nonneg_right hD hq0.le)
          (max_le (sub_le_sub_left ht' _) (sub_nonneg.mpr hq1))
          (le_max_right _ _) (div_nonneg (hc.trans hD) hq0.le)
      _ = D * (1 - 1 / q) := by field_simp
  · intro d _
    have hz : ∀ m, charge D q (supportSize S m) (a m) = 0 := by
      intro m
      apply max_eq_right
      apply sub_nonpos.mpr
      exact le_trans (min_le_right _ _) (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right hD hq0.le) (le_max_right _ _))
    simpa [hz] using (show a d ≤ w d from min_le_left _ _)
  · have heq : ∑ m ∈ S, max (w m - r m) 0 =
        (∑ m ∈ S, w m) - ∑ m ∈ S, a m := by
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun m _ => ?_
      change max (w m - r m) 0 = w m - min (w m) (r m)
      rcases le_total (w m) (r m) with h|h
      · rw [min_eq_left h, max_eq_right (sub_nonpos.mpr h), sub_self]
      · rw [min_eq_right h, max_eq_left (sub_nonneg.mpr h)]
    change (∑ m ∈ S, max (w m - r m) 0) ≤ _ at hloss
    rw [heq] at hloss
    have hdiv : (1 - 1 / (q : ℝ)) * (∑ m ∈ S, w m) =
        (∑ m ∈ S, w m) - (∑ m ∈ S, w m) / q := by ring
    rw [hdiv]
    linarith

/-- Above B/6, a proper squarefree multiplier is 2, 3 or 5. -/
lemma short_route {B d m : ℕ} (hd : d ≤ B) (hm : B < 6 * m) (hr : routes m d) :
    d = 2*m ∨ d = 3*m ∨ d = 5*m := by
  obtain ⟨hdiv, hne, hμ⟩ := hr
  have hmp : 0 < m := by omega
  have hdp : 0 < d := by
    by_contra! he
    have hd0 : d = 0 := by omega
    simp [hd0] at hμ
  have heq := Nat.div_mul_cancel hdiv
  have hq : d / m < 6 := by
    by_contra! hq
    have h := Nat.mul_le_mul_right m hq
    omega
  have hn : d / m ≠ 4 := by
    intro h4
    have hsq := moebius_ne_zero_iff_squarefree.mp hμ
    rw [h4] at hsq
    exact Nat.prime_two.not_isUnit (hsq 2 (by norm_num))
  have hcases : ∀ j : ℕ, j < 6 → j ≠ 4 → j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 5 := by omega
  rcases hcases (d / m) hq hn with hj|hj|hj|hj|hj <;> rw [hj] at heq <;> omega

/-- At q=3, if the surviving charges obey the parity and mod-3 restrictions
of the short pricing rule then each row is charged by at most one proper
divisor. Thus individual pair inequalities suffice for all row capacities. -/
lemma short_capacity {S : Finset ℕ} {g a w : ℕ → ℝ} {B d : ℕ}
    (hd : d ≤ B) (ha : a d ≤ w d)
    (hg : ∀ m ∈ S, routes m d → g m ≠ 0 →
      B < 6*m ∧ (d = 3*m → ¬2 ∣ m) ∧
      (d = 5*m → ¬2 ∣ m ∧ ¬3 ∣ m) ∧ a d + g m ≤ w d) :
    a d + ∑ m ∈ S.filter (fun m => routes m d), g m ≤ w d := by
  by_cases h : ∃ m ∈ S.filter (fun m => routes m d), g m ≠ 0
  · obtain ⟨m,hm,hn⟩ := h
    obtain ⟨hmS,hmr⟩ := mem_filter.mp hm
    obtain ⟨hl,h3,h5,hpair⟩ := hg m hmS hmr hn
    rw [sum_eq_single_of_mem m hm]
    · exact hpair
    intro j hj hjm
    by_contra hjg
    obtain ⟨hjS,hjr⟩ := mem_filter.mp hj
    obtain ⟨hjl,hj3,hj5,_⟩ := hg j hjS hjr hjg
    have hm_cases := short_route hd hl hmr
    have hj_cases := short_route hd hjl hjr
    omega
  · push Not at h
    rw [sum_eq_zero h, add_zero]
    exact ha

/-- Reduction to the two short-support certificates and a scalar loss bound
for all q ≥ 4.  In particular q is not held fixed as the scale pool grows. -/
theorem allocation_family {S : Finset ℕ} {w a₂ a₃ : ℕ → ℝ} {D c ε : ℝ}
    (hc : 0 ≤ c) (hD : c ≤ D) (hw : ∀ m ∈ S, 0 ≤ w m)
    (ha₂ : ∀ m ∈ S, 0 ≤ a₂ m ∧ a₂ m ≤ D / 2)
    (hcap₂ : ∀ d ∈ S, a₂ d + ∑ m ∈ S.filter (fun m => routes m d), a₂ m ≤ w d)
    (htotal₂ : (∑ m ∈ S, w m) / 2 - ε ≤ ∑ m ∈ S, a₂ m)
    (hthree : Allocation S w a₃ D ε 3)
    (hloss : ∀ q : ℕ, 4 ≤ q → ∑ m ∈ S,
      max (w m - c / q * max ((q : ℝ) - supportSize S m) 0) 0 ≤
      (∑ m ∈ S, w m) / q + ε) :
    ∀ q : ℕ, 2 ≤ q → ∃ a, Allocation S w a D ε q := by
  intro q hq
  by_cases h2 : q = 2
  · subst q
    exact ⟨a₂, allocation_two (hc.trans hD) ha₂ hcap₂ htotal₂⟩
  by_cases h3 : q = 3
  · subst q
    exact ⟨a₃, hthree⟩
  exact clipped_allocation hq hc hD hw (hloss q (by omega))

/-- The finite rank estimate. Raw and combined supports are computed from
the polynomial tuple. Only the minimum-distance premise concerns the
elimination space. Arithmetic certificates supply the price family. -/
theorem rank_loss {S : Finset ℕ}
    (hpos : ∀ i ∈ S, 2 ≤ i)
    (hclosed : ∀ i ∈ S, ∀ j : ℕ, 2 ≤ j → j ∣ i → j ∈ S)
    (P : ℕ → ℚ[X]) (w : ℕ → ℝ) (u : ℕ) (D ε : ℝ)
    (hD : 0 ≤ D) (hε : 0 ≤ ε)
    (hw : ∀ d ∈ S, 0 ≤ w d ∧ w d ≤ D)
    (hz : ∑ m ∈ S, w m = D * u)
    (hprice : ∀ q : ℕ, 2 ≤ q → ∃ a, Allocation S w a D ε q) :
    let A := S.filter (fun m => P m ≠ 0)
    let J := S.filter (fun m => combinedPoly S P m ≠ 0)
    ∀ E : Submodule ℚ (A → ℚ),
      (∀ v ∈ E, v ≠ 0 → u - (S \ A).card + 1 ≤
        (univ.filter (fun m : A => v m ≠ 0)).card) →
      (∑ m ∈ S, w m) - ∑ d ∈ J, w d ≤
        D * (((S \ A).card : ℝ) + cancelledRank A J E + 1) + ε := by
  intro A J E hmin
  have hAS : A ⊆ S := filter_subset _ _
  have hJS : J ⊆ S := filter_subset _ _
  have hposA : ∀ m ∈ A, 0 < m :=
    fun m hm => lt_of_lt_of_le (by decide) (hpos m (hAS hm))
  have hroute : ∀ m ∈ A \ J, ∃ d ∈ J, routes m d := by
    intro m hm
    obtain ⟨hmA, hmJ⟩ := mem_sdiff.mp hm
    have hmS := hAS hmA
    have hQ : combinedPoly S P m = 0 := by
      by_contra hne
      exact hmJ (mem_filter.mpr ⟨hmS, hne⟩)
    obtain ⟨d, hdS, hdQ, hmd⟩ :=
      route_exists hpos hclosed P hmS (mem_filter.mp hmA).2 hQ
    exact ⟨d, mem_filter.mpr ⟨hdS, hdQ⟩, hmd⟩
  have htwo : ∀ m ∈ A \ J, 2 ≤ supportSize S m := by
    intro m hm
    obtain ⟨d, hdJ, hmd, hne, _⟩ := hroute m hm
    have hin : ({m,d} : Finset ℕ) ⊆ S.filter (fun x => m ∣ x) := by
      refine insert_subset (mem_filter.mpr ⟨hAS (mem_sdiff.mp hm).1, dvd_refl _⟩) ?_
      exact singleton_subset_iff.mpr (mem_filter.mpr ⟨hJS hdJ, hmd⟩)
    simpa [supportSize, hne] using card_le_card hin
  by_cases hbig : cancelledRank A J E < (A \ J).card
  · obtain ⟨q, hq, hdef⟩ :=
      support_order hbig htwo (support_lower_bound hAS hposA E u hmin)
    obtain ⟨a, ha⟩ := hprice q hq
    exact allocated_loss hAS hJS hD hq hz hroute hdef ha
  · have hsmall : ((A \ J).card : ℝ) ≤ cancelledRank A J E := by
      exact_mod_cast le_of_not_gt hbig
    have hI : A \ J ⊆ A := sdiff_subset
    have hon : A \ (A \ J) ⊆ J := by
      intro m hm
      obtain ⟨hmA, hn⟩ := mem_sdiff.mp hm
      by_contra hmJ
      exact hn (mem_sdiff.mpr ⟨hmA, hmJ⟩)
    have hactive : ∑ m ∈ A \ (A \ J), w m ≤ ∑ d ∈ J, w d :=
      sum_le_sum_of_subset_of_nonneg hon fun i hi _ => (hw i (hJS hi)).1
    have hsum : ∀ R ⊆ S, ∑ m ∈ R, w m ≤ (R.card : ℝ) * D := by
      intro R hR
      rw [← nsmul_eq_mul, ← sum_const]
      exact sum_le_sum fun m hm => (hw m (hR hm)).2
    have hz0 := hsum _ (show S \ A ⊆ S from sdiff_subset)
    have hi := hsum _ (hI.trans hAS)
    have hc := mul_le_mul_of_nonneg_right hsmall hD
    rw [← sum_sdiff hAS, ← sum_sdiff hI]
    linarith only [hz0, hi, hc, hactive, hD, hε]

/-- Full-grid specialization in the unnormalized totient units of the
rank estimate.  The conclusion is uniform over the polynomial tuple. -/
theorem cap_rank_loss {primes : List ℕ} {c : ℚ} {B u : ℕ} {ε : ℝ}
    (hprimes : ∀ p ∈ primes, p.Prime) (hB : 0 < B) (hu : 0 < u) (hε : 0 ≤ ε) :
    let S := capScales primes c B
    let w := fun m : ℕ => (Nat.totient m : ℝ) / B
    let Z := ∑ m ∈ S, (Nat.totient m : ℝ)
    let D := Z / (B * (u : ℝ))
    (c : ℝ) ≤ D →
    (∀ q : ℕ, 2 ≤ q → ∃ a, Allocation S w a D ε q) →
    ∀ P : ℕ → ℚ[X],
      let A := S.filter (fun m => P m ≠ 0)
      let J := S.filter (fun m => combinedPoly S P m ≠ 0)
      ∀ E : Submodule ℚ (A → ℚ),
        (∀ v ∈ E, v ≠ 0 → u - (S \ A).card + 1 ≤
          (univ.filter (fun m : A => v m ≠ 0)).card) →
        Z - ∑ d ∈ J, (Nat.totient d : ℝ) ≤
          Z / u * (((S \ A).card : ℝ) + cancelledRank A J E + 1) + B * ε := by
  intro S w Z D hc hprice P A J E hmin
  have hBR : 0 < (B : ℝ) := by exact_mod_cast hB
  have huR : 0 < (u : ℝ) := by exact_mod_cast hu
  have hpos : ∀ d ∈ S, 2 ≤ d :=
    fun _ hd => (mem_Icc.mp (mem_filter.mp hd).1).1
  have hclosed : ∀ i ∈ S, ∀ j : ℕ, 2 ≤ j → j ∣ i → j ∈ S :=
    fun _ hi _ hj hji => capScales_divisor_closed hprimes hi hji hj
  have hw : ∀ d ∈ S, 0 ≤ w d ∧ w d ≤ D := by
    intro d hd
    constructor
    · dsimp [w]
      positivity
    · exact le_trans ((div_le_iff₀ hBR).mpr (capScales_totient_le hprimes hd)) hc
  have hsum : ∀ T : Finset ℕ, ∑ m ∈ T, w m = (∑ m ∈ T, (Nat.totient m : ℝ)) / B := by
    intro T
    simp only [w, sum_div]
  have hz : ∑ m ∈ S, w m = D * u := by
    rw [hsum]
    change Z / B = Z / (B * (u : ℝ)) * u
    field_simp
  have hD : 0 ≤ D := by
    dsimp [D, Z]
    positivity
  have h := rank_loss hpos hclosed P w u D ε hD hε hw hz hprice E hmin
  change (∑ m ∈ S, w m) - ∑ d ∈ J, w d ≤
    D * (((S \ A).card : ℝ) + cancelledRank A J E + 1) + ε at h
  rw [hsum, hsum, ← sub_div, div_le_iff₀ hBR] at h
  refine le_trans h (le_of_eq ?_)
  dsimp [D]
  field_simp

end OddZetaCount.RankAllocation
