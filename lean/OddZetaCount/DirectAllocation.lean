import OddZetaCount.RankAllocation

/-!
# Direct short-support prices

The direct construction for q = 3 (and its q = 2 variant) is given here
on an arbitrary finite set of scales. The tail multiplier Y only needs
to be invariant on the short Möbius routes. The total mass of the prices
is the one remaining scalar estimate.
-/

noncomputable section
set_option autoImplicit false

namespace OddZetaCount.RankAllocation

open Finset

/-- Amount subtracted in a discounted row before restoring the Euler tail. -/
def discount (S : Finset ℕ) (c : ℝ) (q m : ℕ) : ℝ :=
  c / q * max ((q : ℝ) - supportSize S m) 0

/-- Stop when a larger available multiplier could share a target with a
smaller one. -/
def stopShort (S : Finset ℕ) (m : ℕ) : Prop :=
  (3*m ∈ S ∧ 2 ∣ m) ∨ (5*m ∈ S ∧ (2 ∣ m ∨ 3 ∣ m))

instance (S : Finset ℕ) (m : ℕ) : Decidable (stopShort S m) := by
  unfold stopShort
  infer_instance

/-- At a target d > B/3 only its double can compete. When 2*d belongs
to S, discount d uses the two multiples d and 2*d. -/
def reserve (S : Finset ℕ) (v e : ℕ → ℝ) (L : ℝ) (d : ℕ) : ℝ :=
  if 2*d ∈ S then min (min (v d) L) (e d + max (v (2*d) - L) 0)
  else min (v d) L

/-- Bound from the spare capacity of the target j*m. -/
def targetBound (S : Finset ℕ) (v e : ℕ → ℝ) (L : ℝ) (m j : ℕ) : ℝ :=
  if j*m ∈ S then e m + (v (j*m) - reserve S v e L (j*m)) else L

/-- Direct assignment before multiplication by Y. For j = 3, 5 the
target has no further double, so its spare capacity is (v(j*m)-L)₊. -/
def directPrice (S : Finset ℕ) (B : ℕ) (v e : ℕ → ℝ) (L : ℝ) (m : ℕ) : ℝ :=
  if B < 6*m then
    min (min (v m) L)
      (if stopShort S m then e m
       else min (targetBound S v e L m 2)
         (min (targetBound S v e L m 3) (targetBound S v e L m 5)))
  else 0

section

variable {S : Finset ℕ} {B : ℕ} {v e : ℕ → ℝ} {L : ℝ} {m d j : ℕ}

lemma reserve_le_value (S : Finset ℕ) (v e : ℕ → ℝ) (L : ℝ) (d : ℕ) :
    reserve S v e L d ≤ v d := by
  unfold reserve
  split
  · exact (min_le_left _ _).trans (min_le_left _ _)
  · exact min_le_left _ _

lemma target_nonneg (hL : 0 ≤ L) (he : 0 ≤ e m) :
    0 ≤ targetBound S v e L m j := by
  unfold targetBound
  split
  · exact add_nonneg he (sub_nonneg.mpr (reserve_le_value _ _ _ _ _))
  · exact hL

lemma direct_bounds (hv : 0 ≤ v m) (he : 0 ≤ e m) (hL : 0 ≤ L) :
    0 ≤ directPrice S B v e L m ∧ directPrice S B v e L m ≤ min (v m) L := by
  have hmin := le_min hv hL
  unfold directPrice
  split
  · refine ⟨le_min hmin ?_, min_le_left _ _⟩
    split
    · exact he
    · exact le_min (target_nonneg hL he) (le_min (target_nonneg hL he) (target_nonneg hL he))
  · exact ⟨le_rfl, hmin⟩

lemma direct_target (he : 0 ≤ e m) (hj : j = 2 ∨ j = 3 ∨ j = 5)
    (hjm : j*m ∈ S) :
    directPrice S B v e L m ≤ e m + (v (j*m) - reserve S v e L (j*m)) := by
  have hle : e m ≤ e m + (v (j*m) - reserve S v e L (j*m)) :=
    le_add_of_nonneg_right (sub_nonneg.mpr (reserve_le_value _ _ _ _ _))
  unfold directPrice
  split
  · refine le_trans (min_le_right _ _) ?_
    split
    · exact hle
    · have hid : targetBound S v e L m j = e m + (v (j*m) - reserve S v e L (j*m)) :=
        ite_eq_left hjm
      rw [← hid]
      rcases hj with rfl|rfl|rfl
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (min_le_left _ _)
      · exact (min_le_right _ _).trans (min_le_right _ _)
  · exact he.trans hle

lemma direct_reserve (hS : ∀ i ∈ S, i ≤ B) (hd : B < 3*d)
    (hv : 0 ≤ v d) (he : 0 ≤ e d) (hL : 0 ≤ L) :
    directPrice S B v e L d ≤ reserve S v e L d := by
  have hbase : directPrice S B v e L d ≤ min (v d) L := (direct_bounds hv he hL).2
  unfold reserve
  split
  · rename_i h2
    refine le_min hbase ?_
    have h4 : 2*(2*d) ∉ S := by
      intro h
      have := hS _ h
      omega
    have hp : directPrice S B v e L d ≤ e d + (v (2*d) - reserve S v e L (2*d)) :=
      direct_target he (.inl rfl) h2
    rw [reserve, ite_eq_right h4] at hp
    refine hp.trans (add_le_add le_rfl ?_)
    rcases le_total (v (2*d)) L with h|h
    · rw [min_eq_left h, sub_self]
      exact le_max_right _ _
    · rw [min_eq_right h]
      exact le_max_left _ _
  · exact hbase

/-- All contributions along a nonzero short route fit alongside the
assignment at the target itself. -/
lemma direct_route (hS : ∀ i ∈ S, i ≤ B) (hd : d ∈ S)
    (hv : 0 ≤ v d) (he : 0 ≤ e d) (hL : 0 ≤ L) (hem : 0 ≤ e m)
    (hr : routes m d) (hp : e m < directPrice S B v e L m) :
    B < 6*m ∧ (d = 3*m → ¬2 ∣ m) ∧ (d = 5*m → ¬2 ∣ m ∧ ¬3 ∣ m) ∧
      directPrice S B v e L d + (directPrice S B v e L m - e m) ≤ v d := by
  have hbig : B < 6*m := by
    by_contra h
    rw [directPrice, ite_eq_right h] at hp
    exact (not_lt_of_ge hem) hp
  have hn : ¬stopShort S m := by
    intro h
    rw [directPrice, ite_eq_left hbig, ite_eq_left h] at hp
    exact (not_lt_of_ge (min_le_right _ _)) hp
  refine ⟨hbig, fun h h2 => hn (.inl ⟨h ▸ hd, h2⟩),
    fun h => ⟨fun h2 => hn (.inr ⟨h ▸ hd, .inl h2⟩),
      fun h3 => hn (.inr ⟨h ▸ hd, .inr h3⟩)⟩, ?_⟩
  have hc := short_route (hS _ hd) hbig hr
  have hres := direct_reserve hS (show B < 3*d by omega) hv he hL
  have hpay : directPrice S B v e L m ≤ e m + (v d - reserve S v e L d) := by
    rcases hc with h|h|h
    · rw [h]
      exact direct_target hem (.inl rfl) (h ▸ hd)
    · rw [h]
      exact direct_target hem (.inr (.inl rfl)) (h ▸ hd)
    · rw [h]
      exact direct_target hem (.inr (.inr rfl)) (h ▸ hd)
  linarith

end

/-- The capacity and cap inequalities follow from the direct rule, even
with the exact Euler tail restored. Only the total estimate is supplied. -/
theorem direct_allocation {S : Finset ℕ} {B q : ℕ} {v Y : ℕ → ℝ} {c D ε : ℝ}
    (hS : ∀ i ∈ S, i ≤ B) (hq : 2 ≤ q) (hc : 0 ≤ c) (hD : c ≤ D)
    (hv : ∀ i ∈ S, 0 ≤ v i) (hY : ∀ i ∈ S, 0 ≤ Y i ∧ Y i ≤ 1)
    (hinv : ∀ m ∈ S, ∀ d ∈ S, B < 6*m → routes m d → Y m = Y d) :
    let e := discount S c q
    let L := c * (1 - 1 / (q : ℝ))
    let a := fun m => Y m * directPrice S B v e L m
    let w := fun m => Y m * v m
    (1 - 1 / (q : ℝ)) * ∑ m ∈ S, w m - ε ≤ ∑ m ∈ S, a m →
    Allocation S w a D ε q := by
  intro e L a w htotal
  have hq1 : 1 ≤ (q : ℝ) := by exact_mod_cast (show 1 ≤ q by omega)
  have hq0 : 0 < (q : ℝ) := by linarith
  have hfactor : 0 ≤ 1 - 1 / (q : ℝ) :=
    sub_nonneg.mpr ((div_le_iff₀ hq0).mpr (by simpa using hq1))
  have hL : 0 ≤ L := mul_nonneg hc hfactor
  have he : ∀ m, 0 ≤ e m := fun m =>
    mul_nonneg (div_nonneg hc hq0.le) (le_max_right _ _)
  have hbase : ∀ m ∈ S, 0 ≤ directPrice S B v e L m ∧
      directPrice S B v e L m ≤ min (v m) L :=
    fun m hm => direct_bounds (hv m hm) (he m) hL
  refine ⟨fun m hm => mul_nonneg (hY m hm).1 (hbase m hm).1, ?_, ?_, htotal⟩
  · intro m hm
    calc
      a m ≤ directPrice S B v e L m :=
        mul_le_of_le_one_left (hbase m hm).1 (hY m hm).2
      _ ≤ L := (hbase m hm).2.trans (min_le_right _ _)
      _ ≤ D * (1 - 1 / (q : ℝ)) := mul_le_mul_of_nonneg_right hD hfactor
  · intro d hd
    have hsmall : a d ≤ w d := mul_le_mul_of_nonneg_left
      ((hbase d hd).2.trans (min_le_left _ _)) (hY d hd).1
    refine short_capacity (hS d hd) hsmall ?_
    intro m hm hr hne
    have hdisc : Y m * e m ≤ D / q * max ((q : ℝ) - supportSize S m) 0 := by
      refine (mul_le_of_le_one_left (he m) (hY m hm).2).trans ?_
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hD hq0.le)
        (le_max_right _ _)
    have hpos : D / q * max ((q : ℝ) - supportSize S m) 0 < a m := by
      by_contra! hn
      exact hne (max_eq_right (sub_nonpos.mpr hn))
    have hp : e m < directPrice S B v e L m := by
      by_contra! hn
      exact (not_lt_of_ge ((mul_le_mul_of_nonneg_left hn (hY m hm).1).trans hdisc)) hpos
    obtain ⟨hbig, h3, h5, hpay⟩ :=
      direct_route hS hd (hv d hd) (he d) hL (he m) hr hp
    refine ⟨hbig, h3, h5, ?_⟩
    have hy := hinv m hm d hd hbig hr
    have hs := mul_le_mul_of_nonneg_left hpay (hY d hd).1
    rw [mul_add, mul_sub, ← hy] at hs
    rw [charge, max_eq_left (sub_nonneg.mpr hpos.le)]
    dsimp [a, w]
    rw [← hy]
    linarith only [hs, hdisc]


/-- The exact Euler factor outside the chosen mask. This is one on
integers whose prime factors all lie in the mask. -/
def outsideMask (P : List ℕ) (m : ℕ) : ℚ :=
  ∏ p ∈ m.primeFactors \ P.toFinset, (1 - 1 / (p : ℚ))

lemma outsideMask_mul {P : List ℕ} (hP : ∀ p ∈ P, p.Prime) {m : ℕ} (hm : 0 < m) :
    outsideMask P m * (m * maskFactor P m) = (Nat.totient m : ℚ) := by
  let T := P.toFinset.filter (fun p => p ∣ m)
  have hT : T ⊆ m.primeFactors := by
    intro p hp
    obtain ⟨hmem, hdiv⟩ := mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨hP _ (List.mem_toFinset.mp hmem), hdiv, hm.ne'⟩
  have hdiff : m.primeFactors \ P.toFinset = m.primeFactors \ T := by
    ext p
    simp only [T, mem_sdiff, mem_filter]
    have hh : p ∈ m.primeFactors → p ∣ m := fun h => (Nat.mem_primeFactors.mp h).2.1
    tauto
  rw [Nat.totient_eq_mul_prod_factors, outsideMask, hdiff, mul_left_comm]
  congr 1
  change _ * (∏ p ∈ T, (1 - 1 / (p : ℚ))) = _
  rw [prod_sdiff hT]
  simp_rw [one_div]

lemma outsideMask_unit {P : List ℕ} (hP : ∀ p ∈ P, p.Prime) {m : ℕ} (hm : 0 < m) :
    0 ≤ (outsideMask P m : ℝ) ∧ (outsideMask P m : ℝ) ≤ 1 := by
  have ht : 0 < (m : ℚ) * maskFactor P m :=
    mul_pos (by positivity) (maskFactor_pos (fun p hp => (hP p hp).two_le) m)
  have h0 : 0 ≤ outsideMask P m := by
    by_contra! hn
    have h := mul_neg_of_neg_of_pos hn ht
    rw [outsideMask_mul hP hm] at h
    exact (not_lt_of_ge (Nat.cast_nonneg _)) h
  have h1 : outsideMask P m ≤ 1 := by
    by_contra! hn
    have h := mul_lt_mul_of_pos_right hn ht
    rw [one_mul, outsideMask_mul hP hm] at h
    exact (not_lt_of_ge (totient_le_mul_maskFactor hP hm)) h
  exact ⟨by exact_mod_cast h0, by exact_mod_cast h1⟩

lemma outsideMask_mul_prime {P : List ℕ} {m p : ℕ} (hm : 0 < m) (hp : p.Prime)
    (hpP : p ∈ P) : outsideMask P m = outsideMask P (p*m) := by
  have hset : m.primeFactors \ P.toFinset = (p*m).primeFactors \ P.toFinset := by
    ext i
    rw [mem_sdiff, mem_sdiff]
    constructor
    · rintro ⟨hi, hnot⟩
      obtain ⟨hi', hdiv, _⟩ := Nat.mem_primeFactors.mp hi
      exact ⟨Nat.mem_primeFactors.mpr
        ⟨hi', dvd_mul_of_dvd_right hdiv _, (mul_pos hp.pos hm).ne'⟩, hnot⟩
    · rintro ⟨hi, hnot⟩
      obtain ⟨hi', hdiv, _⟩ := Nat.mem_primeFactors.mp hi
      refine ⟨Nat.mem_primeFactors.mpr ⟨hi', ?_, hm.ne'⟩, hnot⟩
      refine (hi'.dvd_mul.mp hdiv).resolve_left ?_
      intro hd
      have h : i = p := (Nat.prime_dvd_prime_iff_eq hi' hp).mp hd
      exact hnot (List.mem_toFinset.mpr (h.symm ▸ hpP))
  unfold outsideMask
  rw [hset]

/-- The truncated orbit weight from the selected primes. -/
def maskedWeight (P : List ℕ) (B m : ℕ) : ℝ :=
  (m : ℝ) * (maskFactor P m : ℝ) / B

/-- Actual direct prices for the selected weighted cap scales. -/
def capDirectPrice (P : List ℕ) (c : ℚ) (B q m : ℕ) : ℝ :=
  (outsideMask P m : ℝ) *
    directPrice (capScales P c B) B (maskedWeight P B)
      (discount (capScales P c B) c q) (c * (1 - 1 / (q : ℝ))) m

/-- With the first three primes in the mask, only the scalar lower
bound for the total direct price remains to verify. -/
theorem cap_direct_allocation {P : List ℕ} {c : ℚ} {B q : ℕ} {D ε : ℝ}
    (hP : ∀ p ∈ P, p.Prime) (h2 : 2 ∈ P) (h3 : 3 ∈ P) (h5 : 5 ∈ P)
    (hq : 2 ≤ q) (hc : 0 ≤ (c : ℝ)) (hD : (c : ℝ) ≤ D) :
    let S := capScales P c B
    let w := fun m => (Nat.totient m : ℝ) / B
    let a := capDirectPrice P c B q
    (1 - 1 / (q : ℝ)) * ∑ m ∈ S, w m - ε ≤ ∑ m ∈ S, a m →
    Allocation S w a D ε q := by
  intro S w a
  let Y := fun m => (outsideMask P m : ℝ)
  have hS : ∀ m ∈ S, m ≤ B := fun _ hm => (mem_Icc.mp (mem_filter.mp hm).1).2
  have hpos : ∀ m ∈ S, 0 < m := by
    intro m hm
    have := (mem_Icc.mp (mem_filter.mp hm).1).1
    omega
  have hv : ∀ m ∈ S, 0 ≤ maskedWeight P B m := by
    intro m _
    have h : 0 < (maskFactor P m : ℝ) := by
      exact_mod_cast maskFactor_pos (fun p hp => (hP p hp).two_le) m
    unfold maskedWeight
    positivity
  have hY : ∀ m ∈ S, 0 ≤ Y m ∧ Y m ≤ 1 := fun m hm => outsideMask_unit hP (hpos m hm)
  have hinv : ∀ m ∈ S, ∀ d ∈ S, B < 6*m → routes m d → Y m = Y d := by
    intro m hm d hd hbig hr
    unfold Y
    rcases short_route (hS d hd) hbig hr with h|h|h
    · rw [h, outsideMask_mul_prime (hpos m hm) Nat.prime_two h2]
    · rw [h, outsideMask_mul_prime (hpos m hm) Nat.prime_three h3]
    · rw [h, outsideMask_mul_prime (hpos m hm) (by norm_num : Nat.Prime 5) h5]
  have hw : w = fun m => Y m * maskedWeight P B m := by
    funext m
    by_cases h0 : m = 0
    · simp [h0, w, maskedWeight]
    have h := congrArg (fun x : ℚ => (x : ℝ))
      (outsideMask_mul hP (Nat.pos_of_ne_zero h0))
    push_cast at h
    unfold w Y maskedWeight
    rw [← mul_div_assoc, h]
  rw [hw]
  exact direct_allocation hS hq hc hD hv hY hinv

end OddZetaCount.RankAllocation
