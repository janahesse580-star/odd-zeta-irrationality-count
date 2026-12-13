import OddZetaCount.PriceTypeFacts

/-!
# Computable operations on greedy price types

A transition from m to j*m/d loses at most one unit of information
about each of the truncated valuations. The six other primes require
only a set insertion if the multiplier is five.
-/

set_option autoImplicit false

namespace OddZetaCount.PriceCubic

open Finset Round50

variable {k : ℕ}

def even (z : PriceType k) : Bool := decide (0 < z.1.val)
def triple (z : PriceType k) : Bool := decide (0 < z.2.1.val)

/-- The complete eight-prime conditioning factor. -/
def f (z : PriceType k) : ℚ :=
  (if even z then 1/2 else 1) * (if triple z then 2/3 else 1) *
    ∏ p ∈ z.2.2.val, (1 - 1 / (p : ℚ))

def nextOrder (p : ℕ) (i : Fin (k+2)) (j d : ℕ) : Fin (k+1) :=
  ⟨min k (i.val + (if p = j then 1 else 0) - (if p = d then 1 else 0)),
    Nat.lt_succ_of_le (min_le_left _ _)⟩

def nextMask (M : ↥(sixPrimes.powerset)) (j : ℕ) : ↥(sixPrimes.powerset) :=
  if j = 5 then
    ⟨insert 5 M.val, mem_powerset.mpr
      (insert_subset (by decide : 5 ∈ sixPrimes) (mem_powerset.mp M.property))⟩
  else M

def child (z : PriceType (k+1)) (j d : ℕ) : PriceType k :=
  (nextOrder 2 z.1 j d, nextOrder 3 z.2.1 j d, nextMask z.2.2 j)

lemma exact_dvd_iff {p m : ℕ} {i : Fin (k+1)} (h : ExactOrder p i m)
    {a : ℕ} (ha : a ≤ k) : p^a ∣ m ↔ a ≤ i.val := by
  constructor
  · intro hdiv
    by_contra! hi
    exact h.2 (by omega) ((Nat.pow_dvd_pow p hi).trans hdiv)
  · exact fun h' => (Nat.pow_dvd_pow p h').trans h.1

lemma even_iff {m : ℕ} {z : PriceType (k+1)} (h : Matches z m) :
    even z = true ↔ 2 ∣ m := by
  have h' := exact_dvd_iff h.1 (show 1 ≤ k+1 by omega)
  rw [pow_one] at h'
  rw [even, decide_eq_true_eq, h']
  omega

lemma triple_iff {m : ℕ} {z : PriceType (k+1)} (h : Matches z m) :
    triple z = true ↔ 3 ∣ m := by
  have h' := exact_dvd_iff h.2.1 (show 1 ≤ k+1 by omega)
  rw [pow_one] at h'
  rw [triple, decide_eq_true_eq, h']
  omega

theorem f_eq {m : ℕ} {z : PriceType (k+1)} (h : Matches z m) :
    f z = maskFactor capPrimes8 m := by
  have hc : capPrimes8.toFinset = insert 2 (insert 3 sixPrimes) := by decide
  unfold f maskFactor
  rw [hc, prod_filter, prod_insert (by decide : 2 ∉ insert 3 sixPrimes),
    prod_insert (by decide : 3 ∉ sixPrimes), ← prod_filter, h.2.2]
  norm_num [even_iff h, triple_iff h]
  split_ifs <;> ring

private lemma strip_denom {p d m a : ℕ} (hp : p.Prime) (hd : ¬p ∣ d) (h : d ∣ m) :
    p^a ∣ m / d ↔ p^a ∣ m := by
  have hc := (hp.coprime_iff_not_dvd.mpr hd).pow_left a
  calc
    _ ↔ p^a ∣ d * (m / d) := hc.dvd_mul_left.symm
    _ ↔ _ := by rw [Nat.mul_div_cancel' h]

private lemma small_denom {p d : ℕ} (hp : p.Prime) (hd : d = 1 ∨ d = 2 ∨ d = 3)
    (hne : p ≠ d) : ¬p ∣ d := by
  rcases hd with rfl|rfl|rfl
  · exact hp.not_dvd_one
  · exact fun h => hne ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
  · exact fun h => hne ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h)

private lemma exact_child_order {p j d m : ℕ} {i : Fin (k+2)}
    (h : ExactOrder p i m) (hp : p.Prime) (hj : j.Prime)
    (hd : d = 1 ∨ d = 2 ∨ d = 3) (hlt : d < j) (hdm : d ∣ m) :
    ExactOrder p (nextOrder p i j d) (j*m/d) := by
  have hdiv : d ∣ j*m := dvd_mul_of_dvd_right hdm _
  have hadd : ∀ a ≤ k, p^a ∣ j*m/d ↔ a ≤ (nextOrder p i j d).val := by
    intro a ha
    by_cases hpd : p = d
    · subst d
      have hpj := hlt.ne
      have hcop := hp.coprime_iff_not_dvd.mpr
        (fun hh => hpj ((Nat.prime_dvd_prime_iff_eq hp hj).mp hh))
      rw [Nat.dvd_div_iff_mul_dvd hdiv, ← pow_succ', (hcop.pow_left _).dvd_mul_left,
        exact_dvd_iff h (show a + 1 ≤ k + 1 by omega)]
      have hi : 1 ≤ i.val := (exact_dvd_iff h (show 1 ≤ k+1 by omega)).mp (by simpa using hdm)
      simp only [nextOrder, hpj, ↓reduceIte]
      omega
    rw [strip_denom hp (small_denom hp hd hpd) hdiv]
    by_cases hpj : p = j
    · subst j
      cases a with
      | zero => simp
      | succ a =>
        rw [pow_succ', Nat.mul_dvd_mul_iff_left hp.pos, exact_dvd_iff h (show a ≤ k+1 by omega)]
        simp only [nextOrder,hpd,↓reduceIte]
        omega
    · have hcop := hp.coprime_iff_not_dvd.mpr
        (fun hh => hpj ((Nat.prime_dvd_prime_iff_eq hp hj).mp hh))
      rw [(hcop.pow_left _).dvd_mul_left, exact_dvd_iff h (show a ≤ k+1 by omega)]
      simp only [nextOrder,hpd,hpj,↓reduceIte]
      omega
  refine ⟨(hadd _ (Nat.le_of_lt_succ (nextOrder p i j d).isLt)).mpr le_rfl, ?_⟩
  exact fun hi hh => Nat.not_succ_le_self _ ((hadd _ hi).mp hh)

private lemma child_mask {m j d : ℕ} {z : PriceType (k+1)}
    (h : Matches z m) (hj : j = 2 ∨ j = 3 ∨ j = 5) (hj' : j.Prime)
    (hd : d = 1 ∨ d = 2 ∨ d = 3) (hdm : d ∣ m) :
    sixPrimes.filter (fun p => p ∣ j*m/d) = (nextMask z.2.2 j).val := by
  have hdiv : d ∣ j*m := dvd_mul_of_dvd_right hdm _
  ext p
  by_cases h5 : p ∈ sixPrimes
  · have hs : ∀ p ∈ sixPrimes, p.Prime ∧ 5 ≤ p := by decide
    obtain ⟨hp,hp5⟩ := hs p h5
    have hnd := small_denom hp hd (by omega)
    have hsdiv : p ∣ j*m/d ↔ p ∣ j*m := by
      simpa using (strip_denom (a := 1) hp hnd hdiv)
    have hpm : p ∣ m ↔ p ∈ z.2.2.val := by rw [← h.2.2, mem_filter, and_iff_right h5]
    rw [mem_filter, and_iff_right h5, hsdiv, hp.dvd_mul, hpm,
      Nat.prime_dvd_prime_iff_eq hp hj']
    unfold nextMask
    split
    · rename_i he
      rw [he]
      exact mem_insert.symm
    · rename_i he
      exact or_iff_right (show p ≠ j by omega)
  · exact iff_of_false (fun hp => h5 (mem_filter.mp hp).1)
      (fun hp => h5 (mem_powerset.mp (nextMask z.2.2 j).property hp))

/-- The successor type is independent of the representative scale. -/
theorem child_matches {m j d : ℕ} {z : PriceType (k+1)} (h : Matches z m)
    (hj : j = 2 ∨ j = 3 ∨ j = 5) (hd : d = 1 ∨ d = 2 ∨ d = 3)
    (hlt : d < j) (hdm : d ∣ m) :
    Matches (child z j d) (j*m/d) := by
  have hj' : j.Prime := by rcases hj with rfl|rfl|rfl <;> decide
  exact ⟨exact_child_order h.1 Nat.prime_two hj' hd hlt hdm,
    exact_child_order h.2.1 Nat.prime_three hj' hd hlt hdm, child_mask h hj hj' hd hdm⟩

end OddZetaCount.PriceCubic
