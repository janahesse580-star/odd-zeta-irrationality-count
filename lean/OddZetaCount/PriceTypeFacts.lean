import OddZetaCount.PriceType

/-!
# Unique truncated type and removal of the two small prime powers

Each positive scale has a unique type. On fixing the type, division by
the indicated powers of two and three converts the remaining restrictions
to an ordinary divisibility mask. The interpolation mask and the omitted
Euler factor are invariant under this division.
-/

noncomputable section
set_option autoImplicit false

namespace OddZetaCount.PriceCubic

open Round50 RankAllocation Finset

lemma exactOrder_exists (k p m : ℕ) : ∃ i : Fin (k+1), ExactOrder p i m := by
  let I := (Iic k).filter (fun j => p^j ∣ m)
  have hn : I.Nonempty := ⟨0,by simp [I]⟩
  obtain ⟨hi,hd⟩ := mem_filter.mp (max'_mem I hn)
  have hle := mem_Iic.mp hi
  refine ⟨⟨I.max' hn, Nat.lt_succ_of_le hle⟩,hd,?_⟩
  intro hlt hdiv
  have hh : I.max' hn + 1 ∈ I := mem_filter.mpr ⟨mem_Iic.mpr hlt,hdiv⟩
  exact Nat.not_succ_le_self _ (le_max' I _ hh)

lemma exactOrder_unique {k p m : ℕ} {i j : Fin (k+1)}
    (hi : ExactOrder p i m) (hj : ExactOrder p j m) : i = j := by
  apply Fin.ext
  rcases lt_trichotomy i.val j.val with h|h|h
  · exact False.elim (hi.2 (by omega) ((Nat.pow_dvd_pow p h).trans hj.1))
  · exact h
  · exact False.elim (hj.2 (by omega) ((Nat.pow_dvd_pow p h).trans hi.1))

theorem type_unique (k m : ℕ) : ∃! z : PriceType k, Matches z m := by
  obtain ⟨i,hi⟩ := exactOrder_exists k 2 m
  obtain ⟨j,hj⟩ := exactOrder_exists k 3 m
  let M := sixPrimes.filter (fun p => p ∣ m)
  have hM : M ∈ sixPrimes.powerset := mem_powerset.mpr (filter_subset _ _)
  refine ⟨(i,j,⟨M,hM⟩), ⟨hi,hj,rfl⟩,?_⟩
  rintro ⟨a,b,S⟩ ⟨ha,hb,hs⟩
  exact Prod.ext (exactOrder_unique ha hi)
    (Prod.ext (exactOrder_unique hb hj) (Subtype.ext hs.symm))

variable {k : ℕ}

def scaleDiv (z : PriceType k) : ℕ := 2^z.1.val * 3^z.2.1.val

lemma scaleDiv_pos (z : PriceType k) : 0 < scaleDiv z := by
  unfold scaleDiv
  positivity

lemma scaleDiv_dvd {z : PriceType k} {m : ℕ} (h : Matches z m) : scaleDiv z ∣ m := by
  have hcop := (Nat.coprime_primes Nat.prime_two Nat.prime_three).mpr (by decide)
  exact (hcop.pow _ _).mul_dvd_of_dvd_of_dvd h.1.1 h.2.1.1

lemma prime_strip {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (i j n : ℕ) : p^(i+1) ∣ p^i * q^j * n ↔ p ∣ n := by
  have hn : ¬p ∣ q^j := fun h =>
    hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow h))
  rw [pow_succ, mul_assoc, Nat.mul_dvd_mul_iff_left (Nat.pow_pos hp.pos),
    hp.dvd_mul, or_iff_right hn]

lemma prime_unchanged {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (z : PriceType k)
    (n : ℕ) : p ∣ scaleDiv z * n ↔ p ∣ n := by
  have hn : ¬p ∣ scaleDiv z := by
    intro h
    rcases hp.dvd_mul.mp h with h|h
    · have := Nat.le_of_dvd (by norm_num : 0 < 2) (hp.dvd_of_dvd_pow h)
      omega
    · have := Nat.le_of_dvd (by norm_num : 0 < 3) (hp.dvd_of_dvd_pow h)
      omega
  exact hp.dvd_mul.trans (or_iff_right hn)

lemma scaleMask_unchanged (z : PriceType k) (n : ℕ) :
    scaleMask (scaleDiv z * n) = scaleMask n := by
  ext p
  simp only [scaleMask, mem_filter]
  refine and_congr_right fun h => ?_
  obtain ⟨hp, h19⟩ := mem_filter.mp h
  exact prime_unchanged (Nat.mem_primesBelow.mp hp).2 (by omega) z n

lemma outsideMask_scale_pow {p : ℕ} (hp : p.Prime) (hP : p ∈ interpolationPrimes)
    {n : ℕ} (hn : 0 < n) (i : ℕ) :
    outsideMask interpolationPrimes (p^i * n) = outsideMask interpolationPrimes n := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ', mul_assoc,
      ← outsideMask_mul_prime (mul_pos (Nat.pow_pos hp.pos) hn) hp hP, ih]

lemma outsideMask_unchanged (z : PriceType k) {n : ℕ} (hn : 0 < n) :
    outsideMask interpolationPrimes (scaleDiv z * n) = outsideMask interpolationPrimes n := by
  have h2 : 2 ∈ interpolationPrimes :=
    capPrimes8_subset_interpolationPrimes (by decide : 2 ∈ capPrimes8)
  have h3 : 3 ∈ interpolationPrimes :=
    capPrimes8_subset_interpolationPrimes (by decide : 3 ∈ capPrimes8)
  rw [scaleDiv, mul_assoc, outsideMask_scale_pow Nat.prime_two h2
      (mul_pos (Nat.pow_pos Nat.prime_three.pos) hn),
    outsideMask_scale_pow Nat.prime_three h3 hn]

end OddZetaCount.PriceCubic
