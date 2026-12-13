import OddZetaCount.PriceExpectation
import Mathlib.Data.Nat.Prime.Factorial

/-!
# Kernel evaluation of products on the interpolation prime set

A single gcd tests all possible prime divisors through 316, since
317 squared is larger than 100000. For smaller candidates test only
through the preceding integer. A balanced product tree has depth 17.
-/

set_option autoImplicit false

namespace OddZetaCount.PriceCubic

open Finset

/-- An explicit constant avoids recomputing a factorial for each large candidate. -/
private def sieveConstant : ℕ :=
  2056410584625275766114028688447474898050031704140968880610463735137473228595357640756197482760266023554168997586263919592886961249203349409557483536185374089092162349203260295131995580244836442680530520584901224764154954784360196586343451176126732634017946352199073308615878945685598982935022304287390316815402451985028639469728043315654079013700475646408464715509484032392283497998462422163717482998384498259564343998428185026720745307477933434532173854771549240804120160837896163757248489877840750268102837798901571619347642477742032446259650901942078749554461423850941631692800000000000000000000000000000000000000000000000000000000000000000000000000000

set_option maxRecDepth 4096 in
private lemma sieveConstant_eq : sieveConstant = Nat.factorial 316 := by decide

def primeTest (n : ℕ) : Bool :=
  Nat.gcd n (if n ≤ 316 then (n - 1).factorial else sieveConstant) == 1

lemma primeTest_iff {n : ℕ} (hn : 19 < n) (hu : n < 100001) :
    primeTest n = true ↔ n.Prime := by
  have he : (if n ≤ 316 then (n - 1).factorial else sieveConstant) =
      (min (n - 1) 316).factorial := by
    split_ifs with h
    · rw [min_eq_left (by omega)]
    · rw [sieveConstant_eq, min_eq_right (by omega)]
  rw [primeTest, he, beq_iff_eq, ← Nat.coprime_iff_gcd_eq_one,
    Nat.coprime_factorial_iff (by omega)]
  constructor
  · intro h
    by_contra hcomp
    have hs := Nat.minFac_sq_le_self (by omega : 0 < n) hcomp
    by_cases hb : n ≤ 316
    · have hl : n ≤ n.minFac := by omega
      have := Nat.pow_le_pow_left hl 2
      nlinarith
    · have hl : 317 ≤ n.minFac := by omega
      have := Nat.pow_le_pow_left hl 2
      omega
  · intro hp
    rw [hp.minFac_eq]
    omega

def extraTest (n : ℕ) : Bool :=
  decide (19 < n) && decide (n < 100001) && primeTest n

lemma extraTest_iff (n : ℕ) : extraTest n = true ↔ n ∈ extraPrimes := by
  simp only [extraTest, Bool.and_eq_true, decide_eq_true_eq, extraPrimes,
    mem_filter, Nat.mem_primesBelow]
  exact ⟨fun h => ⟨⟨h.1.2, (primeTest_iff h.1.1 h.1.2).mp h.2⟩, h.1.1⟩,
    fun h => ⟨⟨h.2, h.1.1⟩, (primeTest_iff h.2 h.1.1).mpr h.1.2⟩⟩

def extraTree (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, n => if extraTest n then f n else 1
  | d+1, n => extraTree f d n * extraTree f d (n + 2^d)

lemma extraTree_eq (f : ℕ → ℕ) (d n : ℕ) :
    extraTree f d n = ∏ i ∈ range (2 ^ d), if extraTest (n + i) then f (n + i) else 1 := by
  induction d generalizing n with
  | zero => simp [extraTree]
  | succ d ih =>
    rw [extraTree, ih, ih, pow_succ, mul_two, Finset.prod_range_add]
    simp_rw [add_assoc]

theorem extraTree_prod (f : ℕ → ℕ) :
    extraTree f 17 0 = ∏ p ∈ extraPrimes, f p := by
  have hs : (range (2^17)).filter (fun n : ℕ => extraTest n) = extraPrimes := by
    ext n
    rw [mem_filter, mem_range, extraTest_iff, and_iff_right_iff_imp]
    intro h
    have := (Nat.mem_primesBelow.mp (mem_filter.mp h).1).1
    omega
  rw [extraTree_eq]
  simp only [zero_add]
  rw [← prod_filter, hs]

end OddZetaCount.PriceCubic
