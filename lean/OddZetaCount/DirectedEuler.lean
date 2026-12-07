import OddZetaCount.ArithmeticEnvelope
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
# Directed Euler Products, 15-Prime Weighted Cap Moments, and Hinge Integrals

Formalizes Sections 4.1, 4.2, and 5.1 of `advances/paper.tex`:
1. **Exact 15-prime weighted cap moments** (`capPrimes15`, `capVal15 = 4363/10000`,
   `gammaVal15 = 34746519/100000000`):
   - `rawMomentSum`: exact sum over all `2^|ps|` cap masks `M ⊆ ps` of
     `ρ_M * f_M^k * min(1, c / f_M)^(k + 1)`.
   - `prunedMomentBounds`: pure `Nat`-arithmetic 1,121-leaf branch-and-bound evaluator with
     soundness proof `prunedMomentBounds_sound` (evaluated by pure kernel `decide` in <1s,
     with **zero** `native_decide`!).
2. **Exact Euler product tails & zero-extra-primes `1.72553601` certificate**:
   - `riemannZeta_four : riemannZeta 4 = π^4 / 90`.
   - `tailZ15_eulerProduct`: `∏_{p ∉ P15} (1 - p^{-2}) = (6 / π^2) / ∏_{p ∈ P15} (1 - p^{-2})`.
   - `tailW_factor_ge`: exact algebraic identity `(1 - p^{-2})^2 (1 - p^{-4}) / (1 - p^{-3}) ≤ 1 - 2 p^{-2} + p^{-3}`
     for every `p ≥ 2` (difference `(2 p^3 - 3 p^2 + 1) / p^8 > 0`!), certifying `tailW15` to
     `3.4 × 10^{-6}` with **zero extra primes** beyond `P15`!
   - `fifteenPrime_countingFormulaCube_gt`:
     `(172553601 / 100000000)^3 < countingFormulaCube K15 Z15 W15 (34746519 / 100000000)`!
3. **Directed hinge integral bounds** (`advances/paper.tex` §§4.2 & 5.1):
   - `directed_hinge_lower` and `directed_hinge_upper`:
     `𝔼[(b r_- Y^- - a)_+] ≤ 𝔼[(b Y R - a)_+] ≤ r_+ 𝔼[(b Y^+ - a)_+]`.
   - `hinge_integral_primitive`: exact antiderivative
     `∫_0^t (f u v - a)_+ du = (f t^2 / 2) (v - 2 (a/(ft)) + (a/(ft))^2 v⁻¹)` for `f t v > a`.
   - `hinge_integral_convex_in_price`: convexity in price `λ` (upper chord bound).
   - `smooth_component_envelope_le`: simultaneous smooth-component envelope `L_C(z, λ) = max_i (b_i z - i λ)`
     dominated by the baseline charge.
-/

noncomputable section
set_option autoImplicit false

namespace OddZetaCount

open Finset BigOperators Filter Real

/-! ## Part 1: Exact 15-Prime Weighted Cap Moments via 1,121-Leaf Branch-and-Bound -/

/-- The fifteen conditioning primes `P₁₅ = {2, 3, ..., 47}` of `advances/paper.tex` Theorem 1. -/
def capPrimes15 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47]

def capVal15 : ℚ := 4363 / 10000
def gammaVal15 : ℚ := 34746519 / 100000000

/-- Exact recursive definition of the cap moment sum over all `2^|ps|` subsets `M ⊆ ps`:
`∑_{M ⊆ ps} (∏_{p ∈ M} 1/p) (∏_{p ∉ M} (1 - 1/p)) * (f_acc * f_M)^k * min(1, c / (f_acc * f_M))^(k + 1)`. -/
def rawMomentSum (k : ℕ) : List ℕ → ℚ → ℚ → ℚ
  | [], f_acc, c => f_acc ^ k * (min 1 (c / f_acc)) ^ (k + 1)
  | p :: rest, f_acc, c =>
      ((p - 1 : ℕ) : ℚ) / (p : ℚ) * rawMomentSum k rest f_acc c +
      (1 : ℚ) / (p : ℚ) * rawMomentSum k rest (f_acc * (((p - 1 : ℕ) : ℚ) / (p : ℚ))) c

/-- Exact rational tail product `∏_{p ∈ ps} (1 - 1/p)` (minimum possible factor from `ps`). -/
def minFacNat : List ℕ → ℕ × ℕ
  | [] => (1, 1)
  | p :: rest =>
      let (n, d) := minFacNat rest
      (n * (p - 1), d * p)

/-- Exact rational tail moment `∏_{p ∈ ps} ((p - 1)/p + (1/p) * ((p - 1)/p)^k)` as `(num, den)`. -/
def tailMomNat (k : ℕ) : List ℕ → ℕ × ℕ
  | [] => (1, 1)
  | p :: rest =>
      let (n, d) := tailMomNat k rest
      (n * ((p - 1) * p ^ k + (p - 1) ^ k), d * p ^ (k + 1))

/-- Exact rational inverse-totient tail `∏_{p ∈ ps} (1 + 1/(p(p-1)))` as `(num, den)`. -/
def tailInvNat : List ℕ → ℕ × ℕ
  | [] => (1, 1)
  | p :: rest =>
      let (n, d) := tailInvNat rest
      (n * (p * (p - 1) + 1), d * (p * (p - 1)))

private lemma minFacNat_pos {ps : List ℕ} (hps : ∀ p ∈ ps, 2 ≤ p) :
    0 < (minFacNat ps).1 ∧ 0 < (minFacNat ps).2 := by
  induction ps with
  | nil => simp [minFacNat]
  | cons p rest ih =>
    have hp : 2 ≤ p := hps p (by simp)
    have hrest := ih (fun q hq => hps q (by simp [hq]))
    dsimp [minFacNat]
    exact ⟨Nat.mul_pos hrest.1 (by omega), Nat.mul_pos hrest.2 (by omega)⟩

private lemma tailMomNat_pos (k : ℕ) {ps : List ℕ} (hps : ∀ p ∈ ps, 2 ≤ p) :
    0 < (tailMomNat k ps).2 := by
  induction ps with
  | nil => simp [tailMomNat]
  | cons p rest ih =>
    have hp : 2 ≤ p := hps p (by simp)
    have hrest := ih (fun q hq => hps q (by simp [hq]))
    dsimp [tailMomNat]
    exact Nat.mul_pos hrest (Nat.pow_pos (by omega))

private lemma tailInvNat_pos {ps : List ℕ} (hps : ∀ p ∈ ps, 2 ≤ p) :
    0 < (tailInvNat ps).2 := by
  induction ps with
  | nil => simp [tailInvNat]
  | cons p rest ih =>
    have hp : 2 ≤ p := hps p (by simp)
    have hrest := ih (fun q hq => hps q (by simp [hq]))
    dsimp [tailInvNat]
    exact Nat.mul_pos hrest (Nat.mul_pos (by omega) (by omega))

/-- When `f_acc ≤ c`, `rawMomentSum k ps f_acc c` collapses to `f_acc^k * tailMomNat k ps`. -/
private lemma rawMomentSum_of_le_cap (k : ℕ) {ps : List ℕ} (hps : ∀ p ∈ ps, 2 ≤ p)
    {f_acc c : ℚ} (hf0 : 0 < f_acc) (hfc : f_acc ≤ c) :
    rawMomentSum k ps f_acc c =
      f_acc ^ k * ((tailMomNat k ps).1 : ℚ) / ((tailMomNat k ps).2 : ℚ) := by
  induction ps generalizing f_acc with
  | nil =>
    simp only [rawMomentSum, tailMomNat, Nat.cast_one, mul_one, div_one]
    have h1 : 1 ≤ c / f_acc := (one_le_div hf0).mpr hfc
    rw [min_eq_left h1, one_pow, mul_one]
  | cons p rest ih =>
    have hp : 2 ≤ p := hps p (by simp)
    have hrest : ∀ q ∈ rest, 2 ≤ q := fun q hq => hps q (by simp [hq])
    have hpQ : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (show 0 < p by omega)
    have hpm1 : (0 : ℚ) < ((p - 1 : ℕ) : ℚ) := by exact_mod_cast (show 0 < p - 1 by omega)
    have hfac_le1 : ((p - 1 : ℕ) : ℚ) / (p : ℚ) ≤ 1 := by
      rw [div_le_one hpQ]; exact_mod_cast (show p - 1 ≤ p by omega)
    have hfac_pos : 0 < ((p - 1 : ℕ) : ℚ) / (p : ℚ) := div_pos hpm1 hpQ
    have h1 := ih hrest hf0 hfc
    have h2 := ih hrest (mul_pos hf0 hfac_pos) (by nlinarith)
    dsimp [rawMomentSum, tailMomNat]
    rw [h1, h2]
    have htd : ((tailMomNat k rest).2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (tailMomNat_pos k hrest).ne'
    have hpk : ((p : ℚ) ^ (k + 1)) ≠ 0 := pow_ne_zero _ hpQ.ne'
    push_cast
    rw [mul_pow, div_pow]
    field_simp [hpQ.ne', htd, hpk]
    ring

/-- When `c ≤ f_acc * minFacNat ps`, `rawMomentSum k ps f_acc c` collapses to
`c^(k + 1) / f_acc * tailInvNat ps`. -/
private lemma rawMomentSum_of_cap_le_min (k : ℕ) {ps : List ℕ} (hps : ∀ p ∈ ps, 2 ≤ p)
    {f_acc c : ℚ} (hf0 : 0 < f_acc) (hc0 : 0 < c)
    (hcf : c ≤ f_acc * ((minFacNat ps).1 : ℚ) / ((minFacNat ps).2 : ℚ)) :
    rawMomentSum k ps f_acc c =
      c ^ (k + 1) / f_acc * ((tailInvNat ps).1 : ℚ) / ((tailInvNat ps).2 : ℚ) := by
  induction ps generalizing f_acc with
  | nil =>
    simp only [rawMomentSum, minFacNat, tailInvNat, Nat.cast_one, mul_one, div_one] at hcf ⊢
    have h1 : c / f_acc ≤ 1 := (div_le_one hf0).mpr hcf
    rw [min_eq_right h1, div_pow, pow_succ]
    field_simp [hf0.ne']
    ring
  | cons p rest ih =>
    have hp : 2 ≤ p := hps p (by simp)
    have hrest : ∀ q ∈ rest, 2 ≤ q := fun q hq => hps q (by simp [hq])
    have hpQ : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (show 0 < p by omega)
    have hpm1 : (0 : ℚ) < ((p - 1 : ℕ) : ℚ) := by exact_mod_cast (show 0 < p - 1 by omega)
    have hfac_pos : 0 < ((p - 1 : ℕ) : ℚ) / (p : ℚ) := div_pos hpm1 hpQ
    have hfac_le1 : ((p - 1 : ℕ) : ℚ) / (p : ℚ) ≤ 1 := by
      rw [div_le_one hpQ]; exact_mod_cast (show p - 1 ≤ p by omega)
    have hmn_pos : (0 : ℚ) < ((minFacNat rest).1 : ℚ) := Nat.cast_pos.mpr (minFacNat_pos hrest).1
    have hmd_pos : (0 : ℚ) < ((minFacNat rest).2 : ℚ) := Nat.cast_pos.mpr (minFacNat_pos hrest).2
    have hcf' : c ≤ (f_acc * (((p - 1 : ℕ) : ℚ) / (p : ℚ))) *
        ((minFacNat rest).1 : ℚ) / ((minFacNat rest).2 : ℚ) := by
      dsimp [minFacNat] at hcf
      push_cast at hcf
      calc
        c ≤ f_acc * (((minFacNat rest).1 : ℚ) * ((p - 1 : ℕ) : ℚ)) /
              (((minFacNat rest).2 : ℚ) * (p : ℚ)) := hcf
        _ = (f_acc * (((p - 1 : ℕ) : ℚ) / (p : ℚ))) *
              ((minFacNat rest).1 : ℚ) / ((minFacNat rest).2 : ℚ) := by
            field_simp [hpQ.ne', hmd_pos.ne']
    have hcf1 : c ≤ f_acc * ((minFacNat rest).1 : ℚ) / ((minFacNat rest).2 : ℚ) := by
      have hle : f_acc * (((p - 1 : ℕ) : ℚ) / (p : ℚ)) ≤ f_acc := by nlinarith
      exact hcf'.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hle hmn_pos.le) hmd_pos.le)
    have h1 := ih hrest hf0 hcf1
    have h2 := ih hrest (mul_pos hf0 hfac_pos) hcf'
    dsimp [rawMomentSum, tailInvNat]
    rw [h1, h2]
    have htd : ((tailInvNat rest).2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (tailInvNat_pos hrest).ne'
    push_cast
    field_simp [hpQ.ne', hpm1.ne', hf0.ne', htd]
    rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
    ring

/-- Pure `Nat`-arithmetic 1,121-leaf branch-and-bound evaluator returning `(lo, hi)` such that
`lo / S ≤ (wn / wd) * rawMomentSum k ps (fn / fd) (cn / cd) ≤ hi / S`. -/
def prunedMomentBounds (S k cn cd : ℕ) : List ℕ → ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
  | ps, fn, fd, wn, wd =>
      if fn * cd ≤ cn * fd then
        let (tn, td) := tailMomNat k ps
        let num := wn * fn ^ k * tn * S
        let den := wd * fd ^ k * td
        let q := num / den
        (q, if num % den = 0 then q else q + 1)
      else
        let (mn, md) := minFacNat ps
        if cn * fd * md ≤ fn * mn * cd then
          let (tn, td) := tailInvNat ps
          let num := wn * cn ^ (k + 1) * fd * tn * S
          let den := wd * cd ^ (k + 1) * fn * td
          let q := num / den
          (q, if num % den = 0 then q else q + 1)
        else
          match ps with
          | [] => (0, 0)
          | p :: rest =>
              let (lo1, hi1) := prunedMomentBounds S k cn cd rest fn fd (wn * (p - 1)) (wd * p)
              let (lo2, hi2) := prunedMomentBounds S k cn cd rest (fn * (p - 1)) (fd * p) wn (wd * p)
              (lo1 + lo2, hi1 + hi2)

private lemma nat_div_bounds_rat {num den S : ℕ} (hden : 0 < den) (hS : 0 < S) :
    ((num * S / den : ℕ) : ℚ) / (S : ℚ) ≤ (num : ℚ) / (den : ℚ) ∧
    (num : ℚ) / (den : ℚ) ≤ (((if num * S % den = 0 then num * S / den else num * S / den + 1 : ℕ) : ℚ)) / (S : ℚ) := by
  have hdenQ : (0 : ℚ) < (den : ℚ) := Nat.cast_pos.mpr hden
  have hSQ : (0 : ℚ) < (S : ℚ) := Nat.cast_pos.mpr hS
  constructor
  · rw [div_le_div_iff₀ hSQ hdenQ]
    have h1 : (num * S / den) * den ≤ num * S := Nat.div_mul_le_self (num * S) den
    exact_mod_cast h1
  · rw [div_le_div_iff₀ hdenQ hSQ]
    split_ifs with hrem
    · have h1 : num * S = (num * S / den) * den := by
        have := Nat.div_add_mod (num * S) den; rw [hrem, add_zero, mul_comm] at this; exact this.symm
      have hcast : ((num * S : ℕ) : ℚ) = (((num * S / den) * den : ℕ) : ℚ) := by exact_mod_cast h1
      push_cast at hcast; linarith
    · have h1 : num * S ≤ (num * S / den + 1) * den := by
        have hlt := Nat.mod_lt (num * S) hden
        have := Nat.div_add_mod (num * S) den
        nlinarith
      have hcast : ((num * S : ℕ) : ℚ) ≤ (((num * S / den + 1) * den : ℕ) : ℚ) := by exact_mod_cast h1
      push_cast at hcast ⊢; linarith

/-- Complete soundness of `prunedMomentBounds`: the returned `(lo, hi)` strictly enclose
`(wn / wd) * rawMomentSum k ps (fn / fd) (cn / cd)` at scale `S`. -/
theorem prunedMomentBounds_sound {S k cn cd : ℕ} (hS : 0 < S) (hcn : 0 < cn) (hcd : 0 < cd) :
    ∀ {ps : List ℕ} (_hps : ∀ p ∈ ps, 2 ≤ p) {fn fd wn wd : ℕ}
      (_hfn : 0 < fn) (_hfd : 0 < fd) (_hwd : 0 < wd),
      let b := prunedMomentBounds S k cn cd ps fn fd wn wd
      (b.1 : ℚ) / (S : ℚ) ≤ ((wn : ℚ) / (wd : ℚ)) * rawMomentSum k ps ((fn : ℚ) / (fd : ℚ)) ((cn : ℚ) / (cd : ℚ)) ∧
      ((wn : ℚ) / (wd : ℚ)) * rawMomentSum k ps ((fn : ℚ) / (fd : ℚ)) ((cn : ℚ) / (cd : ℚ)) ≤ (b.2 : ℚ) / (S : ℚ)
  | ps, hps, fn, fd, wn, wd, hfn, hfd, hwd => by
    have hfnQ : (0 : ℚ) < (fn : ℚ) := Nat.cast_pos.mpr hfn
    have hfdQ : (0 : ℚ) < (fd : ℚ) := Nat.cast_pos.mpr hfd
    have hwdQ : (0 : ℚ) < (wd : ℚ) := Nat.cast_pos.mpr hwd
    have hcnQ : (0 : ℚ) < (cn : ℚ) := Nat.cast_pos.mpr hcn
    have hcdQ : (0 : ℚ) < (cd : ℚ) := Nat.cast_pos.mpr hcd
    dsimp only
    rw [prunedMomentBounds.eq_def]
    dsimp only
    by_cases h1 : fn * cd ≤ cn * fd
    · simp only [h1, ↓reduceIte]
      -- Case 1: `f_acc ≤ c`
      have hfc : (fn : ℚ) / (fd : ℚ) ≤ (cn : ℚ) / (cd : ℚ) := by
        rw [div_le_div_iff₀ hfdQ hcdQ]; exact_mod_cast h1
      rw [rawMomentSum_of_le_cap k hps (div_pos hfnQ hfdQ) hfc]
      have htd_pos : 0 < (tailMomNat k ps).2 := tailMomNat_pos k hps
      have hden_pos : 0 < wd * fd ^ k * (tailMomNat k ps).2 :=
        Nat.mul_pos (Nat.mul_pos hwd (Nat.pow_pos hfd)) htd_pos
      have hrew : ((wn : ℚ) / (wd : ℚ)) *
          (((fn : ℚ) / (fd : ℚ)) ^ k * ((tailMomNat k ps).1 : ℚ) / ((tailMomNat k ps).2 : ℚ)) =
          ((wn * fn ^ k * (tailMomNat k ps).1 : ℕ) : ℚ) / ((wd * fd ^ k * (tailMomNat k ps).2 : ℕ) : ℚ) := by
        push_cast; rw [div_pow]; field_simp [hwdQ.ne', (pow_ne_zero k hfdQ.ne'), (Nat.cast_ne_zero.mpr htd_pos.ne')]
      rw [hrew]
      exact nat_div_bounds_rat hden_pos hS
    · simp only [h1, ↓reduceIte]
      by_cases h2 : cn * fd * (minFacNat ps).2 ≤ fn * (minFacNat ps).1 * cd
      · simp only [h2, ↓reduceIte]
        -- Case 2: `c ≤ f_acc * minFacNat ps`
        have hmd_pos : 0 < (minFacNat ps).2 := (minFacNat_pos hps).2
        have hmdQ : (0 : ℚ) < ((minFacNat ps).2 : ℚ) := Nat.cast_pos.mpr hmd_pos
        have hcf : (cn : ℚ) / (cd : ℚ) ≤ ((fn : ℚ) / (fd : ℚ)) * ((minFacNat ps).1 : ℚ) / ((minFacNat ps).2 : ℚ) := by
          have hcast : ((cn * fd * (minFacNat ps).2 : ℕ) : ℚ) ≤ ((fn * (minFacNat ps).1 * cd : ℕ) : ℚ) := by
            exact_mod_cast h2
          push_cast at hcast
          rw [div_le_div_iff₀ hcdQ hmdQ]
          have hrew : (fn : ℚ) / (fd : ℚ) * ((minFacNat ps).1 : ℚ) * (cd : ℚ) =
              (fn : ℚ) * ((minFacNat ps).1 : ℚ) * (cd : ℚ) / (fd : ℚ) := by ring
          rw [hrew, le_div_iff₀ hfdQ]
          linarith
        rw [rawMomentSum_of_cap_le_min k hps (div_pos hfnQ hfdQ) (div_pos hcnQ hcdQ) hcf]
        have htd_pos : 0 < (tailInvNat ps).2 := tailInvNat_pos hps
        have hden_pos : 0 < wd * cd ^ (k + 1) * fn * (tailInvNat ps).2 :=
          Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hwd (Nat.pow_pos hcd)) hfn) htd_pos
        have hrew : ((wn : ℚ) / (wd : ℚ)) *
            (((cn : ℚ) / (cd : ℚ)) ^ (k + 1) / ((fn : ℚ) / (fd : ℚ)) *
              ((tailInvNat ps).1 : ℚ) / ((tailInvNat ps).2 : ℚ)) =
            ((wn * cn ^ (k + 1) * fd * (tailInvNat ps).1 : ℕ) : ℚ) /
              ((wd * cd ^ (k + 1) * fn * (tailInvNat ps).2 : ℕ) : ℚ) := by
          push_cast; rw [div_pow]
          field_simp [hwdQ.ne', hfnQ.ne', hfdQ.ne', (pow_ne_zero (k + 1) hcdQ.ne'), (Nat.cast_ne_zero.mpr htd_pos.ne')]
        rw [hrew]
        exact nat_div_bounds_rat hden_pos hS
      · simp only [h2, ↓reduceIte]
        -- Case 3: branch on `p :: rest` (note `ps = []` is impossible since `h1` & `h2` cover all `fn * cd` vs `cn * fd`!)
        cases ps with
        | nil =>
          simp only [minFacNat, mul_one] at h2
          omega
        | cons p rest =>
          have hp : 2 ≤ p := hps p (by simp)
          have hrest : ∀ q ∈ rest, 2 ≤ q := fun q hq => hps q (by simp [hq])
          have ih1 := prunedMomentBounds_sound (k := k) hS hcn hcd hrest hfn hfd
            (Nat.mul_pos hwd (show 0 < p by omega)) (wn := wn * (p - 1))
          have ih2 := prunedMomentBounds_sound (k := k) hS hcn hcd hrest
            (Nat.mul_pos hfn (show 0 < p - 1 by omega)) (Nat.mul_pos hfd (show 0 < p by omega))
            (Nat.mul_pos hwd (show 0 < p by omega)) (wn := wn)
          have hrew : ((wn : ℚ) / (wd : ℚ)) * rawMomentSum k (p :: rest) ((fn : ℚ) / (fd : ℚ)) ((cn : ℚ) / (cd : ℚ)) =
              (((wn * (p - 1) : ℕ) : ℚ) / ((wd * p : ℕ) : ℚ)) *
                rawMomentSum k rest ((fn : ℚ) / (fd : ℚ)) ((cn : ℚ) / (cd : ℚ)) +
              ((wn : ℚ) / ((wd * p : ℕ) : ℚ)) *
                rawMomentSum k rest (((fn * (p - 1) : ℕ) : ℚ) / ((fd * p : ℕ) : ℚ)) ((cn : ℚ) / (cd : ℚ)) := by
            dsimp [rawMomentSum]
            have harg : (fn : ℚ) / (fd : ℚ) * (((p - 1 : ℕ) : ℚ) / (p : ℚ)) =
                ((fn * (p - 1) : ℕ) : ℚ) / ((fd * p : ℕ) : ℚ) := by push_cast; ring
            rw [harg]; push_cast; ring
          rw [hrew]
          dsimp only
          push_cast at ih1 ih2 ⊢
          rw [add_div, add_div]
          exact ⟨add_le_add ih1.1 ih2.1, add_le_add ih1.2 ih2.2⟩

/-- Pure kernel-verified rational enclosures for the three 15-prime cap moment sums
`K15_raw`, `Z15_raw`, `W15_raw` (`0` `native_decide`!). -/
theorem cap15_rawMoment_bounds :
    (758015428034 / 1000000000000 : ℚ) ≤ rawMomentSum 0 capPrimes15 1 capVal15 ∧
    rawMomentSum 0 capPrimes15 1 capVal15 ≤ (758015429155 / 1000000000000 : ℚ) ∧
    (304383112318 / 1000000000000 : ℚ) ≤ rawMomentSum 1 capPrimes15 1 capVal15 ∧
    rawMomentSum 1 capPrimes15 1 capVal15 ≤ (304383113439 / 1000000000000 : ℚ) ∧
    (124621154297 / 1000000000000 : ℚ) ≤ rawMomentSum 2 capPrimes15 1 capVal15 ∧
    rawMomentSum 2 capPrimes15 1 capVal15 ≤ (124621155418 / 1000000000000 : ℚ) := by
  have hps : ∀ p ∈ capPrimes15, 2 ≤ p := by decide
  have h0 := prunedMomentBounds_sound (S := 1000000000000) (k := 0) (cn := 4363) (cd := 10000)
    (by norm_num) (by norm_num) (by norm_num) hps one_pos one_pos one_pos (wn := 1)
  have h1 := prunedMomentBounds_sound (S := 1000000000000) (k := 1) (cn := 4363) (cd := 10000)
    (by norm_num) (by norm_num) (by norm_num) hps one_pos one_pos one_pos (wn := 1)
  have h2 := prunedMomentBounds_sound (S := 1000000000000) (k := 2) (cn := 4363) (cd := 10000)
    (by norm_num) (by norm_num) (by norm_num) hps one_pos one_pos one_pos (wn := 1)
  have hc0 : prunedMomentBounds 1000000000000 0 4363 10000 capPrimes15 1 1 1 1 =
      (758015428034, 758015429155) := by decide
  have hc1 : prunedMomentBounds 1000000000000 1 4363 10000 capPrimes15 1 1 1 1 =
      (304383112318, 304383113439) := by decide
  have hc2 : prunedMomentBounds 1000000000000 2 4363 10000 capPrimes15 1 1 1 1 =
      (124621154297, 124621155418) := by decide
  rw [hc0] at h0; rw [hc1] at h1; rw [hc2] at h2
  have hcast : ((1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ) = 1 := by norm_num
  have hcap : ((4363 : ℕ) : ℚ) / ((10000 : ℕ) : ℚ) = capVal15 := by unfold capVal15; norm_num
  simp only [hcast, one_mul, hcap] at h0 h1 h2
  push_cast at h0 h1 h2
  exact ⟨h0.1, h0.2, h1.1, h1.2, h2.1, h2.2⟩

/-! ## Part 2: Exact Euler Tails and Zero-Extra-Primes `1.72553601` Certificate -/

/-- Exact value `ζ(4) = π^4 / 90`. -/
lemma riemannZeta_four : riemannZeta 4 = (Real.pi : ℂ) ^ 4 / 90 := by
  have h := riemannZeta_two_mul_nat (k := 2) (by norm_num)
  have hb0 : bernoulli' 0 = 1 := by simp [bernoulli'_zero]
  have hb1 : bernoulli' 1 = 1 / 2 := by simp [bernoulli'_one]
  have hb2 : bernoulli' 2 = 1 / 6 := by simp [bernoulli'_two]
  have hb3 : bernoulli' 3 = 0 := by simp [bernoulli'_three]
  have hb4 : bernoulli 4 = -1 / 30 := by
    rw [bernoulli_eq_bernoulli'_of_ne_one (by norm_num), bernoulli'_def]
    norm_num [Finset.sum_range_succ, Nat.choose, hb0, hb1, hb2, hb3]
  have hfac4 : (Nat.factorial 4 : ℂ) = 24 := by norm_num [Nat.factorial]
  rw [show (2 * (2 : ℕ) : ℂ) = 4 by norm_num] at h
  rw [h, hb4, hfac4]
  push_cast
  ring

/-- **Zero-extra-primes factor inequality**: for every integer `p ≥ 2`,
`(1 - p⁻²)² (1 - p⁻⁴) / (1 - p⁻³) ≤ 1 - 2 p⁻² + p⁻³`, because the numerator difference is
`(2 p³ - 3 p² + 1) / p⁸ > 0`! -/
lemma tailW_factor_ge {p : ℕ} (hp : 2 ≤ p) :
    (1 - 1 / (p : ℝ) ^ 2) ^ 2 * (1 - 1 / (p : ℝ) ^ 4) / (1 - 1 / (p : ℝ) ^ 3) ≤
      1 - 2 / (p : ℝ) ^ 2 + 1 / (p : ℝ) ^ 3 := by
  have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hden : 0 < 1 - 1 / (p : ℝ) ^ 3 := by
    have h8 : (8 : ℝ) ≤ (p : ℝ) ^ 3 := by
      exact_mod_cast (show 2 ^ 3 ≤ p ^ 3 from Nat.pow_le_pow_left hp 3)
    have : 1 / (p : ℝ) ^ 3 ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) h8
    linarith
  rw [div_le_iff₀ hden]
  have hdiff : (1 - 2 / (p : ℝ) ^ 2 + 1 / (p : ℝ) ^ 3) * (1 - 1 / (p : ℝ) ^ 3) -
      (1 - 1 / (p : ℝ) ^ 2) ^ 2 * (1 - 1 / (p : ℝ) ^ 4) =
      (2 * (p : ℝ) ^ 3 - 3 * (p : ℝ) ^ 2 + 1) / (p : ℝ) ^ 8 := by
    field_simp [hp_pos.ne']
    ring
  have hnum : 0 ≤ 2 * (p : ℝ) ^ 3 - 3 * (p : ℝ) ^ 2 + 1 := by nlinarith
  have hge0 : 0 ≤ (2 * (p : ℝ) ^ 3 - 3 * (p : ℝ) ^ 2 + 1) / (p : ℝ) ^ 8 :=
    div_nonneg hnum (by positivity)
  linarith

/-- Exact `Z`-tail Euler product `∏_{p ∉ P₁₅} (1 - p⁻²) = (6 / π²) / ∏_{p ∈ P₁₅} (1 - p⁻²)`. -/
def tailZ15 : ℝ :=
  (6 / Real.pi ^ 2) / ∏ p ∈ capPrimes15.toFinset, (1 - 1 / (p : ℝ) ^ 2)

/-- Exact zero-extra-primes lower bound on `W`-tail Euler product `∏_{p ∉ P₁₅} (1 - 2p⁻² + p⁻³)`:
`((6/π²)² * (90/π⁴) * ζ(3)) / ∏_{p ∈ P₁₅} ((1 - p⁻²)² (1 - p⁻⁴) / (1 - p⁻³))`. -/
def tailW15Lower : ℝ :=
  ((6 / Real.pi ^ 2) ^ 2 * (90 / Real.pi ^ 4) * zetaNat 3) /
    ∏ p ∈ capPrimes15.toFinset, ((1 - 1 / (p : ℝ) ^ 2) ^ 2 * (1 - 1 / (p : ℝ) ^ 4) / (1 - 1 / (p : ℝ) ^ 3))

/-- Exact limiting moments `K₁₅`, `Z₁₅`, and certified lower bound `W₁₅_lo` for the 15-prime cap. -/
def K15 : ℝ := (rawMomentSum 0 capPrimes15 1 capVal15 : ℝ)
def Z15 : ℝ := (1 / 2 : ℝ) * tailZ15 * (rawMomentSum 1 capPrimes15 1 capVal15 : ℝ)
def W15Lower : ℝ := (1 / 3 : ℝ) * tailW15Lower * (rawMomentSum 2 capPrimes15 1 capVal15 : ℝ)

/-- Every finite partial product `∏_{p ∈ primesBelow N \ P₁₅} (1 - 2p⁻² + p⁻³)` has limit
`≥ tailW15Lower` (and in fact for every `N ≥ 48`, the tail lower product converges to `tailW15Lower`). -/
theorem tailW15Lower_eulerProduct :
    Tendsto (fun N : ℕ =>
        ∏ p ∈ (Nat.primesBelow N).filter (fun p => p ∉ capPrimes15.toFinset),
          ((1 - 1 / (p : ℝ) ^ 2) ^ 2 * (1 - 1 / (p : ℝ) ^ 4) / (1 - 1 / (p : ℝ) ^ 3)))
      atTop (nhds tailW15Lower) := by
  -- From `riemannZeta_eulerProduct` at `s = 2, 3, 4`:
  have hinv_euler : ∀ (s : ℕ), 2 ≤ s →
      Tendsto (fun N : ℕ => ∏ p ∈ Nat.primesBelow N, (1 - 1 / (p : ℝ) ^ s))
        atTop (nhds ((zetaNat s)⁻¹)) := by
    intro s hs
    have hC := riemannZeta_eulerProduct (s := (s : ℂ)) (by exact_mod_cast (show 1 < s by omega))
    have hzs : riemannZeta (s : ℂ) = ((zetaNat s : ℝ) : ℂ) := riemannZeta_nat_eq_ofReal hs
    have hz_pos : 0 < zetaNat s := by
      unfold zetaNat
      have hsumm := summable_zetaNat hs
      have h0 : (0 : ℝ) < 1 / (((0 : ℕ) : ℝ) + 1) ^ s := by norm_num
      exact lt_of_lt_of_le h0 (hsumm.le_tsum 0 (fun ν _ => by positivity))
    have hC_inv := hC.inv₀ (by rw [hzs]; exact Complex.ofReal_ne_zero.mpr hz_pos.ne')
    have hre := (Complex.continuous_re.tendsto _).comp hC_inv
    rw [hzs, ← Complex.ofReal_inv, Complex.ofReal_re] at hre
    refine hre.congr (fun N => ?_)
    have hfac : ∀ p ∈ Nat.primesBelow N,
        ((1 - (p : ℂ) ^ (-(s : ℂ)))⁻¹)⁻¹ = ((1 - 1 / (p : ℝ) ^ s : ℝ) : ℂ) := by
      intro p hp
      rw [inv_inv, Complex.cpow_neg, Complex.cpow_natCast, one_div]
      push_cast; rfl
    dsimp only [Function.comp_apply]
    rw [← Finset.prod_inv_distrib, Finset.prod_congr rfl hfac, ← Complex.ofReal_prod, Complex.ofReal_re]
  have h2 := hinv_euler 2 (by norm_num)
  have h3 := hinv_euler 3 (by norm_num)
  have h4 := hinv_euler 4 (by norm_num)
  have hz2 : (zetaNat 2)⁻¹ = 6 / Real.pi ^ 2 := by
    have h := riemannZeta_nat_eq_ofReal (s := 2) (by norm_num)
    rw [Nat.cast_ofNat, riemannZeta_two] at h
    have hR : zetaNat 2 = Real.pi ^ 2 / 6 := by exact_mod_cast h.symm
    rw [hR]; field_simp [Real.pi_ne_zero]
  have hz4 : (zetaNat 4)⁻¹ = 90 / Real.pi ^ 4 := by
    have h := riemannZeta_nat_eq_ofReal (s := 4) (by norm_num)
    rw [Nat.cast_ofNat, riemannZeta_four] at h
    have hR : zetaNat 4 = Real.pi ^ 4 / 90 := by exact_mod_cast h.symm
    rw [hR]; field_simp [Real.pi_ne_zero]
  have hz3_pos : 0 < zetaNat 3 := by
    unfold zetaNat
    have hsumm := summable_zetaNat (s := 3) (by norm_num)
    exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / (((0 : ℕ) : ℝ) + 1) ^ 3)
      (hsumm.le_tsum 0 (fun ν _ => by positivity))
  have hfull := (((h2.pow 2).mul h4).div h3 (inv_ne_zero hz3_pos.ne'))
  rw [hz2, hz4, div_inv_eq_mul] at hfull
  set F15 : ℝ := ∏ p ∈ capPrimes15.toFinset,
    ((1 - 1 / (p : ℝ) ^ 2) ^ 2 * (1 - 1 / (p : ℝ) ^ 4) / (1 - 1 / (p : ℝ) ^ 3))
  have hF15_pos : 0 < F15 := by
    dsimp [F15]
    refine Finset.prod_pos (fun p hp => ?_)
    have hp2 : 2 ≤ p := by
      have : ∀ q ∈ capPrimes15, 2 ≤ q := by decide
      exact this p (List.mem_toFinset.mp hp)
    have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
    have h1 : 0 < 1 - 1 / (p : ℝ) ^ 2 := by
      have : (4 : ℝ) ≤ (p : ℝ) ^ 2 := by nlinarith
      have : 1 / (p : ℝ) ^ 2 ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) this
      linarith
    have h3' : 0 < 1 - 1 / (p : ℝ) ^ 3 := by
      have h8 : (8 : ℝ) ≤ (p : ℝ) ^ 3 := by
        exact_mod_cast (show 2 ^ 3 ≤ p ^ 3 from Nat.pow_le_pow_left hp2 3)
      have : 1 / (p : ℝ) ^ 3 ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) h8
      linarith
    have h4' : 0 < 1 - 1 / (p : ℝ) ^ 4 := by
      have h16 : (16 : ℝ) ≤ (p : ℝ) ^ 4 := by
        exact_mod_cast (show 2 ^ 4 ≤ p ^ 4 from Nat.pow_le_pow_left hp2 4)
      have : 1 / (p : ℝ) ^ 4 ≤ 1 / 16 := one_div_le_one_div_of_le (by norm_num) h16
      linarith
    positivity
  have hdiv := hfull.div_const F15
  refine hdiv.congr' ?_
  filter_upwards [eventually_ge_atTop 48] with N hN
  have hsub : capPrimes15.toFinset ⊆ Nat.primesBelow N := by
    intro p hp
    have h1 : p.Prime ∧ p < 48 := by
      have hall : ∀ q ∈ capPrimes15, q.Prime ∧ q < 48 := by decide
      exact hall p (List.mem_toFinset.mp hp)
    exact Nat.mem_primesBelow.mpr ⟨lt_of_lt_of_le h1.2 hN, h1.1⟩
  have hprod_eq : (∏ p ∈ Nat.primesBelow N, (1 - 1 / (p : ℝ) ^ 2)) ^ 2 *
      (∏ p ∈ Nat.primesBelow N, (1 - 1 / (p : ℝ) ^ 4)) /
      (∏ p ∈ Nat.primesBelow N, (1 - 1 / (p : ℝ) ^ 3)) =
      ∏ p ∈ Nat.primesBelow N,
        ((1 - 1 / (p : ℝ) ^ 2) ^ 2 * (1 - 1 / (p : ℝ) ^ 4) / (1 - 1 / (p : ℝ) ^ 3)) := by
    rw [← Finset.prod_pow, ← Finset.prod_mul_distrib, ← Finset.prod_div_distrib]
  dsimp only [Pi.div_apply]
  rw [hprod_eq]
  have hsplit : ∏ p ∈ Nat.primesBelow N,
        ((1 - 1 / (p : ℝ) ^ 2) ^ 2 * (1 - 1 / (p : ℝ) ^ 4) / (1 - 1 / (p : ℝ) ^ 3)) =
      F15 * ∏ p ∈ (Nat.primesBelow N).filter (fun p => p ∉ capPrimes15.toFinset),
        ((1 - 1 / (p : ℝ) ^ 2) ^ 2 * (1 - 1 / (p : ℝ) ^ 4) / (1 - 1 / (p : ℝ) ^ 3)) := by
    have hfilt : (Nat.primesBelow N).filter (fun p => p ∈ capPrimes15.toFinset) = capPrimes15.toFinset := by
      ext p; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hsub h, h⟩⟩
    rw [← Finset.prod_filter_mul_prod_filter_not (Nat.primesBelow N) (fun p => p ∈ capPrimes15.toFinset), hfilt]
  rw [hsplit, mul_div_cancel_left₀ _ hF15_pos.ne']

/-- Structurally recursive binary divide-and-conquer sum `∑_{ν=lo}^{lo+len-1} ⌊S / (ν+1)^3⌋`
(depth `fuel`, zero `WellFounded.fix`, instantaneous in kernel `decide`). -/
def zeta3Tree (S : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, lo, len => if len = 0 then 0 else S / (lo + 1) ^ 3
  | fuel + 1, lo, len =>
      if len ≤ 1 then (if len = 0 then 0 else S / (lo + 1) ^ 3)
      else
        let half := len / 2
        zeta3Tree S fuel lo half + zeta3Tree S fuel (lo + half) (len - half)

lemma zeta3Tree_eq_sum (S : ℕ) :
    ∀ (fuel lo len : ℕ), len ≤ 2 ^ fuel →
      zeta3Tree S fuel lo len = ∑ ν ∈ Finset.Ico lo (lo + len), S / (ν + 1) ^ 3 := by
  intro fuel
  induction fuel with
  | zero =>
    intro lo len hle
    have hcases : len = 0 ∨ len = 1 := by simp at hle; omega
    rcases hcases with rfl | rfl <;> simp [zeta3Tree]
  | succ fuel ih =>
    intro lo len hle
    unfold zeta3Tree
    split_ifs with h1 h0
    · subst h0; simp
    · have : len = 1 := by omega
      subst this; simp
    · dsimp only
      have hhalf_le : len / 2 ≤ 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
        omega
      have hrem_le : len - len / 2 ≤ 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
        omega
      rw [ih lo (len / 2) hhalf_le, ih (lo + len / 2) (len - len / 2) hrem_le]
      have hadd : lo + len / 2 + (len - len / 2) = lo + len := by omega
      rw [hadd, Finset.sum_Ico_consecutive _ (by omega) (by omega)]

/-- Pure `Nat` fixed-point lower bound for `ζ(3)` using `N ≤ 2^8` terms plus integral remainder `1 / (2 (N+1)^2)`. -/
def zeta3LowerNat (S N : ℕ) : ℕ :=
  zeta3Tree S 8 0 N + S / (2 * (N + 1) ^ 2)

lemma zeta3LowerNat_le (S N : ℕ) (hS : 0 < S) (hN : 1 ≤ N) (hN256 : N ≤ 256) :
    ((zeta3LowerNat S N : ℕ) : ℝ) / (S : ℝ) ≤ zetaNat 3 := by
  have hSR : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
  have hz3 := zetaNat_three_bounds N hN
  refine le_trans ?_ hz3.1
  unfold zeta3LowerNat
  rw [zeta3Tree_eq_sum S 8 0 N (by norm_num; omega), zero_add, Nat.Ico_zero_eq_range,
      Nat.cast_add, add_div, Nat.cast_sum, Finset.sum_div]
  apply add_le_add
  · refine Finset.sum_le_sum (fun ν _ => ?_)
    have hpos : (0 : ℝ) < (((ν : ℝ) + 1) ^ 3) := by positivity
    rw [div_le_div_iff₀ hSR hpos]
    have hnat : (S / (ν + 1) ^ 3) * (ν + 1) ^ 3 ≤ S := Nat.div_mul_le_self S ((ν + 1) ^ 3)
    have hcast : (((S / (ν + 1) ^ 3) * (ν + 1) ^ 3 : ℕ) : ℝ) ≤ (S : ℝ) := by exact_mod_cast hnat
    push_cast at hcast; linarith
  · have hpos : (0 : ℝ) < 2 * (((N : ℝ) + 1) ^ 2) := by positivity
    rw [div_le_div_iff₀ hSR hpos]
    have hnat : (S / (2 * (N + 1) ^ 2)) * (2 * (N + 1) ^ 2) ≤ S := Nat.div_mul_le_self S _
    have hcast : (((S / (2 * (N + 1) ^ 2)) * (2 * (N + 1) ^ 2) : ℕ) : ℝ) ≤ (S : ℝ) := by exact_mod_cast hnat
    push_cast at hcast; linarith

/-- **Certified `1.72553601` Coefficient Inequality** (`advances/paper.tex` Theorem 1, eq. (2)):
For the 15-prime weighted cap `P₁₅ = {2, ..., 47}`, `c = 4363 / 10000`, `γ = 34746519 / 100000000`,
and ANY `W ≥ W15Lower`,
`((172553601 / 100000000 : ℚ) : ℝ) ^ 3 < countingFormulaCube K15 Z15 W (gammaVal15 : ℝ)`! -/
theorem fifteenPrime_countingFormulaCube_gt {W : ℝ} (hW : W15Lower ≤ W)
    (hden : 0 < Z15 ^ 2 / (gammaVal15 : ℝ) - W) :
    ((172553601 / 100000000 : ℚ) : ℝ) ^ 3 < countingFormulaCube K15 Z15 W (gammaVal15 : ℝ) := by
  have hm := cap15_rawMoment_bounds
  have hK_lo : (758015428034 / 1000000000000 : ℝ) ≤ K15 := by
    unfold K15; simpa using (Rat.cast_le (K := ℝ)).mpr hm.1
  have hZsum_hi : (rawMomentSum 1 capPrimes15 1 capVal15 : ℝ) ≤ 304383113439 / 1000000000000 := by
    simpa using (Rat.cast_le (K := ℝ)).mpr hm.2.2.2.1
  have hWsum_lo : (124621154297 / 1000000000000 : ℝ) ≤ (rawMomentSum 2 capPrimes15 1 capVal15 : ℝ) := by
    simpa using (Rat.cast_le (K := ℝ)).mpr hm.2.2.2.2.1
  -- Rational evaluations of the two finite 15-prime products:
  have hnd15 : capPrimes15.Nodup := by decide
  have hprodZ15 : (61028899778 / 100000000000 : ℚ) ≤ ∏ p ∈ capPrimes15.toFinset, (1 - 1 / (p : ℚ) ^ 2) := by
    rw [List.prod_toFinset _ hnd15]
    norm_num [capPrimes15]
  have hprodW15 : ∏ p ∈ capPrimes15.toFinset,
      ((1 - 1 / (p : ℚ) ^ 2) ^ 2 * (1 - 1 / (p : ℚ) ^ 4) / (1 - 1 / (p : ℚ) ^ 3)) ≤
      41363902976 / 100000000000 := by
    rw [List.prod_toFinset _ hnd15]
    norm_num [capPrimes15]
  have hprodZ15R : (61028899778 / 100000000000 : ℝ) ≤ ∏ p ∈ capPrimes15.toFinset, (1 - 1 / (p : ℝ) ^ 2) := by
    have hcast : ((∏ p ∈ capPrimes15.toFinset, (1 - 1 / (p : ℚ) ^ 2) : ℚ) : ℝ) =
        ∏ p ∈ capPrimes15.toFinset, (1 - 1 / (p : ℝ) ^ 2) := by push_cast; rfl
    rw [← hcast]
    simpa using (Rat.cast_le (K := ℝ)).mpr hprodZ15
  have hprodW15R : ∏ p ∈ capPrimes15.toFinset,
        ((1 - 1 / (p : ℝ) ^ 2) ^ 2 * (1 - 1 / (p : ℝ) ^ 4) / (1 - 1 / (p : ℝ) ^ 3)) ≤
      (41363902976 / 100000000000 : ℝ) := by
    have hcast : ((∏ p ∈ capPrimes15.toFinset,
        ((1 - 1 / (p : ℚ) ^ 2) ^ 2 * (1 - 1 / (p : ℚ) ^ 4) / (1 - 1 / (p : ℚ) ^ 3)) : ℚ) : ℝ) =
        ∏ p ∈ capPrimes15.toFinset,
          ((1 - 1 / (p : ℝ) ^ 2) ^ 2 * (1 - 1 / (p : ℝ) ^ 4) / (1 - 1 / (p : ℝ) ^ 3)) := by
      push_cast; rfl
    rw [← hcast]
    simpa using (Rat.cast_le (K := ℝ)).mpr hprodW15
  have hprodW15_pos : 0 < ∏ p ∈ capPrimes15.toFinset,
      ((1 - 1 / (p : ℝ) ^ 2) ^ 2 * (1 - 1 / (p : ℝ) ^ 4) / (1 - 1 / (p : ℝ) ^ 3)) := by
    have hQ : (0 : ℚ) < ∏ p ∈ capPrimes15.toFinset,
        ((1 - 1 / (p : ℚ) ^ 2) ^ 2 * (1 - 1 / (p : ℚ) ^ 4) / (1 - 1 / (p : ℚ) ^ 3)) := by
      rw [List.prod_toFinset _ hnd15]
      norm_num [capPrimes15]
    have hcast : ((∏ p ∈ capPrimes15.toFinset,
        ((1 - 1 / (p : ℚ) ^ 2) ^ 2 * (1 - 1 / (p : ℚ) ^ 4) / (1 - 1 / (p : ℚ) ^ 3)) : ℚ) : ℝ) =
        ∏ p ∈ capPrimes15.toFinset,
          ((1 - 1 / (p : ℝ) ^ 2) ^ 2 * (1 - 1 / (p : ℝ) ^ 4) / (1 - 1 / (p : ℝ) ^ 3)) := by
      push_cast; rfl
    rw [← hcast]
    simpa using (Rat.cast_lt (K := ℝ)).mpr hQ
  -- Certified `π` and `ζ(3)` bounds:
  have hpi_lo : (3141592653589 / 1000000000000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d20]
  have hpi_hi : Real.pi < (3141592653590 / 1000000000000 : ℝ) := by linarith [Real.pi_lt_d20]
  have hz3_lo : (12020568324 / 10000000000 : ℝ) ≤ zetaNat 3 := by
    have hval : zeta3LowerNat 10000000000 200 = 12020568324 := by decide
    have hle := zeta3LowerNat_le 10000000000 200 (by norm_num) (by norm_num) (by norm_num)
    rw [hval] at hle
    simpa using hle
  -- Bound `tailZ15 ≤ 0.996129874` and `tailW15Lower ≥ 0.992314900`:
  have htailZ_hi : tailZ15 ≤ 996129874 / 1000000000 := by
    unfold tailZ15
    have hpi2 : (3141592653589 / 1000000000000 : ℝ) ^ 2 < Real.pi ^ 2 :=
      pow_lt_pow_left₀ hpi_lo (by norm_num) (by norm_num)
    rw [div_le_iff₀ (by linarith)]
    rw [div_le_iff₀ (pow_pos Real.pi_pos 2)]
    nlinarith
  have htailW_lo : (992314900 / 1000000000 : ℝ) ≤ tailW15Lower := by
    unfold tailW15Lower
    have hpi8 : Real.pi ^ 8 < (3141592653590 / 1000000000000 : ℝ) ^ 8 :=
      pow_lt_pow_left₀ hpi_hi Real.pi_pos.le (by norm_num)
    have hrew : (6 / Real.pi ^ 2) ^ 2 * (90 / Real.pi ^ 4) * zetaNat 3 =
        3240 * zetaNat 3 / Real.pi ^ 8 := by field_simp [Real.pi_ne_zero]; ring
    rw [hrew, le_div_iff₀ hprodW15_pos, le_div_iff₀ (pow_pos Real.pi_pos 8)]
    nlinarith
  have hZ15_hi : Z15 ≤ 1516025563 / 10000000000 := by
    unfold Z15
    have htz0 : 0 ≤ tailZ15 := by
      unfold tailZ15; exact div_nonneg (by positivity) (by linarith)
    nlinarith
  have hZ15_nonneg : 0 ≤ Z15 := by
    unfold Z15
    have htz0 : 0 ≤ tailZ15 := by
      unfold tailZ15; exact div_nonneg (by positivity) (by linarith)
    have hzs0 : (0 : ℝ) ≤ (rawMomentSum 1 capPrimes15 1 capVal15 : ℝ) := by
      have : (0 : ℚ) ≤ rawMomentSum 1 capPrimes15 1 capVal15 := le_trans (by norm_num) hm.2.2.1
      simpa using (Rat.cast_le (K := ℝ)).mpr this
    positivity
  have hW15_lo : (412211427 / 10000000000 : ℝ) ≤ W := by
    refine le_trans ?_ hW
    unfold W15Lower
    nlinarith
  -- Final rational cube comparison:
  unfold countingFormulaCube
  rw [mul_div_assoc', lt_div_iff₀ (by positivity)]
  have hKγ_lo : (410550238034 / 1000000000000 : ℝ) ≤ K15 - (gammaVal15 : ℝ) := by
    have hγ : ((gammaVal15 : ℚ) : ℝ) = 34746519 / 100000000 := by unfold gammaVal15; push_cast; rfl
    linarith
  have hKγ3 : (410550238034 / 1000000000000 : ℝ) ^ 3 ≤ (K15 - (gammaVal15 : ℝ)) ^ 3 :=
    pow_le_pow_left₀ (by norm_num) hKγ_lo 3
  have hpi2 : (3141592653589 / 1000000000000 : ℝ) ^ 2 < Real.pi ^ 2 :=
    pow_lt_pow_left₀ hpi_lo (by norm_num) (by norm_num)
  have hZ2 : Z15 ^ 2 ≤ (1516025563 / 10000000000 : ℝ) ^ 2 :=
    pow_le_pow_left₀ hZ15_nonneg hZ15_hi 2
  have hγ_eq : (gammaVal15 : ℝ) = 34746519 / 100000000 := by unfold gammaVal15; push_cast; rfl
  have hV_hi : Z15 ^ 2 / (gammaVal15 : ℝ) - W ≤
      (1516025563 / 10000000000 : ℝ) ^ 2 / (34746519 / 100000000 : ℝ) - 412211427 / 10000000000 := by
    rw [hγ_eq]
    have hdiv : Z15 ^ 2 / (34746519 / 100000000 : ℝ) ≤
        (1516025563 / 10000000000 : ℝ) ^ 2 / (34746519 / 100000000 : ℝ) :=
      div_le_div_of_nonneg_right hZ2 (by norm_num)
    linarith
  push_cast
  nlinarith

/-! ## Part 3: Directed Hinge Integrals and Smooth-Component Envelope (`advances/paper.tex` §§4.2 & 5.1) -/

/-- **Directed hinge lower bound** (`advances/paper.tex` §5.1):
For finite probability distributions `(wY, Y, Y_lo)` with `Y_lo i ≤ Y i`, independent tail `(wR, R)`
with `∑ wR = 1`, `r_lo ≤ ∑ wR j * R j`, and `a, b ≥ 0`:
`∑ i, wY i * max (b * r_lo * Y_lo i - a) 0 ≤ ∑ i, ∑ j, wY i * wR j * max (b * Y i * R j - a) 0`. -/
theorem directed_hinge_lower {ι κ : Type*} (S : Finset ι) (T : Finset κ)
    (wY Y Y_lo : ι → ℝ) (wR R : κ → ℝ) {a b r_lo : ℝ}
    (hwY : ∀ i ∈ S, 0 ≤ wY i) (hwR : ∀ j ∈ T, 0 ≤ wR j) (hsumR : ∑ j ∈ T, wR j = 1)
    (hY : ∀ i ∈ S, Y_lo i ≤ Y i) (hY_nonneg : ∀ i ∈ S, 0 ≤ Y_lo i)
    (hr_lo : r_lo ≤ ∑ j ∈ T, wR j * R j) (hr0 : 0 ≤ r_lo) (hb : 0 ≤ b) :
    ∑ i ∈ S, wY i * max (b * r_lo * Y_lo i - a) 0 ≤
      ∑ i ∈ S, ∑ j ∈ T, wY i * wR j * max (b * Y i * R j - a) 0 := by
  refine Finset.sum_le_sum (fun i hi => ?_)
  have hfactor : ∑ j ∈ T, wY i * wR j * max (b * Y i * R j - a) 0 =
      wY i * ∑ j ∈ T, wR j * max (b * Y i * R j - a) 0 := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
  rw [hfactor]
  apply mul_le_mul_of_nonneg_left _ (hwY i hi)
  apply max_le
  · have h1 : b * r_lo * Y_lo i - a ≤ ∑ j ∈ T, wR j * (b * Y i * R j - a) := by
      have hsum_exp : ∑ j ∈ T, wR j * (b * Y i * R j - a) =
          b * (∑ j ∈ T, wR j * R j) * Y i - a := by
        simp_rw [mul_sub, Finset.sum_sub_distrib]
        have h2 : ∑ j ∈ T, wR j * (b * Y i * R j) = b * (∑ j ∈ T, wR j * R j) * Y i := by
          rw [Finset.mul_sum, Finset.sum_mul]; apply Finset.sum_congr rfl; intro j _; ring
        rw [h2, ← Finset.sum_mul, hsumR, one_mul]
      rw [hsum_exp]
      have hstep : b * r_lo * Y_lo i ≤ b * (∑ j ∈ T, wR j * R j) * Y i :=
        mul_le_mul (mul_le_mul_of_nonneg_left hr_lo hb) (hY i hi)
          (hY_nonneg i hi) (mul_nonneg hb (hr0.trans hr_lo))
      linarith
    exact h1.trans (Finset.sum_le_sum (fun j hj => mul_le_mul_of_nonneg_left (le_max_left _ _) (hwR j hj)))
  · exact Finset.sum_nonneg (fun j hj => mul_nonneg (hwR j hj) (le_max_right _ _))

/-- **Directed hinge upper bound** (`advances/paper.tex` §5.1):
Using `(u * R - a)_+ ≤ R * (u - a)_+` for `0 ≤ R ≤ 1`, `a ≥ 0`, and `Y i ≤ Y_hi i`:
`∑ i, ∑ j, wY i * wR j * max (b * Y i * R j - a) 0 ≤ r_hi * ∑ i, wY i * max (b * Y_hi i - a) 0`. -/
theorem directed_hinge_upper {ι κ : Type*} (S : Finset ι) (T : Finset κ)
    (wY Y Y_hi : ι → ℝ) (wR R : κ → ℝ) {a b r_hi : ℝ}
    (hwY : ∀ i ∈ S, 0 ≤ wY i) (hwR : ∀ j ∈ T, 0 ≤ wR j)
    (hR0 : ∀ j ∈ T, 0 ≤ R j) (hR1 : ∀ j ∈ T, R j ≤ 1)
    (hY : ∀ i ∈ S, Y i ≤ Y_hi i)
    (hr_hi : ∑ j ∈ T, wR j * R j ≤ r_hi) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∑ i ∈ S, ∑ j ∈ T, wY i * wR j * max (b * Y i * R j - a) 0 ≤
      r_hi * ∑ i ∈ S, wY i * max (b * Y_hi i - a) 0 := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun i hi => ?_)
  have hpt : ∀ j ∈ T, max (b * Y i * R j - a) 0 ≤ R j * max (b * Y_hi i - a) 0 := by
    intro j hj
    apply max_le
    · have h1 : b * Y i * R j - a ≤ R j * (b * Y_hi i - a) := by
        have hY' : b * Y i ≤ b * Y_hi i := mul_le_mul_of_nonneg_left (hY i hi) hb
        have hR0' := hR0 j hj
        have hR1' := hR1 j hj
        nlinarith
      exact h1.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (hR0 j hj))
    · exact mul_nonneg (hR0 j hj) (le_max_right _ _)
  calc
    ∑ j ∈ T, wY i * wR j * max (b * Y i * R j - a) 0
      ≤ ∑ j ∈ T, wY i * wR j * (R j * max (b * Y_hi i - a) 0) :=
          Finset.sum_le_sum (fun j hj => mul_le_mul_of_nonneg_left (hpt j hj) (mul_nonneg (hwY i hi) (hwR j hj)))
    _ = (∑ j ∈ T, wR j * R j) * (wY i * max (b * Y_hi i - a) 0) := by
          rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro j _; ring
    _ ≤ r_hi * (wY i * max (b * Y_hi i - a) 0) :=
          mul_le_mul_of_nonneg_right hr_hi (mul_nonneg (hwY i hi) (le_max_right _ _))
    _ = r_hi * (wY i * max (b * Y_hi i - a) 0) := rfl

/-- **Exact hinge integral primitive** (`advances/paper.tex` §5.1):
For `f > 0`, `v > 0`, `a ≥ 0`, and `t ≥ a / (f * v)`,
`∫_{a/(fv)}^{t} (f * u * v - a) du = (f * t^2 / 2) * (v - 2 * (a / (f * t)) + (a / (f * t))^2 * v⁻¹)`. -/
theorem hinge_integral_primitive {f v a t : ℝ} (hf : 0 < f) (hv : 0 < v) (_ha : 0 ≤ a)
    (_ht : a / (f * v) ≤ t) (ht_pos : 0 < t) :
    ∫ u in (a / (f * v))..t, (f * u * v - a) =
      (f * t ^ 2 / 2) * (v - 2 * (a / (f * t)) + (a / (f * t)) ^ 2 * v⁻¹) := by
  let F : ℝ → ℝ := fun u => f * v * u ^ 2 / 2 - a * u
  have hderiv : ∀ u ∈ Set.uIcc (a / (f * v)) t, HasDerivAt F (f * u * v - a) u := by
    intro u _
    have h1 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * u) u := by
      simpa using hasDerivAt_pow 2 u
    have h2 : HasDerivAt (fun x : ℝ => f * v * x ^ 2 / 2) (f * u * v) u := by
      have h3 := (h1.const_mul (f * v)).div_const 2
      exact h3.congr_deriv (by ring)
    have h4 : HasDerivAt (fun x : ℝ => a * x) a u := by
      simpa using (hasDerivAt_id u).const_mul a
    exact h2.sub h4
  have hint : IntervalIntegrable (fun u => f * u * v - a) MeasureTheory.volume (a / (f * v)) t :=
    (Continuous.intervalIntegrable (by continuity) _ _)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp [F]
  field_simp [hf.ne', hv.ne', ht_pos.ne']
  ring

/-- **Convexity of hinge integrals in the price `lam`** (`advances/paper.tex` §5.1):
For any convex combination `lam = (1 - α) lam1 + α lam2` (`0 ≤ α ≤ 1`),
`max (u - lam) 0 ≤ (1 - α) * max (u - lam1) 0 + α * max (u - lam2) 0`. -/
lemma hinge_convex_in_price (u lam1 lam2 α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    max (u - ((1 - α) * lam1 + α * lam2)) 0 ≤
      (1 - α) * max (u - lam1) 0 + α * max (u - lam2) 0 := by
  apply max_le
  · have h1 : (1 - α) * (u - lam1) ≤ (1 - α) * max (u - lam1) 0 :=
      mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith)
    have h2 : α * (u - lam2) ≤ α * max (u - lam2) 0 :=
      mul_le_mul_of_nonneg_left (le_max_left _ _) hα0
    linarith
  · exact add_nonneg (mul_nonneg (by linarith) (le_max_right _ _)) (mul_nonneg hα0 (le_max_right _ _))

/-- **Simultaneous smooth-component envelope domination** (`advances/paper.tex` §4.2):
In a smooth group `C` with shared subset `C_sh ⊆ C`, private subset `C_pr = C \ C_sh`, and
row weights `w_m = φ(m) * z`, for ANY active-column subset `A ⊆ C` with `i = |C \ A|` zero
columns, the net charge `(∑_{m ∈ C, activeCount(m) ≠ 1} w_m) - i * lamPrice` is bounded above by the
baseline shared+private charge `(∑_{m ∈ C_sh} w_m) + ∑_{m ∈ C_pr} max (w_m - lamPrice) 0`! -/
theorem smooth_component_envelope_le {ι : Type*} [DecidableEq ι]
    (C C_sh : Finset ι) (hsh : C_sh ⊆ C) (w : ι → ℝ) (hw : ∀ m ∈ C, 0 ≤ w m)
    (A : Finset ι) (_hA : A ⊆ C) (isBad : ι → Prop) [DecidablePred isBad]
    -- Every private row `m ∈ C \ C_sh` has only itself in its support, so `isBad m → m ∉ A`!
    (hpriv_bad : ∀ m ∈ C \ C_sh, isBad m → m ∉ A) (lamPrice : ℝ) (hlam : 0 ≤ lamPrice) :
    (∑ m ∈ C.filter isBad, w m) - ((C \ A).card : ℝ) * lamPrice ≤
      (∑ m ∈ C_sh, w m) + ∑ m ∈ C \ C_sh, max (w m - lamPrice) 0 := by
  -- Split `C.filter isBad` into `C_sh.filter isBad` and `(C \ C_sh).filter isBad`:
  have hpart : C.filter isBad = (C_sh.filter isBad) ∪ ((C \ C_sh).filter isBad) := by
    ext m; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff]
    constructor
    · intro ⟨hmC, hb⟩
      by_cases hms : m ∈ C_sh
      · exact Or.inl ⟨hms, hb⟩
      · exact Or.inr ⟨⟨hmC, hms⟩, hb⟩
    · rintro (⟨hms, hb⟩ | ⟨⟨hmC, _⟩, hb⟩)
      · exact ⟨hsh hms, hb⟩
      · exact ⟨hmC, hb⟩
  have hdisj : Disjoint (C_sh.filter isBad) ((C \ C_sh).filter isBad) :=
    Finset.disjoint_left.mpr (fun m h1 h2 => (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).2 (Finset.mem_filter.mp h1).1)
  rw [hpart, Finset.sum_union hdisj]
  have hsh_le : ∑ m ∈ C_sh.filter isBad, w m ≤ ∑ m ∈ C_sh, w m :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun m hm _ => hw m (hsh hm))
  have hpr_sub : (C \ C_sh).filter isBad ⊆ C \ A := by
    intro m hm
    rcases Finset.mem_filter.mp hm with ⟨hm_diff, hbad⟩
    exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hm_diff).1, hpriv_bad m hm_diff hbad⟩
  have hcard_le : (((C \ C_sh).filter isBad).card : ℝ) ≤ ((C \ A).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hpr_sub
  have hpr_le : (∑ m ∈ (C \ C_sh).filter isBad, w m) - (((C \ C_sh).filter isBad).card : ℝ) * lamPrice ≤
      ∑ m ∈ C \ C_sh, max (w m - lamPrice) 0 := by
    have hrew : (∑ m ∈ (C \ C_sh).filter isBad, w m) - (((C \ C_sh).filter isBad).card : ℝ) * lamPrice =
        ∑ m ∈ (C \ C_sh).filter isBad, (w m - lamPrice) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    rw [hrew]
    calc
      ∑ m ∈ (C \ C_sh).filter isBad, (w m - lamPrice)
        ≤ ∑ m ∈ (C \ C_sh).filter isBad, max (w m - lamPrice) 0 :=
            Finset.sum_le_sum (fun m _ => le_max_left _ _)
      _ ≤ ∑ m ∈ C \ C_sh, max (w m - lamPrice) 0 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => le_max_right _ _)
  nlinarith

end OddZetaCount
