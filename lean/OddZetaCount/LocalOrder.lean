import OddZetaCount.LatticeHeight
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# Rational expansions of integral determinants

All computations take place in ℚ. A valuation bound includes zero, so
that cancellations in a row expansion do not require special cases.
-/

set_option autoImplicit false
namespace OddZetaCount.FixedSpan
open Finset Matrix

def AtLeast (p : ℕ) (a : ℤ) (x : ℚ) : Prop := x ≠ 0 → a ≤ padicValRat p x

namespace AtLeast
variable {p : ℕ} [Fact p.Prime] {a b : ℤ} {x y : ℚ}

theorem zero (p : ℕ) (a : ℤ) : AtLeast p a 0 := fun h => (h rfl).elim

theorem int (p : ℕ) (x : ℤ) : AtLeast p 0 (x : ℚ) := by
  intro _
  rw [padicValRat.of_int]
  positivity

theorem nat (p : ℕ) (x : ℕ) : AtLeast p 0 (x : ℚ) := by
  intro _
  rw [padicValRat.of_nat]
  positivity

omit [Fact p.Prime] in
theorem mono (h : AtLeast p a x) (hab : b ≤ a) : AtLeast p b x :=
  fun hn => hab.trans (h hn)

theorem mul (hx : AtLeast p a x) (hy : AtLeast p b y) : AtLeast p (a+b) (x*y) := by
  intro h
  obtain ⟨hx',hy'⟩ := mul_ne_zero_iff.mp h
  rw [padicValRat.mul hx' hy']
  exact add_le_add (hx hx') (hy hy')

theorem add (hx : AtLeast p a x) (hy : AtLeast p a y) : AtLeast p a (x+y) := by
  intro h
  by_cases h0 : x = 0
  · subst x
    rw [zero_add] at h ⊢
    exact hy h
  by_cases h1 : y = 0
  · subst y
    rw [add_zero] at h ⊢
    exact hx h
  exact (le_min (hx h0) (hy h1)).trans (padicValRat.min_le_padicValRat_add h)

theorem pow (hx : AtLeast p a x) (k : ℕ) : AtLeast p ((k : ℤ)*a) (x^k) := by
  intro h
  rw [padicValRat.pow]
  by_cases hk : k = 0
  · simp [hk]
  exact mul_le_mul_of_nonneg_left (hx (fun he => h (by rw [he,zero_pow hk]))) (by positivity)

theorem sum {ι : Type*} (s : Finset ι) (f : ι → ℚ)
    (h : ∀ i ∈ s, AtLeast p a (f i)) : AtLeast p a (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact zero _ _
  | insert i s hi ih =>
    rw [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem prod {ι : Type*} (s : Finset ι) (f : ι → ℚ) (w : ι → ℤ)
    (h : ∀ i ∈ s, AtLeast p (w i) (f i)) : AtLeast p (∑ i ∈ s, w i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [AtLeast]
  | insert i s hi ih =>
    rw [sum_insert hi,prod_insert hi]
    exact (h i (mem_insert_self _ _)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

theorem det {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℚ) (w : ι → ℤ)
    (h : ∀ i j, AtLeast p (w i) (A i j)) : AtLeast p (∑ i, w i) A.det := by
  rw [Matrix.det_apply]
  refine sum _ _ (fun σ _ => ?_)
  have hσ := prod univ (fun i => A (σ i) i) (fun i => w (σ i)) (fun i _ => h (σ i) i)
  rw [Equiv.sum_comp σ w] at hσ
  simpa [Units.smul_def] using (int p (Equiv.Perm.sign σ : ℤ)).mul hσ

/-- Within a single term of the multilinear expansion, selecting a
template twice forces the determinant to vanish. -/
theorem expansion {ι T κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype T]
    (A : Matrix ι ι ℚ) (tag : ι → T → κ) (v : κ → ι → ℚ) (c : ι → T → ℚ)
    (w : ι → T → ℤ)
    (hrow : ∀ i j, A i j = ∑ t, c i t * v (tag i t) j)
    (hord : ∀ i t j, AtLeast p (w i t) (c i t * v (tag i t) j))
    (hcount : ∀ σ : ι → T, Function.Injective (fun i => tag i (σ i)) →
      a ≤ ∑ i, w i (σ i)) : AtLeast p a A.det := by
  classical
  have hmat : A = Matrix.of (fun i => ∑ t, c i t • v (tag i t)) := by
    ext i j
    simpa [Finset.sum_apply] using hrow i j
  have he : A.det = ∑ σ : ι → T,
      (Matrix.of fun i j => c i (σ i) * v (tag i (σ i)) j).det := by
    rw [hmat]
    exact (Matrix.detRowAlternating (R := ℚ) (n := ι)).toMultilinearMap.map_sum
      (fun i t => c i t • v (tag i t))
  rw [he]
  refine sum _ _ (fun σ _ => ?_)
  by_cases hi : Function.Injective fun i => tag i (σ i)
  · exact (det _ (fun i => w i (σ i)) (fun i j => hord i (σ i) j)).mono (hcount σ hi)
  · let V : Matrix ι ι ℚ := Matrix.of (fun i => v (tag i (σ i)))
    obtain ⟨i, j, heq, hne⟩ := Function.not_injective_iff.mp hi
    have hz : V.det = 0 := Matrix.det_zero_of_row_eq hne (by
      change v (tag i (σ i)) = v (tag j (σ j))
      exact congrArg v heq)
    rw [show (Matrix.of fun i j => c i (σ i) * v (tag i (σ i)) j).det =
      (∏ i, c i (σ i)) * V.det from Matrix.det_mul_column _ V, hz,mul_zero]
    exact zero _ _

omit [Fact p.Prime] in
theorem dvd_all {g : ℕ} {z : ℤ} (hg : g ≠ 0)
    (h : ∀ p : ℕ, p.Prime → AtLeast p (g.factorization p) (z : ℚ)) :
    (g : ℤ) ∣ z := by
  by_cases hz : z = 0
  · simp [hz]
  rw [Int.natCast_dvd, ← Nat.factorization_le_iff_dvd hg (Int.natAbs_ne_zero.mpr hz)]
  intro q
  by_cases hq : q.Prime
  · have hl := h q hq (by exact_mod_cast hz)
    rw [padicValRat.of_int] at hl
    rw [Nat.factorization_def z.natAbs hq]
    exact_mod_cast (show (g.factorization q : ℤ) ≤ (padicValNat q z.natAbs : ℤ) from hl)
  · simp [Nat.factorization_eq_zero_of_not_prime _ hq]

omit [Fact p.Prime] in
theorem dvd_power {k : ℕ} {z : ℤ} (h : AtLeast p k (z : ℚ)) :
    (p : ℤ)^k ∣ z := by
  by_cases hz : z = 0
  · simp [hz]
  have hl := h (by exact_mod_cast hz)
  rw [padicValRat.of_int] at hl
  apply dvd_trans (pow_dvd_pow (p : ℤ) (show k ≤ padicValInt p z by exact_mod_cast hl))
  exact padicValInt_dvd _

end AtLeast
end OddZetaCount.FixedSpan
