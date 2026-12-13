import OddZetaCount.LocalOrder
import OddZetaCount.SiegelBounds

/-!
# Local coefficient bounds for the actual binomial blocks

A complete block has factorial n!, and the last block has factorial
(j % n)!. The two shifts in the reflected basis have integral centers.
-/

set_option autoImplicit false
namespace OddZetaCount.FixedSpan
open Polynomial Finset

def CoeffFloor (p : ℕ) (a : ℤ) (f : ℚ[X]) : Prop :=
  ∀ j, AtLeast p a (f.coeff j)

namespace CoeffFloor
variable {p : ℕ} [Fact p.Prime] {a b : ℤ} {f g : ℚ[X]}

omit [Fact p.Prime] in
lemma mono (hf : CoeffFloor p a f) (hle : b ≤ a) : CoeffFloor p b f :=
  fun i => (hf i).mono hle

lemma add (hf : CoeffFloor p a f) (hg : CoeffFloor p a g) :
    CoeffFloor p a (f+g) := by
  intro i
  rw [coeff_add]
  exact (hf i).add (hg i)

omit [Fact p.Prime] in
lemma neg (hf : CoeffFloor p a f) : CoeffFloor p a (-f) := by
  intro i hi
  rw [coeff_neg] at hi ⊢
  rw [padicValRat.neg]
  exact hf i (neg_ne_zero.mp hi)

lemma mul (hf : CoeffFloor p a f) (hg : CoeffFloor p b g) :
    CoeffFloor p (a+b) (f*g) := by
  intro i
  rw [coeff_mul]
  exact AtLeast.sum _ _ (fun z _ => (hf z.1).mul (hg z.2))

omit [Fact p.Prime] in
lemma const {x : ℚ} (hx : AtLeast p a x) : CoeffFloor p a (C x) := by
  intro i
  rw [coeff_C]
  split_ifs
  · exact hx
  · exact AtLeast.zero _ _

lemma pow (hf : CoeffFloor p a f) (k : ℕ) : CoeffFloor p ((k:ℤ)*a) (f^k) := by
  induction k with
  | zero =>
    have h : CoeffFloor p 0 (C (1:ℚ)) := const (by simp [AtLeast])
    simpa using h
  | succ k ih =>
    rw [pow_succ,Nat.cast_succ,add_mul,one_mul]
    exact ih.mul hf

lemma prod {ι : Type*} (s : Finset ι) (f : ι → ℚ[X])
    (h : ∀ i ∈ s, CoeffFloor p 0 (f i)) : CoeffFloor p 0 (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h : CoeffFloor p 0 (C (1:ℚ)) := const (by simp [AtLeast])
    simpa using h
  | insert i s hi ih =>
    rw [prod_insert hi]
    simpa using (h i (mem_insert_self _ _)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

lemma choose (hf : CoeffFloor p 0 f) (m : ℕ) :
    CoeffFloor p (-(m.factorial.factorization p : ℤ)) ((choosePolyQ m).comp f) := by
  rw [choosePolyQ,fallingPolyQ,mul_comp,C_comp,Polynomial.prod_comp]
  have hc : AtLeast p (-(m.factorial.factorization p : ℤ)) (1 / (m.factorial:ℚ)) := by
    intro _
    rw [padicValRat.div one_ne_zero (by positivity),padicValRat.one,padicValRat.of_nat,
      Nat.factorization_def _ (Fact.out : p.Prime),zero_sub]
  have hf' : CoeffFloor p 0 (∏ i ∈ range m, (X - C (i:ℚ)).comp f) := by
    apply prod
    intro i _
    rw [sub_comp,X_comp,C_comp,sub_eq_add_neg]
    exact hf.add (const (AtLeast.nat p i)).neg
  simpa using (const hc).mul hf'

end CoeffFloor

def basisCost (n j p : ℕ) :=
  (j / n) * n.factorial.factorization p + (j % n).factorial.factorization p

lemma coeffFloor_basisE {n p : ℕ} (hn : Even n) (hn0 : 0 < n) (hp : p.Prime) (j : ℕ) :
    CoeffFloor p (-(basisCost n j p : ℤ)) (basisE n j) := by
  have : Fact p.Prime := ⟨hp⟩
  have hhalf : CoeffFloor p 0 (C ((n : ℚ)/2)) := by
    obtain ⟨k,hk⟩ := hn
    rw [show (n:ℚ)/2 = k by rw [hk,Nat.cast_add]; ring]
    exact CoeffFloor.const (AtLeast.nat p _)
  have hx : CoeffFloor p 0 X := by
    intro i
    rw [coeff_X]
    split_ifs <;> simp [AtLeast]
  have hblock (P : ℚ[X]) (hP : CoeffFloor p 0 P) :
      CoeffFloor p (-(basisCost n j p : ℤ)) ((basisV n j).comp P) := by
    simp only [basisV, ite_eq_right hn0.ne',mul_comp,pow_comp,comp_assoc,add_comp,X_comp,C_comp]
    have hpc := hP.add hhalf
    simpa [basisCost,neg_add,mul_neg,add_comm] using
      ((hpc.choose n).pow (j/n)).mul (hpc.choose (j%n))
  exact CoeffFloor.add (by simpa using hblock X hx) (hblock _ hx.neg)

lemma basisCost_le {n j p : ℕ} (hp : p.Prime) : basisCost n j p ≤ j / (p-1) := by
  have hp' : 0 < p-1 := by have := hp.two_le; omega
  rw [Nat.le_div_iff_mul_le hp',basisCost,add_mul,mul_assoc]
  have h (m : ℕ) : (m.factorial.factorization p) * (p-1) ≤ m :=
    (Nat.le_div_iff_mul_le hp').mp (factorization_factorial_le_div hp m)
  calc
    _ ≤ (j/n)*n + j%n := Nat.add_le_add (Nat.mul_le_mul_left _ (h n)) (h _)
    _ = j := by rw [mul_comm,add_comm,Nat.mod_add_div]

lemma basisCost_zero {n j p : ℕ} (hp : p.Prime) (hn : 0 < n) (hnp : n < p) :
    basisCost n j p = 0 := by
  have h (m : ℕ) (hm : m < p) : m.factorial.factorization p = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (mt hp.dvd_factorial.mp (not_le.mpr hm))
  rw [basisCost, h n hnp, h _ ((Nat.mod_lt _ hn).trans hnp)]
  simp

end OddZetaCount.FixedSpan
