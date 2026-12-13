import OddZetaCount.LocalOrder
import OddZetaCount.OrderTally

/-!
# Local powers in maximal root minors

At primes dividing a denominator, orders are counted independently in
each denominator class. At an auxiliary prime, directions are grouped
by a square residue and a free elimination coordinate.
-/

noncomputable section
set_option autoImplicit false
namespace OddZetaCount.FixedSpan
open Finset Matrix

variable {I M : ℕ}

def rootCount (d : Fin I → ℕ) (b : ℕ) : ℕ := (univ.filter fun i => d i = b).card

def denominatorContent (S : Finset ℕ) (d : Fin I → ℕ) : ℕ :=
  ∏ b ∈ S, b^(rootCount d b * (rootCount d b - 1))

def auxiliaryOrder (I u p : ℕ) : ℕ :=
  ⌈(I : ℝ)^2 / ((u : ℝ)*(p+1)) - I/2⌉₊

lemma denominatorContent_pos {S : Finset ℕ} (d : Fin I → ℕ)
    (hS : ∀ b ∈ S, 0 < b) : 0 < denominatorContent S d :=
  prod_pos fun b hb => Nat.pow_pos (hS b hb)

private lemma denominator_order_le {S : Finset ℕ} {p : ℕ} (d : Fin I → ℕ)
    (hS : ∀ b ∈ S, 0 < b) (hd : ∀ i, d i ∈ S) (w : Fin I → ℕ)
    (hinj : ∀ i j, p ∣ d i → d i = d j → w i = w j → i = j) :
    (denominatorContent S d).factorization p ≤
      ∑ i, (d i).factorization p * (2 * w i) := by
  unfold denominatorContent
  rw [Nat.factorization_prod (fun b hb => pow_ne_zero _ (hS b hb).ne'),
    Finsupp.finsetSum_apply, ← sum_fiberwise_of_maps_to (fun i _ => hd i)
      (fun i => (d i).factorization p * (2*w i))]
  refine sum_le_sum (fun b hb => ?_)
  rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, mul_comm]
  by_cases hp : p ∣ b
  · let s := univ.filter (fun i => d i = b)
    have hsel : Set.InjOn w s := by
      intro i hi j hj hij
      have h1 := (mem_filter.mp hi).2
      have h2 := (mem_filter.mp hj).2
      exact hinj i j (h1.symm ▸ hp) (h1.trans h2.symm) hij
    calc
      _ ≤ b.factorization p * (2 * ∑ i ∈ s, w i) :=
        Nat.mul_le_mul_left _ (orders_distinct_lower s w hsel)
      _ = _ := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine sum_congr rfl fun i hi => ?_
        rw [(mem_filter.mp hi).2]
  · simp [Nat.factorization_eq_zero_of_not_dvd hp]

private lemma auxiliary_order_le {κ : Type*} [Fintype κ] {p u : ℕ} (hu : 0 < u)
    (hc : 2 * Fintype.card κ ≤ u*(p+1)) (a : Fin I → κ) (w : Fin I → ℕ)
    (hinj : Function.Injective fun i => (a i, w i)) :
    auxiliaryOrder I u p ≤ ∑ i, w i := by
  rw [auxiliaryOrder, Nat.ceil_le, sub_le_iff_le_add, div_le_iff₀ (by positivity)]
  have h := orders_uniform_capacity a w hinj
  rw [Fintype.card_fin] at h
  have hκ : 2 * (Fintype.card κ : ℝ) ≤ (u:ℝ)*(p+1) := by exact_mod_cast hc
  push_cast
  have he := mul_le_mul_of_nonneg_right hκ
    (by positivity : 0 ≤ (∑ i, (w i : ℝ)) + (I:ℝ)/2)
  nlinarith only [h,he]

/-- A row expansion at a denominator prime. Only rows over denominators
divisible by that prime must use the same template at a given order. -/
def DenominatorExpansion (A : Matrix (Fin I) (Fin M) ℤ)
    (d : Fin I → ℕ) (p D : ℕ) : Prop :=
  ∃ (v : Fin I → Fin (D+1) → Fin M → ℚ) (c : Fin I → Fin (D+1) → ℚ),
    (∀ i j, (A i j : ℚ) = ∑ t, c i t * v i t j) ∧
    (∀ i t j, AtLeast p (((d i).factorization p : ℤ) * (2 * t.val)) (c i t * v i t j)) ∧
    (∀ i j, p ∣ d i → d i = d j → v i = v j)

/-- The denominator factors accumulate even when the denominators share primes. -/
theorem denominatorContent_dvd {S : Finset ℕ} {D : ℕ} (d : Fin I → ℕ)
    (hS : ∀ b ∈ S, 0 < b) (hd : ∀ i, d i ∈ S)
    (A : Matrix (Fin I) (Fin M) ℤ) (h : ∀ p, p.Prime → DenominatorExpansion A d p D)
    (col : Fin I → Fin M) :
    (denominatorContent S d : ℤ) ∣ (Matrix.of fun i j => A i (col j)).det := by
  refine AtLeast.dvd_all (denominatorContent_pos d hS).ne' ?_
  intro p hp
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨v,c,hrow,hord,hgap⟩ := h p hp
  let F := Int.castRingHom ℚ
  change AtLeast p _ (F (Matrix.of fun i j => A i (col j)).det)
  rw [RingHom.map_det]
  refine AtLeast.expansion _
    (fun i t => (v i, t)) (fun z j => z.1 z.2 (col j)) c
    (fun i t => ((d i).factorization p : ℤ) * (2 * t.val))
    (fun i j => hrow i (col j)) (fun i t j => hord i t (col j)) ?_
  intro σ hσ
  have hw := denominator_order_le (p := p) d hS hd (fun i => (σ i).val)
    (fun i j hi hij he => hσ (Prod.ext (hgap i j hi hij) (Fin.ext he)))
  exact_mod_cast hw

def AuxiliaryExpansion (A : Matrix (Fin I) (Fin M) ℤ) (u p D : ℕ) : Prop :=
  ∃ (N : ℕ) (_ : 2*N ≤ u*(p+1)) (a : Fin I → Fin u → Fin N)
    (v : Fin N → Fin (D+1) → Fin M → ℚ) (c : Fin I → Fin u × Fin (D+1) → ℚ),
    (∀ i j, (A i j : ℚ) = ∑ t, c i t * v (a i t.1) t.2 j) ∧
    (∀ i (t : Fin u × Fin (D+1)) j, AtLeast p (t.2.val : ℤ) (c i t * v (a i t.1) t.2 j))

theorem auxiliaryOrder_dvd {p u D : ℕ} (hp : p.Prime) (hu : 0 < u)
    (A : Matrix (Fin I) (Fin M) ℤ) (h : AuxiliaryExpansion A u p D)
    (col : Fin I → Fin M) :
    (p : ℤ)^(auxiliaryOrder I u p) ∣ (Matrix.of fun i j => A i (col j)).det := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨N,hN,a,v,c,hrow,hord⟩ := h
  refine AtLeast.dvd_power ?_
  let F := Int.castRingHom ℚ
  change AtLeast p _ (F (Matrix.of fun i j => A i (col j)).det)
  rw [RingHom.map_det]
  refine AtLeast.expansion _
    (fun i (t : Fin u × Fin (D+1)) => (a i t.1, t.2)) (fun z j => v z.1 z.2 (col j))
    c (fun _ t => t.2.val) (fun i j => hrow i (col j)) (fun i t j => hord i t (col j)) ?_
  intro σ hσ
  have hN' : 2 * Fintype.card (Fin N) ≤ u*(p+1) := by simpa using hN
  exact_mod_cast auxiliary_order_le hu hN' (fun i => a i (σ i).1)
    (fun i => (σ i).2.val) (fun i j hij => hσ (Prod.ext (congrArg (fun z : Fin N × ℕ => z.1) hij)
      (Fin.ext (congrArg (fun z : Fin N × ℕ => z.2) hij))))

end OddZetaCount.FixedSpan
