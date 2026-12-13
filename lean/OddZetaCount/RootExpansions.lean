import OddZetaCount.EvenBasis
import OddZetaCount.BasisCost
import OddZetaCount.RootContent

/-!
# Finite even-power expansions at rational nodes

Use the actual even binomial blocks. A denominator prime sees
descending powers of x². An auxiliary prime sees ascending powers
of x² minus a fixed square residue.
-/

noncomputable section
set_option autoImplicit false
namespace OddZetaCount.FixedSpan
open Polynomial Finset

variable {n D h p : ℕ}

lemma eval_basisE_squares (hn : 0 < n) (hh : h ≤ D) (x : ℚ) :
    (basisE n (2*h)).eval x =
      ∑ t : Fin (D+1), (basisE n (2*h)).coeff (2*t.val) * (x^2)^t.val := by
  let f := basisE n (2*h)
  have he (m : ℕ) : (∑ i ∈ range (2*m), f.coeff i * x^i) =
      ∑ i ∈ range m, f.coeff (2*i) * (x^2)^i := by
    induction m with
    | zero => simp
    | succ m ih =>
      have hz : f.coeff (2*m+1) = 0 := basisE_coeff_odd n _ ⟨m,rfl⟩
      rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih, hz, zero_mul,
        add_zero, Finset.sum_range_succ (fun i => f.coeff (2*i) * (x^2)^i) m, pow_mul]
  have hdeg : f.natDegree < 2*(D+1) := by
    have hle := basisE_degree_le hn (2*h)
    unfold f
    omega
  rw [eval_eq_sum_range' hdeg, he, ← Fin.sum_univ_eq_sum_range]

def shiftedSquareCoeff (n h D r k : ℕ) : ℚ :=
  ∑ t : Fin (D+1), (basisE n (2*h)).coeff (2*t.val) *
    ((r:ℚ)^2)^(t.val-k) * (t.val.choose k : ℚ)

lemma eval_basisE_shifted (hn : 0 < n) (hh : h ≤ D) (x : ℚ) (r : ℕ) :
    (basisE n (2*h)).eval x = ∑ k : Fin (D+1),
      (x^2 - (r:ℚ)^2)^k.val * shiftedSquareCoeff n h D r k.val := by
  let a := x^2 - (r:ℚ)^2
  let b := (r:ℚ)^2
  have hpow (t : Fin (D+1)) : (x^2)^t.val =
      ∑ k : Fin (D+1), a^k.val * b^(t.val-k.val) * (t.val.choose k.val : ℚ) := by
    rw [show x^2 = a+b by unfold a b; ring, add_pow, Fin.sum_univ_eq_sum_range (fun k => a^k*b^(t.val-k)*(t.val.choose k : ℚ))]
    refine sum_subset (range_mono (Nat.succ_le_of_lt t.isLt)) ?_
    intro i _ hi
    have hti : t.val < i := by simp only [mem_range] at hi; omega
    simp [Nat.choose_eq_zero_of_lt hti]
  rw [eval_basisE_squares hn hh]
  simp_rw [hpow, Finset.mul_sum, shiftedSquareCoeff,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun k _ => sum_congr rfl fun t _ => ?_
  unfold a b
  ring

lemma shiftedSquareCoeff_order (hn : Even n) (hn0 : 0 < n) (hp : p.Prime)
    (hnp : n < p) (h D r k : ℕ) :
    AtLeast p 0 (shiftedSquareCoeff n h D r k) := by
  have : Fact p.Prime := ⟨hp⟩
  have hcoef := coeffFloor_basisE hn hn0 hp (2*h)
  rw [basisCost_zero hp hn0 hnp,Nat.cast_zero,neg_zero] at hcoef
  refine AtLeast.sum _ _ (fun t _ => ?_)
  simpa using ((hcoef (2*t.val)).mul (((AtLeast.nat p r).pow 2).pow (t.val-k))).mul
    (AtLeast.nat p (t.val.choose k))

end OddZetaCount.FixedSpan
end

/-!
# Denominator content of the actual cleared evaluation rows

Each reduced denominator has one vector of elimination coefficients.
Rows belonging to that denominator differ only in the evaluation node.
-/

noncomputable section
set_option autoImplicit false
namespace OddZetaCount.FixedSpan
open Finset Matrix Polynomial

variable {I M n u D p : ℕ}

structure RootRows (n u D : ℕ) (A : Matrix (Fin I) (Fin M) ℤ) where
  den : Fin I → ℕ
  num : Fin I → ℤ
  pos : ∀ i, 0 < den i
  dir : ℕ → Fin u → ℤ
  coord : Fin M → Fin u
  step : Fin M → Fin (D+1)
  entry : ∀ i j, (A i j : ℚ) =
    (rowClearMul (den i) (2*D) : ℚ) * (dir (den i) (coord j) : ℚ) *
      (basisE n (2*(step j).val)).eval ((num i:ℚ)/(den i:ℚ))

private lemma rowClear_order {d : ℕ} (hd : 0 < d) (hp : p.Prime) (hpd : p ∣ d)
    (m : ℕ) : AtLeast p ((m:ℤ) * d.factorization p + ((m/(p-1):ℕ):ℤ))
      (rowClearMul d m : ℚ) := by
  have : Fact p.Prime := ⟨hp⟩
  have hv : AtLeast p (d.factorization p : ℤ) (d:ℚ) := by
    intro _
    rw [Nat.factorization_def _ hp,padicValRat.of_nat]
  have hmem := Nat.mem_primeFactors.mpr ⟨hp,hpd,hd.ne'⟩
  let g (q : ℕ) := q ^ (m/(q-1))
  have hp' : AtLeast p ((m/(p-1):ℕ):ℤ) (g p : ℚ) := by
    intro _
    rw [padicValRat.of_nat, show g p = p^(m/(p-1)) from rfl, padicValNat.prime_pow]
  rw [rowClearMul, Nat.cast_mul, Nat.cast_pow]
  refine (hv.pow m).mul ?_
  change AtLeast p _ ((∏ q ∈ d.primeFactors, g q : ℕ) : ℚ)
  rw [← Finset.mul_prod_erase _ g hmem, Nat.cast_mul]
  simpa using hp'.mul (AtLeast.nat p (∏ q ∈ d.primeFactors.erase p, g q))

private lemma fraction_order (p d : ℕ) (hp : p.Prime) (hd : 0 < d) (m : ℤ) :
    AtLeast p (-(d.factorization p:ℤ)) ((m:ℚ)/(d:ℚ)) := by
  have : Fact p.Prime := ⟨hp⟩
  intro h
  have hm : (m:ℚ) ≠ 0 := by intro he; simp [he] at h
  rw [padicValRat.div hm (by positivity),padicValRat.of_int,padicValRat.of_nat,
    Nat.factorization_def _ hp]
  omega

variable {A : Matrix (Fin I) (Fin M) ℤ}

theorem RootRows.denominator (r : RootRows n u D A) (hn : Even n) (hn0 : 0 < n)
    (hp : p.Prime) : DenominatorExpansion A r.den p D := by
  have : Fact p.Prime := ⟨hp⟩
  let v (i : Fin I) (t : Fin (D+1)) (j : Fin M) :=
    if p ∣ r.den i then (r.dir (r.den i) (r.coord j) : ℚ) *
      (basisE n (2*(r.step j).val)).coeff (2*t.rev.val)
    else (A i j:ℚ)
  let c (i : Fin I) (t : Fin (D+1)) :=
    if p ∣ r.den i then (rowClearMul (r.den i) (2*D):ℚ) *
      (((r.num i:ℚ)/(r.den i:ℚ))^2)^t.rev.val
    else if t = 0 then (1:ℚ) else 0
  refine ⟨v,c,?_,?_,?_⟩
  · intro i j
    by_cases h : p ∣ r.den i
    · simp only [v,c,ite_eq_left h]
      rw [r.entry i j, eval_basisE_squares hn0 (Nat.le_of_lt_succ (r.step j).isLt),
        Finset.mul_sum]
      exact Fintype.sum_equiv (Fin.revPerm (n:=D+1)) _ _ (by
        intro t
        simp [Fin.revPerm]
        ring)
    · simp [v,c,h]
  · intro i t j
    by_cases h : p ∣ r.den i
    · simp only [v,c,ite_eq_left h]
      have hval := (rowClear_order (r.pos i) hp h (2*D)).mul
        (((fraction_order p _ hp (r.pos i) (r.num i)).pow 2).pow t.rev.val)
      refine (hval.mul ((AtLeast.int _ _).mul
        (coeffFloor_basisE hn hn0 hp (2*(r.step j).val) (2*t.rev.val)))).mono ?_
      have hc : (basisCost n (2*(r.step j).val) p:ℤ) ≤ ((2*D/(p-1):ℕ):ℤ) := by
        exact_mod_cast (basisCost_le hp).trans
          (Nat.div_le_div_right (Nat.mul_le_mul_left 2 (Nat.le_of_lt_succ (r.step j).isLt)))
      have ht : (t.rev.val:ℤ) + (t.val:ℤ) = D := by
        exact_mod_cast (show t.rev.val + t.val = D from by simp [Fin.rev]; omega)
      push_cast at hc ⊢
      nlinarith only [hc,congrArg (fun z : ℤ => z * (r.den i).factorization p) ht]
    · simp only [v,c,ite_eq_right h,Nat.factorization_eq_zero_of_not_dvd h,Nat.cast_zero,zero_mul]
      split_ifs
      · rw [one_mul]; exact AtLeast.int _ _
      · rw [zero_mul]; exact AtLeast.zero _ _
  · intro i j hi hij
    funext t k
    simp [v,← hij,hi]

end OddZetaCount.FixedSpan
end

/-!
# Auxiliary primes and paired square residues

The label for x modulo p is chosen between 0 and p/2. The shifts
x²−r² have valuation at least one even when x has denominator >1.
-/

noncomputable section
set_option autoImplicit false
namespace OddZetaCount.FixedSpan
open Finset Matrix

variable {I M n u D p : ℕ}

private lemma square_label {d : ℕ} (hp : p.Prime) (hd : 0 < d) (hdp : d < p) (m : ℤ) :
    ∃ r : Fin (p/2 + 1), AtLeast p 1 (((m:ℚ)/d)^2 - (r.val:ℚ)^2) := by
  have : Fact p.Prime := ⟨hp⟩
  let z := (m : ZMod p)/(d : ZMod p)
  have hdp' : (d : ZMod p) ≠ 0 := by
    intro he
    have hz := congrArg ZMod.val he
    rw [ZMod.val_natCast_of_lt hdp, ZMod.val_zero] at hz
    omega
  have hrep : ∃ r : Fin (p/2+1), (r.val : ZMod p)^2 = z^2 := by
    by_cases h : z.val ≤ p/2
    · exact ⟨⟨z.val,by omega⟩, by simp⟩
    · have hlt := ZMod.val_lt z
      refine ⟨⟨p-z.val,by omega⟩, ?_⟩
      change ((p-z.val:ℕ) : ZMod p)^2 = z^2
      rw [Nat.cast_sub hlt.le,ZMod.natCast_self,ZMod.natCast_zmod_val,zero_sub,neg_sq]
  obtain ⟨r,hr⟩ := hrep
  refine ⟨r, ?_⟩
  let a := m^2 - d^2*(r.val:ℤ)^2
  have ha : (p:ℤ) ∣ a := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    unfold a
    push_cast
    rw [hr]
    unfold z
    field_simp
    ring
  have hav : AtLeast p 1 (a:ℚ) := by
    obtain ⟨q,hq⟩ := ha
    rw [hq,Int.cast_mul,Int.cast_natCast]
    have h1 : AtLeast p 1 (p:ℚ) := fun _ => (padicValRat.self hp.one_lt).ge
    simpa using h1.mul (AtLeast.int _ q)
  have he : ((m:ℚ)/d)^2 - (r.val:ℚ)^2 = (a:ℚ)/(d:ℚ)^2 := by
    unfold a
    push_cast
    field_simp
  rw [he]
  intro hne
  have ha' : (a:ℚ) ≠ 0 := fun hf => hne (by simp [hf])
  rw [padicValRat.div ha' (by positivity),padicValRat.pow,padicValRat.of_nat,
    padicValNat.eq_zero_of_not_dvd (fun h => (not_le.mpr hdp) (Nat.le_of_dvd hd h))]
  simpa using hav ha'

variable {A : Matrix (Fin I) (Fin M) ℤ}

theorem RootRows.auxiliary (r : RootRows n u D A) (hn : Even n) (hn0 : 0 < n)
    (hp : p.Prime) (hnp : n < p) (hd : ∀ i, r.den i ≤ n) :
    AuxiliaryExpansion A u p D := by
  have : Fact p.Prime := ⟨hp⟩
  have hne : p ≠ 2 := by obtain ⟨k,hk⟩ := hn; omega
  choose a ha using (fun i => square_label hp (r.pos i) ((hd i).trans_lt hnp) (r.num i))
  let x (i : Fin I) := (r.num i:ℚ) / (r.den i:ℚ)
  let N := u * (p/2 + 1)
  let e : Fin u × Fin (p/2+1) ≃ Fin N := finProdFinEquiv
  let tag (i : Fin I) (b : Fin u) := e (b, a i)
  let v (t : Fin N) (k : Fin (D+1)) (j : Fin M) :=
    if (e.symm t).1 = r.coord j then
      shiftedSquareCoeff n (r.step j).val D (e.symm t).2.val k.val else 0
  let c (i : Fin I) (t : Fin u × Fin (D+1)) :=
    (rowClearMul (r.den i) (2*D) : ℚ) * (r.dir (r.den i) t.1 : ℚ) *
      (x i ^ 2 - ((a i).val:ℚ)^2)^t.2.val
  have hslots : 2*N ≤ u*(p+1) := by
    have hodd := hp.odd_of_ne_two hne
    have heq : 2*(p/2+1) = p+1 := by obtain ⟨t,ht⟩ := hodd; omega
    unfold N
    rw [mul_left_comm,heq]
  refine ⟨N,hslots,tag,v,c,?_,?_⟩
  · intro i j
    rw [r.entry i j, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single (r.coord j)]
    · rw [eval_basisE_shifted hn0 (Nat.le_of_lt_succ (r.step j).isLt) _ (a i).val,
        Finset.mul_sum]
      refine sum_congr rfl fun k _ => ?_
      simp only [v,c,tag,x,e.symm_apply_apply,ite_true]
      ring
    · intro b _ hb
      simp [v,tag,hb]
    · simp
  · intro i t j
    have hc : AtLeast p (t.2.val:ℤ) (c i t) := by
      have h := ((AtLeast.nat p (rowClearMul (r.den i) (2*D))).mul
        (AtLeast.int p (r.dir (r.den i) t.1))).mul ((ha i).pow t.2.val)
      simpa [x,c] using h
    have hv : AtLeast p 0 (v (tag i t.1) t.2 j) := by
      unfold v
      split_ifs
      · exact shiftedSquareCoeff_order hn hn0 hp hnp _ _ _ _
      · exact AtLeast.zero _ _
    simpa using hc.mul hv

end OddZetaCount.FixedSpan
