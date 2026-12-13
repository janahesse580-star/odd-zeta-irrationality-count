import OddZetaCount.RootLattice
import OddZetaCount.HeightLog

/-!
# Uniform real height of a cleared full-grid equation

The free splitting point P can be held fixed while the cutoff grows.
For each denominator the cost of its small prime factors is at most P;
the remaining prime factors cost at most log(B)/P.
-/

noncomputable section
set_option autoImplicit false
namespace OddZetaCount.FixedSpan
open Matrix Finset Real Filter

variable {B P d n D τ u : ℕ}

def clearingRate (B P : ℕ) : ℝ := log B + P + log B / P

lemma log_rowClearMul_le (hd : 0 < d) (hdB : d ≤ B) (hP : 0 < P) (m : ℕ) :
    log (rowClearMul d m : ℝ) ≤ m * clearingRate B P := by
  have hB := hd.trans_le hdB
  have hd' : 0 < (d:ℝ) := by positivity
  have hP' : 0 < (P:ℝ) := by positivity
  have hlog : log d ≤ log B := Real.log_le_log hd' (by exact_mod_cast hdB)
  have hqprod : (∑ q ∈ d.primeFactors, log (q:ℝ)) ≤ log B := by
    rw [← Real.log_prod (fun q hq => by
      exact_mod_cast (Nat.prime_of_mem_primeFactors hq).ne_zero), ← Nat.cast_prod]
    have hle := Nat.le_of_dvd hd (Nat.prod_primeFactors_dvd d)
    have hne : 0 < (∏ q ∈ d.primeFactors, q) :=
      prod_pos (fun q hq => (Nat.prime_of_mem_primeFactors hq).pos)
    exact (Real.log_le_log (by exact_mod_cast hne) (by exact_mod_cast hle)).trans hlog
  have hnum : (∑ q ∈ d.primeFactors, if q ≤ P then (1:ℝ) else 0) ≤ P := by
    rw [sum_boole]
    have hsub : (d.primeFactors.filter (fun q => q ≤ P)) ⊆ Icc 1 P := by
      intro q hq
      exact mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors (mem_filter.mp hq).1).one_le,
        (mem_filter.mp hq).2⟩
    have h := card_le_card hsub
    rw [Nat.card_Icc] at h
    exact_mod_cast (show (d.primeFactors.filter (fun q => q ≤ P)).card ≤ P by omega)
  have hstep (q : ℕ) (hq : q ∈ d.primeFactors) :
      ((m/(q-1):ℕ):ℝ) * log q ≤ m * ((if q ≤ P then (1:ℝ) else 0) + log q/P) := by
    have hp := Nat.prime_of_mem_primeFactors hq
    have hq2 := hp.two_le
    have hlogq : 0 ≤ log (q:ℝ) := Real.log_nonneg (by exact_mod_cast hp.one_le)
    have hdiv : ((m/(q-1):ℕ):ℝ)*(q-1:ℕ) ≤ m := by exact_mod_cast Nat.div_mul_le_self m (q-1)
    split_ifs with hc
    · have hle : log q ≤ ((q-1:ℕ):ℝ) := by
        rw [Nat.cast_sub hp.one_le, Nat.cast_one]
        exact Real.log_le_sub_one_of_pos (by positivity)
      exact (mul_le_mul_of_nonneg_left hle (by positivity)).trans
        (hdiv.trans (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity))))
    · have hle : ((m/(q-1):ℕ):ℝ)*P ≤ m :=
        (mul_le_mul_of_nonneg_left (by exact_mod_cast (show P ≤ q-1 by omega))
          (Nat.cast_nonneg _)).trans hdiv
      rw [zero_add,← mul_div_assoc,le_div_iff₀ hP',mul_right_comm]
      exact mul_le_mul_of_nonneg_right hle hlogq
  rw [rowClearMul,Nat.cast_mul,Nat.cast_pow,Nat.cast_prod,
    Real.log_mul (by positivity) (prod_ne_zero_iff.mpr (fun q hq => by
      exact_mod_cast pow_ne_zero _ (Nat.prime_of_mem_primeFactors hq).ne_zero)),
    Real.log_pow, Real.log_prod (fun q hq => by
      exact_mod_cast pow_ne_zero _ (Nat.prime_of_mem_primeFactors hq).ne_zero)]
  simp only [Nat.cast_pow, Real.log_pow]
  refine (add_le_add (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg m))
    (sum_le_sum hstep)).trans ?_
  rw [← Finset.mul_sum,sum_add_distrib,← Finset.sum_div,← mul_add]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg m)
  unfold clearingRate
  rw [add_assoc]
  exact add_le_add le_rfl (add_le_add hnum (div_le_div_of_nonneg_right hqprod hP'.le))

lemma rowClearMul_le (hd : 0 < d) (hdB : d ≤ B) (hP : 0 < P) (m : ℕ) :
    (rowClearMul d m : ℝ) ≤ exp (m * clearingRate B P) := by
  exact (Real.log_le_iff_le_exp (by exact_mod_cast rowClearMul_pos hd m)).mp
    (log_rowClearMul_le hd hdB hP m)

def blockRate (τ : ℕ) : ℝ := |growthRateI τ| + 1

lemma eventually_blockRate (hτ : 0 < τ) :
    ∀ᶠ n : ℕ in atTop, log (envelopeK n ((τ:ℝ) * n)) ≤ blockRate τ * n := by
  have h := log_envelopeK_div_tendsto (show (0:ℝ) < τ by positivity)
  have hlt : growthRateI τ < blockRate τ := by
    unfold blockRate
    linarith [le_abs_self (growthRateI (τ:ℝ))]
  filter_upwards [h.eventually (gt_mem_nhds hlt), eventually_gt_atTop 0] with n hn hn0
  exact (div_le_iff₀ (by positivity : 0 < (n:ℝ))).mp (le_of_lt hn)

def rootRate (B P n D τ : ℕ) : ℝ :=
  (2*D:ℝ)*clearingRate B P + (2*D+n)*blockRate τ + 3*n


variable {S : Finset ℕ} {e : Fin (u*(D+1)) ≃ Fin u × Fin (D+1)} {V : ℕ → Fin u → ℤ}

private lemma block_envelope {j : ℕ} (hn : 0 < n) (hτ : 0 < τ) (hj : j ≤ 2*D)
    (he : log (envelopeK n ((τ:ℝ) * n)) ≤ blockRate τ * n)
    {x : ℚ} (hx : 0 < x ∧ x ≤ ((τ*n:ℕ):ℚ) + n/2) :
    |(((basisE n j).eval x : ℚ) : ℝ)| ≤
      2 * exp ((2*D + n : ℝ) * blockRate τ) := by
  have ht : (n:ℝ) ≤ (τ:ℝ)*n :=
    le_mul_of_one_le_left (by positivity) (by exact_mod_cast hτ)
  have hx' : |(x:ℝ)| ≤ (τ:ℝ)*n + n/2 := by
    rw [abs_of_pos (by exact_mod_cast hx.1)]
    have h : (x:ℝ) ≤ ((((τ*n:ℕ):ℚ) + n/2 : ℚ) : ℝ) := Rat.cast_le.mpr hx.2
    push_cast at h
    exact h
  have h := abs_basisE_le_two_envelopeK_pow (j := j) hn ht hx'
  have hcast : ((basisE n j).map (algebraMap ℚ ℝ)).eval (x:ℝ) =
      (((basisE n j).eval x : ℚ) : ℝ) := by
    simpa only [eq_ratCast] using Polynomial.eval_map_apply (p := basisE n j) (algebraMap ℚ ℝ) x
  rw [hcast] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  have hk : 0 < envelopeK n ((τ:ℝ)*n) := envelopeK_pos _ (by positivity)
  rw [← Real.log_le_iff_le_exp (pow_pos hk _), Real.log_pow]
  refine (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (j/n+1))).trans ?_
  have hdiv : (j/n+1)*n ≤ 2*D+n := by
    rw [add_mul,one_mul]
    exact Nat.add_le_add_right ((Nat.div_mul_le_self _ _).trans hj) _
  have hdiv' : ((j/n+1:ℕ):ℝ)*n ≤ 2*D+n := by exact_mod_cast hdiv
  rw [mul_comm (blockRate τ), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hdiv' (by unfold blockRate; positivity)

theorem IndependentRoots.rowBound (r : IndependentRoots S n (τ*n) e V)
    (hn : 0 < n) (hτ : 0 < τ) (hP : 0 < P) (hB : ∀ b ∈ S, b ≤ B)
    (he : log (envelopeK n ((τ:ℝ)*n)) ≤ blockRate τ * n)
    (hv : ∀ b ∈ S, ∀ k, |(rootDirection S V b k:ℝ)| ≤ n)
    (hm : u*(D+1) ≤ n^2) (i : Fin r.I) :
    √(∑ j, (r.A i j:ℝ)^2) ≤ exp (rootRate B P n D τ) := by
  let C := exp ((2*D:ℝ)*clearingRate B P)
  let K := exp ((2*D+n:ℝ)*blockRate τ)
  have hC : 0 < C := exp_pos _
  have hK : 0 < K := exp_pos _
  have hrow (j : Fin (u*(D+1))) : |(r.A i j:ℝ)| ≤ C * n * (2*K) := by
    let x := (r.rows.num i:ℚ) / r.rows.den i
    have ha := congrArg (fun z : ℚ => (z:ℝ)) (r.rows.entry i j)
    change ((r.A i j:ℚ):ℝ) =
      (((rowClearMul (r.rows.den i) (2*D):ℚ) * (r.rows.dir (r.rows.den i) (r.rows.coord j):ℚ) *
        (basisE n (2*(r.rows.step j).val)).eval x : ℚ):ℝ) at ha
    rw [Rat.cast_intCast,Rat.cast_mul,Rat.cast_mul,Rat.cast_natCast,Rat.cast_intCast] at ha
    rw [ha, abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg _), r.direction]
    have hc : (rowClearMul (r.rows.den i) (2*D):ℝ) ≤ C := by
      simpa [C] using rowClearMul_le (r.rows.pos i) (hB _ (r.inS i)) hP (2*D)
    have hj := Nat.mul_le_mul_left 2 (Nat.le_of_lt_succ (r.rows.step j).isLt)
    exact mul_le_mul
      (mul_le_mul hc (hv _ (r.inS i) _) (abs_nonneg _) hC.le)
      (block_envelope hn hτ hj he (r.node i)) (abs_nonneg _) (by positivity)
  have hsq : (∑ j, (r.A i j:ℝ)^2) ≤ ((n:ℝ) * (C * n * (2*K)))^2 := by
    calc
      _ ≤ ∑ _j : Fin (u*(D+1)), (C * n * (2*K))^2 :=
        sum_le_sum fun j _ => by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hrow j) 2
      _ = ((u*(D+1):ℕ):ℝ) * (C * n * (2*K))^2 := by simp
      _ ≤ _ := by
        rw [mul_pow (n:ℝ)]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hm) (sq_nonneg _)
  refine (Real.sqrt_le_iff.mpr ⟨(exp_pos _).le, hsq.trans ?_⟩)
  apply pow_le_pow_left₀ (by positivity)
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h1 : (n:ℝ) ≤ exp n := by linarith [Real.add_one_le_exp (n:ℝ)]
  have h2 : (2:ℝ) ≤ exp n := by linarith [Real.add_one_le_exp (n:ℝ)]
  unfold rootRate
  rw [Real.exp_add, Real.exp_add,show (3:ℝ)*n = n+n+(n:ℝ) by ring,Real.exp_add,Real.exp_add]
  change _ ≤ C * K * ((exp n * exp n) * exp n)
  calc
    _ ≤ exp n * (C * exp n * (exp n * K)) := by gcongr
    _ = _ := by ring

theorem sum_rootCount {I : ℕ} {d : Fin I → ℕ} (hd : ∀ i, d i ∈ S) :
    ∑ b ∈ S, rootCount d b = I := by
  simpa [rootCount,hd] using
    Finset.sum_card_fiberwise_eq_card_filter (univ : Finset (Fin I)) S d

theorem rootCount_total_le {I : ℕ} {d : Fin I → ℕ} (hd : ∀ i, d i ∈ S)
    {T : ℕ} (hc : ∀ b ∈ S, rootCount d b ≤ T * b.totient) :
    I ≤ T * ∑ b ∈ S, b.totient := by
  have h := sum_le_sum hc
  rwa [sum_rootCount hd, ← Finset.mul_sum] at h

/-- Finite kernel with height given by the two prime ranges. Every row
satisfies all the half-window equations in the original coordinates. -/
theorem exists_actual_kernel (hS : ∀ b ∈ S, 2 ≤ b ∧ b ≤ B)
    (hclosed : ∀ b ∈ S, ∀ d, 2 ≤ d → d ∣ b → d ∈ S)
    (hn : Even n) (hn0 : 0 < n) (hτ : 0 < τ) (hP : 0 < P) (hBn : B ≤ n)
    (hu : 0 < u) (hF : (τ*n+n/2)*(∑ b ∈ S,b.totient) < u*(D+1))
    (hm : u*(D+1) ≤ n^2)
    (e : Fin (u*(D+1)) ≃ Fin u × Fin (D+1)) (V : ℕ → Fin u → ℤ)
    (he : log (envelopeK n ((τ:ℝ)*n)) ≤ blockRate τ * n)
    (hv : ∀ b ∈ S, ∀ k, |(rootDirection S V b k:ℝ)| ≤ n) :
    ∃ (I : ℕ) (d : Fin I → ℕ) (K : Matrix (Fin (u*(D+1)-I)) (Fin (u*(D+1))) ℤ),
      (∀ i, d i ∈ S) ∧ (∀ b ∈ S, rootCount d b ≤ (τ*n+n/2)*b.totient) ∧
      Function.Injective Kᵀ.mulVec ∧
      (∀ i, halfRoots S (rootPolynomial n e V (K i)) n (τ*n)) ∧
      let b := K.map (Int.castRingHom ℝ)
      (b*bᵀ).det ≠ 0 ∧ √((b*bᵀ).det) ≤
        exp (I*rootRate B P n D τ - denDeduction S d - primeDeduction I u B n) := by
  obtain ⟨r⟩ := independentRoots_nonempty e V (fun b hb => (hS b hb).1) hclosed hn (τ*n)
  have hden (b : ℕ) (hb : b ∈ S) : 0 < b ∧ b ≤ n :=
    ⟨lt_of_lt_of_le (by decide : 0 < 2) (hS b hb).1,(hS b hb).2.trans hBn⟩
  have hIM := lt_of_le_of_lt (rootCount_total_le r.inS r.count) hF
  obtain ⟨k,hk⟩ := exists_kernelRows_log r.rows.den hden r.inS hIM hu r.A r.rank
    (fun _ hp => r.rows.denominator hn hn0 hp)
    (fun _ hp => r.rows.auxiliary hn hn0 (heightPrimes_prime hp) (mem_filter.mp hp).2
      (fun i => (hden _ (r.inS i)).2))
    (rootRate B P n D τ) (r.rowBound hn0 hτ hP (fun b hb => (hS b hb).2) he hv hm)
  refine ⟨r.I,r.rows.den,k.K,r.inS,r.count,k.inj,?_,k.gram,hk⟩
  intro i
  apply r.solutions
  funext j
  exact congrFun (congrFun k.kills j) i

end OddZetaCount.FixedSpan
