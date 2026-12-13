import OddZetaCount.WindowScales
import OddZetaCount.ChebChange

/-!
# Direct reduction of the two sliding-window prefixes

The elementary identities behind the change of basis are
(x+b_k) - (x-q_j) = b_k+q_j   and   (x+b_j)+(-x+b_k) = b_j+b_k.
In the first identity j ≤ k, so both right sides are at least one.
In particular collisions of old poles with later numerator nodes
cannot cause any blowup or invalidate a division.
-/

noncomputable section
set_option autoImplicit false
namespace OddZetaCount.FixedSpan
open Finset Matrix

def plainDen (n s m : ℕ) (x : ℝ) : ℝ :=
  ∏ l ∈ range m, (x + positivePole n s l)

def realWindow (n s j : ℕ) (x : ℝ) : ℝ :=
  (∏ l ∈ range j, (x - prefixNode n s l)) / plainDen n s (j+1) x

/-- The coefficient of window l in P_j(x)/L_(j+k+1)(x). -/
def prefixExpansion (n s : ℕ) : ℕ → ℕ → ℕ → ℝ
  | 0, j, l => if l = j then 1 else 0
  | k+1, j, l => (prefixExpansion n s k j l - prefixExpansion n s k (j+1) l) /
      (positivePole n s (j+(k+1)) + prefixNode n s j)

theorem prefixExpansion_upper (n s k j l : ℕ) (h : j+k < l) :
    prefixExpansion n s k j l = 0 := by
  induction k generalizing j with
  | zero => rw [prefixExpansion, ite_eq_right (by omega)]
  | succ k ih =>
    rw [prefixExpansion, ih j (by omega), ih (j+1) (by omega), sub_zero, zero_div]

theorem prefixExpansion_bound (n s k j l : ℕ) :
    |prefixExpansion n s k j l| ≤ 2^k := by
  induction k generalizing j with
  | zero =>
    rw [prefixExpansion, pow_zero]
    split <;> norm_num
  | succ k ih =>
    have hd : 1 ≤ positivePole n s (j+(k+1)) + prefixNode n s j :=
      positivePole_sep n s (by omega)
    rw [prefixExpansion, abs_div, abs_of_pos (zero_lt_one.trans_le hd)]
    refine (div_le_self (abs_nonneg _) hd).trans ((abs_sub _ _).trans ?_)
    rw [pow_succ, mul_two]
    exact add_le_add (ih j) (ih (j+1))

theorem prefixExpansion_diag (n s k j : ℕ) :
    prefixExpansion n s k j (j+k) =
      (-1)^k / ∏ l ∈ range k, (positivePole n s (j+k) + prefixNode n s (j+l)) := by
  induction k generalizing j with
  | zero => simp [prefixExpansion]
  | succ k ih =>
    rw [prefixExpansion, prefixExpansion_upper _ _ _ _ _ (by omega), prod_range_succ',
      show j+(k+1) = j+1+k by omega, ih (j+1)]
    have e :
        (∏ l ∈ range k, (positivePole n s (j+1+k) + prefixNode n s (j+(l+1)))) =
        ∏ l ∈ range k, (positivePole n s (j+1+k) + prefixNode n s (j+1+l)) := by
      refine prod_congr rfl fun l _ => ?_
      rw [show j+(l+1) = j+1+l by omega]
    rw [e, Nat.add_zero]
    rw [zero_sub, ← neg_div, div_div, pow_succ]
    ring

lemma plainDen_ne (n s m : ℕ) (x : ℝ)
    (hx : ∀ l < m, x + positivePole n s l ≠ 0) :
    plainDen n s m x ≠ 0 :=
  prod_ne_zero_iff.mpr fun l hl => hx l (mem_range.mp hl)

lemma plainDen_succ (n s m : ℕ) (x : ℝ) :
    plainDen n s (m+1) x = plainDen n s m x * (x + positivePole n s m) :=
  prod_range_succ _ _

theorem prefixExpansion_sum (n s k j p : ℕ) (h : j+k < p) (x : ℝ)
    (hx : ∀ l < p, x + positivePole n s l ≠ 0) :
    (∑ l ∈ range p, prefixExpansion n s k j l * realWindow n s l x) =
    (∏ l ∈ range j, (x - prefixNode n s l)) / plainDen n s (j+k+1) x := by
  induction k generalizing j with
  | zero =>
    rw [sum_eq_single_of_mem j (mem_range.mpr (by omega))]
    · simp [prefixExpansion, realWindow]
    · intro l _ hl
      simp [prefixExpansion, hl]
  | succ k ih =>
    simp only [prefixExpansion, div_mul_eq_mul_div, sub_mul, ← sum_div, sum_sub_distrib]
    rw [ih j (by omega), ih (j+1) (by omega), prod_range_succ,
      show j+1+k = j+k+1 by omega, show j+(k+1) = j+k+1 by omega,
      plainDen_succ n s (j+k+1)]
    have hd := plainDen_ne n s (j+k+1) x (fun l hl => hx l (by omega))
    have hd' := hx (j+k+1) (by omega)
    have hsep := (zero_lt_one.trans_le (positivePole_sep n s
      (show j ≤ j+k+1 by omega))).ne'
    field_simp
    ring

/-- Coefficients of the positive-side windows in
1/(L_j(x)L_k(-x)). Negative-side coefficients are obtained by interchanging
the two indices. -/
def pairSplit (n s : ℕ) : ℕ → ℕ → ℕ → ℝ
  | 0, _, _ => 0
  | j+1, 0, l => prefixExpansion n s j 0 l
  | j+1, k+1, l => (pairSplit n s j (k+1) l + pairSplit n s (j+1) k l) /
      (positivePole n s j + positivePole n s k)
termination_by j k _ => j+k

theorem pairSplit_upper (n s j k l : ℕ) (h : j ≤ l) :
    pairSplit n s j k l = 0 := by
  induction j generalizing k with
  | zero => rw [pairSplit]
  | succ j ih =>
    induction k with
    | zero => rw [pairSplit]; exact prefixExpansion_upper _ _ _ _ _ (by omega)
    | succ k hk =>
      rw [pairSplit, ih _ (by omega), hk, add_zero, zero_div]

theorem pairSplit_bound (n s j k l : ℕ) :
    |pairSplit n s j k l| ≤ 2^(j+k) := by
  induction j generalizing k with
  | zero => rw [pairSplit, abs_zero]; positivity
  | succ j ih =>
    induction k with
    | zero =>
      rw [pairSplit, Nat.add_zero]
      exact (prefixExpansion_bound n s j 0 l).trans (pow_le_pow_right₀ (by norm_num) (by omega))
    | succ k hk =>
      have hd := positivePole_add n s j k
      rw [pairSplit, abs_div, abs_of_pos (zero_lt_one.trans_le hd)]
      refine (div_le_self (abs_nonneg _) hd).trans ((abs_add_le _ _).trans ?_)
      rw [show j+1+(k+1) = j+1+k+1 by omega, pow_succ, mul_two]
      exact add_le_add (by simpa only [show j+(k+1) = j+1+k by omega] using ih (k+1)) hk

theorem pairSplit_diag (n s i k : ℕ) :
    pairSplit n s (i+1) k i =
      (-1)^i / ((∏ l ∈ range i, (positivePole n s i + prefixNode n s l)) *
        ∏ l ∈ range k, (positivePole n s i + positivePole n s l)) := by
  induction k with
  | zero =>
    rw [pairSplit]
    simpa using prefixExpansion_diag n s i 0
  | succ k ih =>
    rw [pairSplit, pairSplit_upper _ _ _ _ _ le_rfl, zero_add, ih, prod_range_succ,
      div_div, mul_assoc]

private lemma pairSplit_identity (n s j k p : ℕ) (hj : j ≤ p) (hk : k ≤ p) (h : 0 < j+k)
    (x : ℝ) (hx : ∀ l < p, x + positivePole n s l ≠ 0)
    (hy : ∀ l < p, -x + positivePole n s l ≠ 0) :
    (∑ l ∈ range p, pairSplit n s j k l * realWindow n s l x) +
    (∑ l ∈ range p, pairSplit n s k j l * realWindow n s l (-x)) =
      1 / (plainDen n s j x * plainDen n s k (-x)) := by
  induction j generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ k =>
      simp only [pairSplit, zero_mul, sum_const_zero, zero_add]
      rw [prefixExpansion_sum n s k 0 p (by omega) _ hy]
      simp [plainDen]
  | succ j ih =>
    induction k with
    | zero =>
      simp only [pairSplit, zero_mul, sum_const_zero, add_zero]
      rw [prefixExpansion_sum n s j 0 p (by omega) _ hx]
      simp [plainDen]
    | succ k ik =>
      have hi := ih (k+1) (by omega) hk (by omega)
      have hi' := ik (by omega) (by omega)
      have hd := (zero_lt_one.trans_le (positivePole_add n s j k)).ne'
      have hu := plainDen_ne n s j x (fun l hl => hx l (by omega))
      have hv := plainDen_ne n s k (-x) (fun l hl => hy l (by omega))
      have hu' := hx j (by omega)
      have hv' := hy k (by omega)
      simp only [pairSplit, div_mul_eq_mul_div, add_mul, ← sum_div, sum_add_distrib]
      rw [add_comm (positivePole n s k) (positivePole n s j), ← add_div,
        show ∀ a b c d : ℝ, (a+b)+(c+d) = (a+d)+(b+c) by intros; ring, hi, hi',
        plainDen_succ n s j, plainDen_succ n s k]
      field_simp
      ring

theorem pairSplit_sum (n s i p : ℕ) (hi : i < p)
    (x : ℝ) (hx : ∀ l < p, positivePole n s l < x) :
    (∑ l ∈ range p, pairSplit n s (i+1) (i+1) l *
      (realWindow n s l x + realWindow n s l (-x))) =
      1 / ∏ l ∈ range (i+1), (positivePole n s l ^ 2 - x ^ 2) := by
  have hp : ∀ l < p, x + positivePole n s l ≠ 0 := by
    intro l hl
    linarith [hx l hl, positivePole_pos n s l]
  have hn : ∀ l < p, -x + positivePole n s l ≠ 0 := by
    intro l hl
    linarith [hx l hl]
  simp only [mul_add, sum_add_distrib]
  rw [pairSplit_identity n s _ _ _ hi hi (by omega) x hp hn]
  unfold plainDen
  rw [← prod_mul_distrib]
  congr 1
  exact prod_congr rfl (fun l _ => by ring)

def pairScale (n s i : ℕ) : ℝ :=
  (∏ l ∈ range i, (positivePole n s i + prefixNode n s l)) *
    ∏ l ∈ range (i+1), (positivePole n s i + positivePole n s l)

lemma pairScale_pos (n s i : ℕ) : 0 < pairScale n s i := by
  refine mul_pos (prod_pos ?_) (prod_pos ?_)
  · intro l hl
    exact zero_lt_one.trans_le (positivePole_sep n s (mem_range.mp hl).le)
  · intro l _
    exact zero_lt_one.trans_le (positivePole_add n s i l)

lemma windowD_pairScale (n s : ℕ) (τ C : ℝ) (i : ℕ) :
    windowD n s τ C i = C / n * pairScale n s i / (τ+1/2)^(2*(i+1)) := by
  unfold windowD pairScale
  rw [mul_assoc]

def pairChange (n s p : ℕ) : Matrix (Fin p) (Fin p) ℝ :=
  fun i j => (-1)^i.val * pairScale n s i * pairSplit n s (i.val+1) (i.val+1) j

theorem pairChange_lower (n s p : ℕ) : (pairChange n s p).IsLowerTriangular := by
  intro i j h
  unfold pairChange
  rw [pairSplit_upper _ _ _ _ _ (show i.val+1 ≤ j.val from h), mul_zero]

theorem pairChange_diag (n s p : ℕ) (i : Fin p) : pairChange n s p i i = 1 := by
  unfold pairChange
  rw [pairSplit_diag]
  change (-1:ℝ)^i.val * pairScale n s i * ((-1)^i.val / pairScale n s i) = 1
  rw [← mul_div_assoc, mul_right_comm, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_mul,
    div_self (pairScale_pos _ _ _).ne']

theorem pairChange_det (n s p : ℕ) : (pairChange n s p).det = 1 := by
  rw [det_of_isLowerTriangular _ (pairChange_lower n s p)]
  exact prod_eq_one fun i _ => pairChange_diag _ _ _ i

private lemma squarePrefix_factors (n s i : ℕ) (τ x : ℝ)
    (hτ : 0 < τ+1/2) (hx : 0 < x) :
    squarePrefix (windowA n s τ) (i+1) (((τ+1/2)/x)^2) =
      (-1)^(i+1) * (τ+1/2)^(2*(i+1)) /
        ∏ l ∈ range (i+1), (positivePole n s l ^ 2 - x ^ 2) := by
  have he (w : ℝ) :
      ((τ+1/2)/x)^2 / (1 - (w/(τ+1/2))^2 * ((τ+1/2)/x)^2) =
        (-1)*(τ+1/2)^2/(w^2-x^2) := by
    have hu : 1 - (w/(τ+1/2))^2 * ((τ+1/2)/x)^2 = (w^2-x^2) * (-(x^2)⁻¹) := by
      generalize τ+1/2 = T at *
      field_simp
      ring
    have hv : ((τ+1/2)/x)^2 = ((-1)*(τ+1/2)^2) * (-(x^2)⁻¹) := by
      field_simp
    rw [hu, hv, mul_div_mul_right _ _ (neg_ne_zero.mpr (by positivity))]
  unfold squarePrefix windowA
  simp_rw [he]
  rw [prod_div_distrib, prod_const, card_range, mul_pow, pow_mul]

theorem pairChange_row (n s p : ℕ) (τ C x : ℝ) (i : Fin p)
    (hτ : 0 < τ+1/2) (hx : ∀ l < p, positivePole n s l < x) :
    (∑ j : Fin p, pairChange n s p i j *
       (C / n * (realWindow n s j x + realWindow n s j (-x)))) =
    -(windowD n s τ C i *
      squarePrefix (windowA n s τ) (i.val+1) (((τ+1/2)/x)^2)) := by
  have hp := (positivePole_pos n s i).trans (hx _ i.isLt)
  have hr := pairSplit_sum n s i p i.isLt x hx
  rw [← Fin.sum_univ_eq_sum_range] at hr
  have hs :
      (∑ j : Fin p, pairChange n s p i j *
          (C / n * (realWindow n s j x + realWindow n s j (-x)))) =
      ((-1)^i.val * pairScale n s i * (C / n)) *
        (∑ j : Fin p, pairSplit n s (i.val+1) (i.val+1) j *
          (realWindow n s j x + realWindow n s j (-x))) := by
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    unfold pairChange
    ring
  rw [hs, hr, windowD_pairScale, squarePrefix_factors n s _ τ x hτ hp]
  have hne : (τ+1/2)^(2*(i.val+1)) ≠ 0 := by positivity
  have hcancel (a b c d : ℝ) (hd : d ≠ 0) : (a/d)*(b*d/c) = a*b/c := by
    rw [← mul_div_assoc, mul_comm b d, ← mul_assoc, div_mul_cancel₀ _ hd]
  rw [hcancel _ _ _ _ hne, pow_succ (-1:ℝ)]
  ring

def windowChange (n s p : ℕ) (τ C : ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  chebChange (windowA n s τ) (windowD n s τ C) p * pairChange n s p

lemma windowA_lt_one (n s : ℕ) {τ : ℝ} {i : ℕ}
    (h : positivePole n s i < τ+1/2) :
    0 < windowA n s τ i ∧ windowA n s τ i < 1 := by
  have hp := positivePole_pos n s i
  have hτ := hp.trans h
  have h0 := div_pos hp hτ
  exact ⟨pow_pos h0 _, pow_lt_one₀ h0.le ((div_lt_one hτ).mpr h) (by decide)⟩

theorem windowChange_det {n : ℕ} (hn : 0 < n) (s p : ℕ) {τ C : ℝ}
    (hτ : 0 < τ+1/2) (hC : 0 < C) (hp : ∀ i < p, positivePole n s i < τ+1/2) :
    (windowChange n s p τ C).det = 1 := by
  unfold windowChange
  rw [det_mul, pairChange_det, mul_one]
  exact chebChange_det _ _ _ (fun l hl => (windowA_lt_one _ _ (hp l hl)).2)
    (fun l _ => (windowD_pos hn s hτ hC l).ne')

theorem windowChange_row {n : ℕ} (hn : 0 < n) (s p : ℕ) {τ C x : ℝ}
    (hτ : 0 < τ+1/2) (hC : 0 < C) (hp : ∀ i < p, positivePole n s i < τ+1/2)
    (hx : τ+1/2 ≤ x) (i : Fin p) :
    |∑ j : Fin p, windowChange n s p τ C i j *
      (C / n * (realWindow n s j x + realWindow n s j (-x)))| ≤
      2 * windowD n s τ C i / chebDiag (windowA n s τ) i := by
  have hx' := hτ.trans_le hx
  have hy : ((τ+1/2)/x)^2 ≤ 1 := pow_le_one₀ (by positivity)
    ((div_le_one (hτ.trans_le hx)).mpr hx)
  have hD := windowD_pos hn s hτ hC
  have h := chebChange_row (windowA n s τ) (windowD n s τ C) i
    (fun l hl => windowA_lt_one _ _ (hp l (hl.trans_lt i.isLt)))
    (fun l _ => (hD l).ne') (sq_nonneg _) hy
  rw [abs_of_pos (hD i)] at h
  unfold windowChange
  simp only [Matrix.mul_apply, sum_mul, mul_assoc]
  rw [sum_comm]
  simp only [← mul_sum]
  have hxp : ∀ l < p, positivePole n s l < x := fun l hl => (hp l hl).trans_le hx
  simp only [pairChange_row n s p τ C x _ hτ hxp, mul_neg, sum_neg_distrib, abs_neg]
  exact h

lemma pairScale_le (n s p : ℕ) {τ : ℝ} (hτ : 1 ≤ τ+1/2)
    (hp : ∀ i < p, positivePole n s i < τ+1/2) (i : Fin p) :
    pairScale n s i ≤ ((2*(τ+1/2))^2)^p := by
  have h0 : 1 ≤ 2*(τ+1/2) := by linarith
  have h1 : ∀ j, prefixNode n s j ≤ 1/2 := by
    intro j
    unfold prefixNode
    exact sub_le_self _ (by positivity)
  have hi := hp _ i.isLt
  unfold pairScale
  calc
    _ ≤ (∏ _l ∈ range i.val, 2*(τ+1/2)) * ∏ _l ∈ range (i.val+1), 2*(τ+1/2) := by
      refine mul_le_mul ?_ ?_ (prod_nonneg fun l _ =>
        zero_le_one.trans (positivePole_add n s _ l)) (prod_nonneg fun _ _ => by linarith)
      · refine prod_le_prod₀ (fun l hl => zero_le_one.trans
          (positivePole_sep n s (mem_range.mp hl).le)) fun l _ => ?_
        linarith [h1 l]
      · refine prod_le_prod₀ (fun l _ => zero_le_one.trans
          (positivePole_add n s _ l)) fun l hl => ?_
        linarith [hp l (lt_of_lt_of_le (mem_range.mp hl) i.isLt)]
    _ ≤ _ := by
      rw [prod_const, prod_const, card_range, card_range, ← pow_add, ← pow_mul]
      exact pow_le_pow_right₀ h0 (by omega)

private lemma cancel_pairScale {n : ℕ} (hn : 0 < n) (s : ℕ) {τ C : ℝ}
    (hτ : 1 ≤ τ+1/2) (hC : 0 < C) {i k : ℕ} (hki : k ≤ i) :
    |windowD n s τ C i / windowD n s τ C k| * pairScale n s k ≤ pairScale n s i := by
  have hτ' := zero_lt_one.trans_le hτ
  have hD := windowD_pos hn s hτ' hC
  have hT : (τ+1/2)^(2*(k+1)) ≤ (τ+1/2)^(2*(i+1)) :=
    pow_le_pow_right₀ hτ (by omega)
  rw [abs_of_pos (div_pos (hD i) (hD k)), windowD_pairScale, windowD_pairScale]
  have hi := pairScale_pos n s i
  have hk := pairScale_pos n s k
  field_simp
  rw [show (τ*2+1)/2 = τ+1/2 by ring]
  exact (div_le_one (by positivity)).mpr hT

private lemma chebDiag_lower_uniform (a : ℕ → ℝ) {p : ℕ} (i : Fin p)
    {v : ℝ} (hv : 0 < v) (hv' : v ≤ 1) (hu : ∀ l < p, v ≤ poleU (a l)) :
    (v^2)^p / 2 ≤ chebDiag a i := by
  refine le_trans ?_ (chebDiag_lower a i hv (fun l hl => hu l (hl.trans_lt i.isLt)))
  refine div_le_div_of_nonneg_right (le_trans (b := (v^2)^(i.val+1)) ?_ ?_) (by norm_num)
  · exact pow_le_pow_of_le_one (sq_nonneg v) (pow_le_one₀ hv.le hv') i.isLt
  · have : v ≤ 2*v := by linarith
    gcongr

private lemma full_entry_summand {n : ℕ} (hn : 0 < n) (s p : ℕ) {τ C v : ℝ}
    (hτ : 1 ≤ τ+1/2) (hC : 0 < C) (hp : ∀ i < p, positivePole n s i < τ+1/2)
    (hv : 0 < v) (hv' : v ≤ 1) (hu : ∀ l < p, v ≤ poleU (windowA n s τ l))
    (i j k : Fin p) :
    |chebChange (windowA n s τ) (windowD n s τ C) p i k * pairChange n s p k j| ≤
      2 * (32 * (2*(τ+1/2))^2 / v^2)^p := by
  have hτ' := zero_lt_one.trans_le hτ
  rcases lt_or_ge i.val k.val with h | h
  · unfold chebChange
    rw [chebCoeff_upper _ h, mul_zero, zero_div, zero_mul, abs_zero]
    positivity
  have hd := chebDiag_lower_uniform _ i hv hv' hu
  have hdn := lt_of_lt_of_le (by positivity) hd
  have hb : |chebCoeff (windowA n s τ) i k| ≤ 8^p :=
    (chebCoeff_bound _ _ _ (fun l hl =>
      (windowA_lt_one _ _ (hp l (hl.trans_lt i.isLt))).1)).trans
      (pow_le_pow_right₀ (by norm_num) i.isLt)
  have hc : |pairSplit n s (k.val+1) (k.val+1) j| ≤ (4:ℝ)^p := by
    refine (pairSplit_bound _ _ _ _ _).trans ?_
    rw [show (4:ℝ) = 2^2 by norm_num, ← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have ha := (cancel_pairScale hn s hτ hC h).trans (pairScale_le n s p hτ hp i)
  unfold chebChange pairChange
  rw [abs_mul, abs_div, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
    one_mul, abs_of_pos (pairScale_pos n s k), abs_of_pos hdn]
  calc
    _ = ((|windowD n s τ C i / windowD n s τ C k| * pairScale n s k) *
        |chebCoeff (windowA n s τ) i k| * |pairSplit n s (k.val+1) (k.val+1) j|) /
        chebDiag (windowA n s τ) i := by ring
    _ ≤ (((2*(τ+1/2))^2)^p * 8^p * 4^p) / ((v^2)^p / 2) := by
      have hps := pairScale_pos n s k
      gcongr
    _ = _ := by
      rw [div_pow, mul_pow (32:ℝ), show (32:ℝ) = 8*4 by norm_num, mul_pow (8:ℝ)]
      ring

theorem windowChange_bound {n : ℕ} (hn : 0 < n) (s p : ℕ) {τ C v : ℝ}
    (hτ : 1 ≤ τ+1/2) (hC : 0 < C) (hp : ∀ i < p, positivePole n s i < τ+1/2)
    (hv : 0 < v) (hv' : v ≤ 1) (hu : ∀ l < p, v ≤ poleU (windowA n s τ l))
    (i j : Fin p) :
    |windowChange n s p τ C i j| ≤
      Real.exp ((p:ℝ) * Real.log (128 * (2*(τ+1/2))^2 / v^2)) := by
  have hτ' := zero_lt_one.trans_le hτ
  have hbase : 0 < 128 * (2*(τ+1/2))^2 / v^2 := by positivity
  have hP : (p:ℝ)*2 ≤ 4^p := by
    have he : ∀ r : ℕ, (r:ℝ)*2 ≤ 4^r := by
      intro r
      induction r with
      | zero => norm_num
      | succ r ih =>
        push_cast
        rw [pow_succ]
        linarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 4) (n := r)]
    exact he p
  unfold windowChange
  rw [mul_apply, Real.exp_nat_mul, Real.exp_log hbase]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun k _ =>
    full_entry_summand hn s p hτ hC hp hv hv' hu i j k).trans ?_)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
  refine (mul_le_mul_of_nonneg_right hP (by positivity)).trans_eq ?_
  rw [← mul_pow]
  congr 1
  ring

end OddZetaCount.FixedSpan
