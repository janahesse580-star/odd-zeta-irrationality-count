import OddZetaCount.CellRows
import OddZetaCount.CellMask

/-!
# The price tree agrees with the decreasing greedy traversal
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
namespace OddZetaCount.PriceCubic.Cells
open RankAllocation Round50 Direct Layers Finset AffineTree

theorem endpoint_of_selected {B m : ℕ} (hm : m ∈ scales B) :
    (m:ℝ)/B ≤ (endpoint (pattern m):ℝ) := by
  have hI := mem_Icc.mp (mem_filter.mp hm).1
  have hb : (0:ℝ) < B := by exact_mod_cast (show 0 < B by omega)
  have hf : (0:ℝ) < factor (pattern m) := by
    exact_mod_cast factor_pos (mem_powerset.mp (pattern_mem m)) primes_prime
  rw [endpoint, Rat.cast_min, Rat.cast_one, Rat.cast_div, le_min_iff, div_le_one hb,
    div_le_div_iff₀ hb hf, mul_comm (m:ℝ)]
  exact ⟨by exact_mod_cast hI.2, pattern_cap hm⟩

lemma eval_extra (p : ℚ) (x : ℝ) (k : Bool → AffineTree) :
    (branch p (k true) (k false)).eval x = (k (decide (x ≤ (p:ℝ)))).eval x := by
  by_cases h : x ≤ (p:ℝ) <;> simp [eval, h]

theorem eval_short {B m : ℕ} (hm : m ∈ scales B) (hx : B < 6*m) (i : priceNodes) :
    (shortTree (pattern m) (decide (4 ∣ m)) (threshold i.val)).eval ((m:ℝ)/B) =
      barePrice B i m := by
  have hI := mem_Icc.mp (mem_filter.mp hm).1
  have hb : 0 < B := by omega
  have hb' : (0:ℝ) < B := by exact_mod_cast hb
  have hl : ¬(m:ℝ)/B ≤ ((1/6:ℚ):ℝ) := by
    rw [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, div_le_div_iff₀ hb' (by norm_num : (0:ℝ)<6),
      one_mul, mul_comm]
    exact not_le_of_gt (by exact_mod_cast hx)
  have hL : (threshold i.val:ℝ) = nodePrice capVal8 i := by
    simp only [threshold, nodePrice, Rat.cast_div, Rat.cast_add, Rat.cast_one, Rat.cast_mul,
      Rat.cast_ofNat]
  have hv : (factor (pattern m):ℝ) * ((m:ℝ)/B) = maskedWeight capPrimes8 B m := by
    rw [factor_pattern, maskedWeight]
    ring
  let t := nineCut (mult (pattern m) 3)
  have he : 2 ∈ pattern m ↔ 2 ∣ m := by
    have h2 : 2 ∈ primes := by decide
    simp [pattern, h2]
  have h9 : (4 ∣ m ∧ (m:ℝ)/B ≤ (t:ℝ)) ↔ (4 ∣ m ∧ 9*m/2 ∈ scales B) := by
    refine and_congr_right (fun h4 => ?_)
    simpa [t, nineCut] using (nine_gate hb hm h4).symm
  rw [shortTree, eval, ite_eq_right hl, eval, ite_eq_left (endpoint_of_selected hm),
      eval_test (mult_gate (j:=2) hb hI.1 (by decide)), eval_test (mult_gate (j:=3) hb hI.1 (by decide)),
      eval_test (mult_gate (j:=4) hb hI.1 (by decide)), eval_test (mult_gate (j:=5) hb hI.1 (by decide))]
  rw [eval_extra _ _ (fun h =>
      cell (decide (2 ∈ pattern m)) (decide (4 ∣ m))
        (live B m 2) (live B m 3) (live B m 4) (live B m 5) h
        (factor (pattern m)) (mult (pattern m) 2) (mult (pattern m) 3)
        (mult (pattern m) 4) (mult (pattern m) 5) (threshold i.val)), eval_cell,
      barePrice_recurrence i hm hx]
  simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, decide_eq_true_eq, live_iff, he, hv, hL, ← masked_mult]
  congr 2
  · split
    · exact (room_two i hx (by assumption)).symm
    · rfl
  · congr 1
    · split
      · rename_i h
        rw [room_three i hm hx h]
        simp only [ne_eq, Bool.and_eq_true, decide_eq_true_eq, ← h9, t]
      · rfl
    · split
      · exact (room_five i hm hx (by assumption)).symm
      · rfl

theorem model_faithful : ModelsPrices model :=
  modelsPrices_of_short (fun hm hx i => eval_short hm hx i)

end OddZetaCount.PriceCubic.Cells
