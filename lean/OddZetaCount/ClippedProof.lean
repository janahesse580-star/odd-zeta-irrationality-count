import OddZetaCount.RampCap
import OddZetaCount.MaskBill

/-!
# Closing every clipped-price comparison (q ≥ 4)

The proof uses a rational majorant instead of the exact loss limit.
Only q = 2,3 still require other allocations.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace OddZetaCount.Round50.Layers
open Finset Filter

theorem expectation_eq (g : ℚ → ℚ) {ps : List ℕ} (hnd : ps.Nodup) :
    ∀ (f_acc : ℚ),
      expectation g ps f_acc =
        ∑ M ∈ ps.toFinset.powerset,
          (∏ p ∈ M, (1 / (p : ℚ))) * (∏ p ∈ ps.toFinset \ M, (1 - 1 / (p : ℚ))) *
            g (f_acc * ∏ p ∈ M, (1 - 1 / (p : ℚ))) := by
  induction ps with
  | nil =>
    intro f_acc
    simp [expectation]
  | cons p rest ih =>
    intro f_acc
    rw [List.nodup_cons] at hnd
    have hp_not_mem : p ∉ rest.toFinset := by simpa using hnd.1
    dsimp [expectation]
    rw [ih hnd.2, ih hnd.2]
    have hpset : (p :: rest).toFinset = insert p rest.toFinset := by simp
    rw [hpset, Finset.powerset_insert, Finset.sum_union]
    · rw [Finset.sum_image (fun A hA B hB hab => by
        have hpA : p ∉ A := fun h => hp_not_mem (Finset.mem_powerset.mp hA h)
        have hpB : p ∉ B := fun h => hp_not_mem (Finset.mem_powerset.mp hB h)
        have := congr_arg (fun s => s.erase p) hab
        simpa [Finset.erase_insert hpA, Finset.erase_insert hpB] using this)]
      rw [Finset.mul_sum, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl (fun M hM => ?_)
        have hMsub : M ⊆ rest.toFinset := Finset.mem_powerset.mp hM
        have hpM : p ∉ M := fun h => hp_not_mem (hMsub h)
        have hsdiff : insert p rest.toFinset \ M = insert p (rest.toFinset \ M) := by
          ext x; simp only [Finset.mem_sdiff, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | hx, hxM⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨hx, hxM⟩
          · rintro (rfl | ⟨hx, hxM⟩)
            · exact ⟨Or.inl rfl, hpM⟩
            · exact ⟨Or.inr hx, hxM⟩
        rw [hsdiff, Finset.prod_insert (by simp [hp_not_mem])]
        ring
      · refine Finset.sum_congr rfl (fun M hM => ?_)
        have hMsub : M ⊆ rest.toFinset := Finset.mem_powerset.mp hM
        have hpM : p ∉ M := fun h => hp_not_mem (hMsub h)
        have hsdiff : insert p rest.toFinset \ insert p M = rest.toFinset \ M := by
          ext x; simp only [Finset.mem_sdiff, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | hx, hnot⟩
            · exact absurd (Or.inl rfl) hnot
            · exact ⟨hx, fun hxM => hnot (Or.inr hxM)⟩
          · rintro ⟨hx, hxM⟩
            exact ⟨Or.inr hx, by rintro (rfl | h); exact hp_not_mem hx; exact hxM h⟩
        rw [hsdiff, Finset.prod_insert hpM, Finset.prod_insert hpM]
        have harg : f_acc * (1 - 1 / (p : ℚ)) * ∏ x ∈ M, (1 - 1 / (x : ℚ)) =
            f_acc * ((1 - 1 / (p : ℚ)) * ∏ x ∈ M, (1 - 1 / (x : ℚ))) := by ring
        rw [harg]; ring
    · rw [Finset.disjoint_left]
      intro M hM hMim
      rcases Finset.mem_image.mp hMim with ⟨A, _, rfl⟩
      exact hp_not_mem (Finset.mem_powerset.mp hM (Finset.mem_insert_self p A))


theorem bill_exact (q : ℕ) : billCheck q = amount primes q := by
  rw [billCheck, expectation_eq _ (show capPrimes8.Nodup by decide)]
  simp only [one_mul]
  rfl

lemma discount_mono {p q : ℕ} (hp : 0 < p) (hpq : p ≤ q) (S : Finset ℕ) (m : ℕ) :
    RankAllocation.discount S capVal8 p m ≤ RankAllocation.discount S capVal8 q m := by
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  have hpq' : (p:ℝ) ≤ q := by exact_mod_cast hpq
  have hq' := hp'.trans_le hpq'
  have hc : (0:ℝ) ≤ capVal8 := by norm_num [capVal8]
  let t := (RankAllocation.supportSize S m:ℝ)
  have ht : 0 ≤ t := Nat.cast_nonneg _
  unfold RankAllocation.discount
  rcases le_total (p:ℝ) t with h|h
  · rw [max_eq_right (sub_nonpos.mpr h), mul_zero]
    exact mul_nonneg (div_nonneg hc hq'.le) (le_max_right ..)
  · rw [max_eq_left (sub_nonneg.mpr h), max_eq_left (sub_nonneg.mpr (h.trans hpq')),
      div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff₀ hp' hq']
    linarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpq' ht) hc]

theorem range_bound {p r : ℕ} (hp : 0 < p) (hpr : p ≤ r)
    (hc : billCheck p * r < 1309/10000) :
    ∀ᶠ B : ℕ in atTop, ∀ q : ℕ, p ≤ q → q ≤ r → clippedLoss B q ≤ totalWeight B / q := by
  rw [bill_exact] at hc
  have h' : (amount primes p:ℝ) * r < (1309:ℝ)/10000 := by
    simpa using (Rat.cast_lt (K:=ℝ)).mpr hc
  have he : (amount primes p:ℝ) * r < Z8 := h'.trans_le (le_trans (by norm_num) Z8_lower)
  filter_upwards [eventual_from_bill hp (hp.trans_le hpr) he] with B h
  intro q hl hu
  refine le_trans ?_ (h.trans (div_le_div_of_nonneg_left ?_ ?_ ?_))
  · exact sum_le_sum fun m _ => max_le_max (sub_le_sub_left (discount_mono hp hl _ _) _) le_rfl
  · exact sum_nonneg fun m _ => by positivity
  · exact_mod_cast hp.trans_le hl
  · exact_mod_cast hu

end OddZetaCount.Round50.Layers

namespace OddZetaCount.Round50
open Filter Layers
theorem eventual_all_clipped :
    ∀ᶠ B : ℕ in atTop, ∀ q : ℕ, 4 ≤ q → clippedLoss B q ≤ totalWeight B / q := by
  have h4 := range_bound (p:=4) (r:=4) (by decide) le_rfl (by simpa using valid4)
  have h5 := range_bound (p:=5) (r:=5) (by decide) le_rfl (by simpa using valid5)
  have h6 := range_bound (p:=6) (r:=8) (by decide) (by decide) (by simpa using valid6)
  have h9 := range_bound (p:=9) (r:=18) (by decide) (by decide) (by simpa using valid9)
  filter_upwards [h4, h5, h6, h9, eventual_large_support] with B hb4 hb5 hb6 hb9 hb19
  intro q hq
  rcases show q = 4 ∨ q = 5 ∨ (6 ≤ q ∧ q ≤ 8) ∨ (9 ≤ q ∧ q ≤ 18) ∨ 19 ≤ q by omega with
      h|h|⟨hl,hu⟩|⟨hl,hu⟩|h
  · exact hb4 q hq (by omega)
  · exact hb5 q (by omega) (by omega)
  · exact hb6 q hl hu
  · exact hb9 q hl hu
  · exact hb19 q h

theorem counting_of_allocations_and_probes
    (hg : ∀ᶠ B : ℕ in atTop, totalWeight B / 2 ≤ greedyTotal B)
    (hd : ∀ᶠ B : ℕ in atTop, (1 - 1 / (3:ℝ)) * totalWeight B ≤ directTotal B)
    (hc : RealizesProbes (fun _ => 0)) :
    MainCountingStatement (1730833924012 / 1000000000000 : ℝ) := by
  apply counting_of_prices_and_probes (err := fun _ => 0) _ hc
  filter_upwards [hg, hd, eventual_all_clipped] with B ha hb hq
  refine ⟨le_rfl, ?_, ?_, ?_⟩
  · rw [sub_zero]
    exact ha
  · rw [sub_zero]
    exact hb
  · intro q hh
    rw [add_zero]
    exact hq q hh

end OddZetaCount.Round50
