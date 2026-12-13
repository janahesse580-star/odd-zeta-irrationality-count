import OddZetaCount.DirectTree
import OddZetaCount.RampCap

/-!
# Counting the short multiples in the three-support price
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace OddZetaCount.Round50.Direct
open AffineTree Finset RankAllocation Layers

def live (B m j : ℕ) : Bool := decide (j*m ∈ scales B)

@[simp] lemma live_iff (B m j : ℕ) : live B m j = true ↔ j*m ∈ scales B := by
  simp [live]

lemma short_set {B m : ℕ} (hx : B < 6*m) (_hm : m ∈ scales B) :
    (scales B).filter (fun n => m ∣ n) =
      (({1,2,3,4,5}:Finset ℕ).filter (fun j => j*m ∈ scales B)).image (fun j => j*m) := by
  ext n
  simp only [mem_filter, mem_image, mem_insert, mem_singleton]
  constructor
  · rintro ⟨h,hd⟩
    obtain ⟨j,rfl⟩ := hd
    rw [mul_comm m j] at h ⊢
    have hu : j < 6 := by
      have hle := (mem_Icc.mp (mem_filter.mp h).1).2
      exact lt_of_mul_lt_mul_right (by omega : j*m < 6*m) (Nat.zero_le _)
    have hl : 0 < j := Nat.pos_of_ne_zero (by
      intro he
      have hh := (mem_Icc.mp (mem_filter.mp h).1).1
      simp [he] at hh)
    exact ⟨j, ⟨by omega, h⟩, rfl⟩
  · rintro ⟨j, ⟨_,h⟩, rfl⟩
    exact ⟨h, dvd_mul_left ..⟩

lemma short_count {B m : ℕ} (hx : B < 6*m) (hm : m ∈ scales B) :
    supportSize (scales B) m =
      1 + ((live B m 2).toNat + (live B m 3).toNat +
        (live B m 4).toNat + (live B m 5).toNat) := by
  have hp : 0 < m := by omega
  have he (j : ℕ) : (if j*m ∈ scales B then 1 else 0) = (live B m j).toNat := by
    by_cases h : j*m ∈ scales B <;> simp [live, h]
  rw [supportSize, short_set hx hm, card_image_of_injective _ (mul_left_injective₀ hp.ne')]
  rw [Finset.card_eq_sum_ones, sum_filter]
  rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
    sum_insert (by decide), sum_singleton, one_mul, ite_eq_left hm, he 2, he 3, he 4, he 5]
  omega

theorem discount_three {B m : ℕ} (hx : B < 6*m) (hm : m ∈ scales B) :
    discount (scales B) capVal8 3 m =
      (quota (live B m 2) (live B m 3) (live B m 4) (live B m 5):ℝ) := by
  rw [discount, short_count hx hm, quota]
  simp only [Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat, Rat.cast_natCast]
  congr 1
  generalize (live B m 2).toNat + (live B m 3).toNat + (live B m 4).toNat +
    (live B m 5).toNat = n
  rcases le_total n 2 with h|h
  · rw [Nat.cast_sub h, Nat.cast_add, Nat.cast_one]
    have hh : (n:ℝ) ≤ 2 := by exact_mod_cast h
    norm_num
    rw [max_eq_left (by linarith)]
    ring
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, Nat.cast_add]
    have hh : (2:ℝ) ≤ n := by exact_mod_cast h
    rw [Nat.cast_one, Nat.cast_ofNat, max_eq_right (by linarith)]

theorem discount_double {B m : ℕ} (hx : B < 6*m) (hm : 2*m ∈ scales B)
    (h4 : 4*m ∈ scales B) :
    discount (scales B) capVal8 3 (2*m) = (capVal8:ℝ)/3 := by
  have hh (j : ℕ) (hj : 3 ≤ j) : live B (2*m) j = false := by
    apply Bool.eq_false_iff.mpr
    intro hai
    have ha := (live_iff ..).mp hai
    have := (mem_Icc.mp (mem_filter.mp ha).1).2
    have hh := Nat.mul_le_mul_right (2*m) hj
    omega
  have ht : live B (2*m) 2 = true := (live_iff ..).mpr (by rwa [← mul_assoc])
  rw [discount_three (by omega) hm, ht, hh 3 le_rfl, hh 4 (by decide), hh 5 (by decide)]
  norm_num [quota]

end OddZetaCount.Round50.Direct
