import OddZetaCount.FullGridRank

/-!
# Factorization of the truncated moment for a weighted cap

The cap depends on the primes in P only. Inserting a prime outside P
multiplies the expectation by its Euler factor, for every moment order.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace OddZetaCount.Round50

open Finset

theorem rawMomentSum_eq_powerset (k : ℕ) {ps : List ℕ} (hnd : ps.Nodup) (h2 : ∀ p ∈ ps, 2 ≤ p)
    {c : ℚ} (_hc : 0 < c) :
    ∀ {f_acc : ℚ}, 0 < f_acc →
      rawMomentSum k ps f_acc c =
        ∑ M ∈ ps.toFinset.powerset,
          (∏ p ∈ M, (1 / (p : ℚ))) * (∏ p ∈ ps.toFinset \ M, (1 - 1 / (p : ℚ))) *
            (f_acc * ∏ p ∈ M, (1 - 1 / (p : ℚ))) ^ k *
            min 1 (c / (f_acc * ∏ p ∈ M, (1 - 1 / (p : ℚ)))) ^ (k+1) := by
  induction ps with
  | nil =>
    intro f_acc _
    simp [rawMomentSum]
  | cons p rest ih =>
    intro f_acc hf
    rw [List.nodup_cons] at hnd
    have hp : 2 ≤ p := h2 p (by simp)
    have hrest : ∀ q ∈ rest, 2 ≤ q := fun q hq => h2 q (by simp [hq])
    have hpQ : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (show 0 < p by omega)
    have hpm1 : (0 : ℚ) < ((p - 1 : ℕ) : ℚ) := by exact_mod_cast (show 0 < p - 1 by omega)
    have hfac_eq : ((p - 1 : ℕ) : ℚ) / (p : ℚ) = 1 - 1 / (p : ℚ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]; field_simp [hpQ.ne']
    have hfac_pos : 0 < ((p - 1 : ℕ) : ℚ) / (p : ℚ) := div_pos hpm1 hpQ
    have hp_not_mem : p ∉ rest.toFinset := by simpa using hnd.1
    dsimp [rawMomentSum]
    rw [ih hnd.2 hrest hf, ih hnd.2 hrest (mul_pos hf hfac_pos)]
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
        rw [hsdiff, Finset.prod_insert (by simp [hp_not_mem]), hfac_eq]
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
        rw [hsdiff, Finset.prod_insert hpM, Finset.prod_insert hpM, hfac_eq]
        have harg : f_acc * (1 - 1 / (p : ℚ)) * ∏ x ∈ M, (1 - 1 / (x : ℚ)) =
            f_acc * ((1 - 1 / (p : ℚ)) * ∏ x ∈ M, (1 - 1 / (x : ℚ))) := by ring
        rw [harg]; ring
    · rw [Finset.disjoint_left]
      intro M hM hMim
      rcases Finset.mem_image.mp hMim with ⟨A, _, rfl⟩
      exact hp_not_mem (Finset.mem_powerset.mp hM (Finset.mem_insert_self p A))

def cappedMask (ps : List ℕ) (c : ℚ) (k : ℕ) (Q : Finset ℕ) : ℚ :=
  ∑ M ∈ Q.powerset, (∏ p ∈ M, (1 / (p : ℚ))) *
    (∏ p ∈ Q \ M, (1 - 1 / (p : ℚ))) * (∏ p ∈ M, (1 - 1 / (p : ℚ))) ^ k *
    min 1 (c / (∏ p ∈ M ∩ ps.toFinset, (1 - 1 / (p : ℚ)))) ^ (k+1)

def primeMoment (p k : ℕ) : ℚ :=
  (1 - 1 / (p : ℚ)) + 1 / (p : ℚ) * (1 - 1 / (p : ℚ)) ^ k

theorem cappedMask_base {ps : List ℕ} (hnd : ps.Nodup) (h2 : ∀ p ∈ ps, 2 ≤ p)
    {c : ℚ} (hc : 0 < c) (k : ℕ) :
    cappedMask ps c k ps.toFinset = rawMomentSum k ps 1 c := by
  rw [rawMomentSum_eq_powerset k hnd h2 hc one_pos]
  unfold cappedMask
  refine Finset.sum_congr rfl (fun M hM => ?_)
  rw [Finset.inter_eq_left.mpr (Finset.mem_powerset.mp hM), one_mul]

theorem cappedMask_insert {ps : List ℕ} {p : ℕ} {Q : Finset ℕ}
    (hs : ps.toFinset ⊆ Q) (hp : p ∉ Q) (c : ℚ) (k : ℕ) :
    cappedMask ps c k (insert p Q) = primeMoment p k * cappedMask ps c k Q := by
  unfold cappedMask primeMoment
  rw [Finset.powerset_insert, Finset.sum_union]
  · rw [Finset.sum_image (fun A hA B hB hab => by
      have hpA : p ∉ A := fun h => hp (Finset.mem_powerset.mp hA h)
      have hpB : p ∉ B := fun h => hp (Finset.mem_powerset.mp hB h)
      have := congr_arg (fun s => s.erase p) hab
      simpa [Finset.erase_insert hpA, Finset.erase_insert hpB] using this)]
    rw [add_mul, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl (fun M hM => ?_)
      have hpM : p ∉ M := fun h => hp (Finset.mem_powerset.mp hM h)
      have hsdiff : insert p Q \ M = insert p (Q \ M) := by
        ext x
        by_cases hx : x = p
        · subst x; simp [hpM]
        · simp [hx]
      rw [hsdiff, Finset.prod_insert (by simp [hp])]
      ring
    · refine Finset.sum_congr rfl (fun M hM => ?_)
      have hpM : p ∉ M := fun h => hp (Finset.mem_powerset.mp hM h)
      have hpP : p ∉ ps.toFinset := fun h => hp (hs h)
      have hsdiff : insert p Q \ insert p M = Q \ M := by
        ext x
        by_cases hx : x = p
        · subst x; simp [hp]
        · simp [hx]
      have hint : insert p M ∩ ps.toFinset = M ∩ ps.toFinset := by
        ext x
        by_cases hx : x = p
        · subst x; simp [hpP]
        · simp [hx]
      rw [hsdiff, hint, Finset.prod_insert hpM, Finset.prod_insert hpM, mul_pow]
      ring
  · rw [Finset.disjoint_left]
    intro M hM hMim
    rcases Finset.mem_image.mp hMim with ⟨A, _, rfl⟩
    exact hp (Finset.mem_powerset.mp hM (Finset.mem_insert_self p A))

theorem cappedMask_factorization {ps : List ℕ} (hnd : ps.Nodup) (h2 : ∀ p ∈ ps, 2 ≤ p)
    {c : ℚ} (hc : 0 < c) (k : ℕ) {Q : Finset ℕ} (hs : ps.toFinset ⊆ Q) :
    cappedMask ps c k Q =
      (∏ p ∈ Q.filter (fun p => p ∉ ps.toFinset), primeMoment p k) *
        rawMomentSum k ps 1 c := by
  suffices h : ∀ R : Finset ℕ, Disjoint R ps.toFinset →
      cappedMask ps c k (R ∪ ps.toFinset) =
        (∏ p ∈ R, primeMoment p k) * rawMomentSum k ps 1 c by
    have he : Q.filter (fun p => p ∉ ps.toFinset) = Q \ ps.toFinset := by
      ext; simp
    rw [he]
    simpa only [Finset.sdiff_union_of_subset hs] using h (Q \ ps.toFinset) Finset.sdiff_disjoint
  intro R
  induction R using Finset.induction_on with
  | empty =>
    intro _
    simpa using cappedMask_base hnd h2 hc k
  | @insert p R hp ih =>
    intro hd
    have hpP : p ∉ ps.toFinset := Finset.disjoint_left.mp hd (Finset.mem_insert_self p R)
    have hR : Disjoint R ps.toFinset := Disjoint.mono_left (Finset.subset_insert _ _) hd
    rw [Finset.insert_union, cappedMask_insert Finset.subset_union_right (by simp [hp,hpP]),
      ih hR, Finset.prod_insert hp, mul_assoc]

theorem primeMoment_one {p : ℕ} (hp : 2 ≤ p) :
    (primeMoment p 1 : ℝ) = 1 - 1 / (p : ℝ) ^ 2 := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  unfold primeMoment
  push_cast
  field_simp
  ring

theorem primeMoment_two {p : ℕ} (hp : 2 ≤ p) :
    (primeMoment p 2 : ℝ) = 1 - 2 / (p : ℝ) ^ 2 + 1 / (p : ℝ) ^ 3 := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  unfold primeMoment
  push_cast
  field_simp
  ring

end OddZetaCount.Round50
