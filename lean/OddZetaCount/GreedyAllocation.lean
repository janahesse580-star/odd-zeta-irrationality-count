import OddZetaCount.DirectAllocation
import OddZetaCount.EliminationRank

/-!
# Greedy prices and interpolation for q = 2

Process the selected scales in decreasing order. A step replaces the
current price at its scale by the minimum of the threshold and all
remaining row capacities. The proof of feasibility is independent of
the order. Interpolation allows the weights to vary between rows as
long as they are constant along the relevant short routes.
-/

noncomputable section
set_option autoImplicit false

namespace OddZetaCount.RankAllocation

open Finset Polynomial

/-- A scale contributes its own amount to its row and to every proper
squarefree multiple. For nonzero prices these multipliers are 2, 3, 5. -/
def sources (S : Finset ℕ) (d : ℕ) := S.filter (fun m => m = d ∨ routes m d)

/-- The budget at d remaining after all scales other than m. -/
def room (S : Finset ℕ) (v g : ℕ → ℝ) (m d : ℕ) : ℝ :=
  v d - ∑ i ∈ (sources S d).erase m, g i

def candidates (S : Finset ℕ) (v g : ℕ → ℝ) (L : ℝ) (m : ℕ) : Finset ℝ :=
  insert L ((S.filter (fun d => m ∈ sources S d)).image (room S v g m))

def greedyAt (S : Finset ℕ) (B : ℕ) (v g : ℕ → ℝ) (L : ℝ) (m : ℕ) : ℝ :=
  if B < 6*m then (candidates S v g L m).min' (by
    unfold candidates
    exact insert_nonempty _ _)
  else 0

def greedyStep (S : Finset ℕ) (B : ℕ) (v : ℕ → ℝ) (L : ℝ)
    (g : ℕ → ℝ) (m i : ℕ) : ℝ :=
  if i = m then greedyAt S B v g L m else g i

/-- The decreasing traversal used at one interpolation node. -/
def greedyPrice (S : Finset ℕ) (B : ℕ) (v : ℕ → ℝ) (L : ℝ) : ℕ → ℝ :=
  (S.sort (· ≥ ·)).foldl (greedyStep S B v L) 0

structure Feasible (S : Finset ℕ) (B : ℕ) (v g : ℕ → ℝ) (L : ℝ) : Prop where
  bounds : ∀ m ∈ S, 0 ≤ g m ∧ g m ≤ L
  small : ∀ m ∈ S, 6*m ≤ B → g m = 0
  capacity : ∀ d ∈ S, ∑ i ∈ sources S d, g i ≤ v d

section
variable {S : Finset ℕ} {B m d : ℕ} {v g : ℕ → ℝ} {L : ℝ}

lemma Feasible.room_nonneg (hg : Feasible S B v g L) (hd : d ∈ S) :
    0 ≤ room S v g m d := by
  unfold room
  refine sub_nonneg.mpr (le_trans ?_ (hg.capacity d hd))
  exact sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun i hi _ =>
    (hg.bounds i (mem_filter.mp hi).1).1

lemma Feasible.greedyAt_bounds (hg : Feasible S B v g L) (hL : 0 ≤ L) :
    0 ≤ greedyAt S B v g L m ∧ greedyAt S B v g L m ≤ L := by
  unfold greedyAt
  split
  · constructor
    · apply le_min'
      intro a ha
      rcases mem_insert.mp ha with h|h
      · exact h.symm ▸ hL
      obtain ⟨d, hd, rfl⟩ := mem_image.mp h
      exact hg.room_nonneg (mem_filter.mp hd).1
    · exact min'_le _ _ (mem_insert_self _ _)
  · exact ⟨le_rfl, hL⟩

lemma Feasible.greedyAt_le (hg : Feasible S B v g L) (hd : d ∈ S)
    (hm : m ∈ sources S d) :
    greedyAt S B v g L m ≤ room S v g m d := by
  unfold greedyAt
  split
  · exact min'_le _ _ (mem_insert_of_mem (mem_image_of_mem _
      (mem_filter.mpr ⟨hd,hm⟩)))
  · exact hg.room_nonneg hd

lemma Feasible.step (hg : Feasible S B v g L) (hL : 0 ≤ L) (m : ℕ) :
    Feasible S B v (greedyStep S B v L g m) L := by
  constructor
  · intro i hi
    unfold greedyStep
    split
    · exact hg.greedyAt_bounds hL
    · exact hg.bounds _ hi
  · intro i hi hsmall
    by_cases h : i = m
    · subst i
      simp [greedyStep, greedyAt, not_lt.mpr hsmall]
    · simp [greedyStep, h, hg.small i hi hsmall]
  · intro d hd
    by_cases hm : m ∈ sources S d
    · rw [← add_sum_erase _ _ hm, greedyStep, ite_eq_left rfl]
      have hsame : ∑ i ∈ (sources S d).erase m, greedyStep S B v L g m i =
          ∑ i ∈ (sources S d).erase m, g i := by
        exact sum_congr rfl fun i hi => ite_eq_right (mem_erase.mp hi).1
      rw [hsame]
      exact le_sub_iff_add_le.mp (hg.greedyAt_le hd hm)
    · refine le_trans (le_of_eq (sum_congr rfl ?_)) (hg.capacity d hd)
      intro i hi
      exact ite_eq_right (show i ≠ m by rintro rfl; exact hm hi)

theorem greedy_feasible (S : Finset ℕ) (B : ℕ) (hL : 0 ≤ L) (hv : ∀ i ∈ S, 0 ≤ v i) :
    Feasible S B v (greedyPrice S B v L) L := by
  have hzero : Feasible S B v 0 L := by
    refine ⟨fun _ _ => ⟨le_rfl,hL⟩, fun _ _ _ => rfl, ?_⟩
    intro d hd
    simpa using hv d hd
  have hall : ∀ (l : List ℕ) (f : ℕ → ℝ), Feasible S B v f L →
      Feasible S B v (l.foldl (greedyStep S B v L) f) L := by
    intro l
    induction l with
    | nil => exact fun _ hf => hf
    | cons m l ih => exact fun f hf => ih _ (hf.step hL m)
  exact hall _ _ hzero

end

section
variable {ι : Type*} [Fintype ι]

/-- Blend the node prices. The coefficients include the Euler multiplier. -/
def greedyBlend (S : Finset ℕ) (B : ℕ) (v : ℕ → ℝ) (L : ι → ℝ)
    (A : ℕ → ι → ℝ) (m : ℕ) : ℝ :=
  ∑ i, A m i * greedyPrice S B v (L i) m

/-- Once the weighted threshold and the mass of the interpolant are
bounded, the q = 2 certificate follows from feasibility at every node.
The coefficients A include Y, so their sum converts the truncated
weight v to the exact orbit weight w. -/
theorem greedy_allocation {S : Finset ℕ} {B : ℕ} {v w : ℕ → ℝ} {D ε : ℝ}
    {L : ι → ℝ} {A : ℕ → ι → ℝ}
    (hD : 0 ≤ D) (hv : ∀ m ∈ S, 0 ≤ v m) (hL : ∀ i, 0 ≤ L i)
    (hA : ∀ m ∈ S, ∀ i, 0 ≤ A m i)
    (hcap : ∀ m ∈ S, ∑ i, A m i * L i ≤ D / 2)
    (hw : ∀ d ∈ S, (∑ i, A d i) * v d ≤ w d)
    (hinv : ∀ m ∈ S, ∀ d ∈ S, B < 6*m → routes m d → A m = A d)
    (htotal : (∑ m ∈ S, w m) / 2 - ε ≤ ∑ m ∈ S, greedyBlend S B v L A m) :
    Allocation S w (greedyBlend S B v L A) D ε 2 := by
  have hgood : ∀ i, Feasible S B v (greedyPrice S B v (L i)) (L i) :=
    fun i => greedy_feasible S B (hL i) hv
  refine allocation_two hD ?_ ?_ htotal
  · intro m hm
    constructor
    · exact sum_nonneg fun i _ => mul_nonneg (hA m hm i) ((hgood i).bounds m hm).1
    · exact (sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left ((hgood i).bounds m hm).2 (hA m hm i)).trans (hcap m hm)
  intro d hd
  have heq : sources S d = insert d (S.filter (fun m => routes m d)) := by
    ext m
    simp only [sources, mem_filter, mem_insert]
    aesop
  have hnot : d ∉ S.filter (fun m => routes m d) := by
    intro h
    exact (mem_filter.mp h).2.2.1 rfl
  rw [← sum_insert hnot, ← heq]
  calc
    _ = ∑ m ∈ sources S d, ∑ i, A d i * greedyPrice S B v (L i) m := by
      refine sum_congr rfl fun m hm => ?_
      obtain ⟨hmS, hm'⟩ := mem_filter.mp hm
      unfold greedyBlend
      rcases hm' with rfl|hr
      · rfl
      by_cases h : B < 6*m
      · rw [hinv m hmS d hd h hr]
      refine sum_congr rfl fun i _ => ?_
      rw [(hgood i).small _ hmS (not_lt.mp h), mul_zero, mul_zero]
    _ = ∑ i, A d i * ∑ m ∈ sources S d, greedyPrice S B v (L i) m := by
      rw [sum_comm]
      exact sum_congr rfl fun i _ => (mul_sum _ _ _).symm
    _ ≤ ∑ i, A d i * v d := sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left ((hgood i).capacity d hd) (hA d hd i)
    _ ≤ w d := by rw [← sum_mul]; exact hw d hd

end

/-- Interpolation can depend on the whole omitted product Y and on the
omitted product beyond a second, larger mask Q. Their quotient gives the
finite Euler factor used for interpolation. -/
def nodeWeights {ι : Type*} (P Q : List ℕ) (F : ℚ → ℚ → ι → ℝ) (m : ℕ) :=
  F (outsideMask P m) (outsideMask Q m)

/-- Uniform finite orbit-loss bound for the concrete elimination matrix,
with greedy prices for q = 2, direct prices for q = 3, and clipped prices
for q ≥ 4. The scalar inputs are the node bounds and price totals, the
large-support loss estimates, and the arithmetic slope inequality. -/
theorem cap_rank_loss_of_prices {ι : Type*} [Fintype ι] {r : ℕ}
    {P Q : List ℕ} {c : ℚ} {B u : ℕ} {ε : ℝ}
    (hP : ∀ p ∈ P, p.Prime) (h2 : 2 ∈ P) (h3 : 3 ∈ P) (h5 : 5 ∈ P) (hPQ : P ⊆ Q)
    (hB : 0 < B) (hu : 0 < u) (hε : 0 ≤ ε) (hc : 0 ≤ (c : ℝ))
    {idx : Fin r → ℕ} (hidx : StrictMono idx) (hexp : ∀ i, 0 < idx i)
    (F : ℚ → ℚ → ι → ℝ) (L : ι → ℝ) (hL : ∀ i, 0 ≤ L i) :
    let S := capScales P c B
    let w := fun m => (Nat.totient m : ℝ) / B
    let Z := ∑ m ∈ S, (Nat.totient m : ℝ)
    let D := Z / (B * (u : ℝ))
    let A := nodeWeights P Q F
    r + u = S.card →
    (c : ℝ) ≤ D →
    (∀ m ∈ S, ∀ i, 0 ≤ A m i) →
    (∀ m ∈ S, ∑ i, A m i = (outsideMask P m : ℝ)) →
    (∀ m ∈ S, ∑ i, A m i * L i ≤ (c : ℝ) / 2) →
    (∑ m ∈ S, w m) / 2 - ε ≤ ∑ m ∈ S, greedyBlend S B (maskedWeight P B) L A m →
    (1 - 1 / (3 : ℝ)) * ∑ m ∈ S, w m - ε ≤ ∑ m ∈ S, capDirectPrice P c B 3 m →
    (∀ q : ℕ, 4 ≤ q → ∑ m ∈ S,
      max (w m - discount S c q m) 0 ≤ (∑ m ∈ S, w m) / q + ε) →
    ∀ R : ℕ → ℚ[X], Eliminates S idx R → (∃ m ∈ S, R m ≠ 0) →
      let J := S.filter (fun m => combinedPoly S R m ≠ 0)
      Z - ∑ d ∈ J, (Nat.totient d : ℝ) ≤
        Z / u * ((u : ℝ) - polynomialRank S R + 1) + B * ε := by
  intro S w Z D A hr hD hA hsum hcap ht₂ ht₃ hloss
  refine cap_rank_loss_of_eliminates (c := c) hP hB hu hε hidx hexp hr hD ?_
  intro q hq
  by_cases htwo : q = 2
  · subst q
    have hpos : ∀ m ∈ S, 0 < m := by
      intro m hm
      have := (mem_Icc.mp (mem_filter.mp hm).1).1
      omega
    have hv : ∀ m ∈ S, 0 ≤ maskedWeight P B m := by
      intro m _
      have h : 0 < (maskFactor P m : ℝ) := by
        exact_mod_cast maskFactor_pos (fun p hp => (hP p hp).two_le) m
      unfold maskedWeight
      positivity
    refine ⟨_, greedy_allocation (hc.trans hD) hv hL hA ?_ ?_ ?_ ht₂⟩
    · exact fun m hm => (hcap m hm).trans (by gcongr)
    · intro m hm
      have h := congrArg (fun x : ℚ => (x : ℝ)) (outsideMask_mul hP (hpos m hm))
      push_cast at h
      rw [hsum m hm, maskedWeight, ← mul_div_assoc, h]
    · intro m hm d hd hbig hr'
      have hbound : d ≤ B := (mem_Icc.mp (mem_filter.mp hd).1).2
      have hinv : ∀ p ∈ P, p.Prime → A m = A (p*m) := by
        intro p hp hp'
        unfold A nodeWeights
        rw [outsideMask_mul_prime (hpos m hm) hp' hp,
          outsideMask_mul_prime (hpos m hm) hp' (hPQ hp)]
      rcases short_route hbound hbig hr' with h|h|h
      · rw [h]
        exact hinv 2 h2 Nat.prime_two
      · rw [h]
        exact hinv 3 h3 Nat.prime_three
      · rw [h]
        exact hinv 5 h5 (by norm_num)
  by_cases hthree : q = 3
  · subst q
    exact ⟨_, cap_direct_allocation (B := B) (q := 3) hP h2 h3 h5 (by omega) hc hD
      (by simpa using ht₃)⟩
  have hw : ∀ m ∈ S, 0 ≤ w m := by
    intro m _
    unfold w
    positivity
  exact clipped_allocation hq hc hD hw (hloss q (by omega))

end OddZetaCount.RankAllocation
