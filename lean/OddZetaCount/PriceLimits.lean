import OddZetaCount.StrongSum

/-!
# Uniform large support and reduction to a finite list of price limits

For all sufficiently large B the same cutoff works for every q ≥ 19.
No uniform asymptotic expansion in q is required. The remaining 17
comparisons can be treated one at a time.
-/

noncomputable section
set_option autoImplicit false
namespace OddZetaCount.Round50
open Finset Filter RankAllocation

theorem eventual_large_support :
    ∀ᶠ B : ℕ in atTop, ∀ q : ℕ, 19 ≤ q → clippedLoss B q ≤ totalWeight B / q := by
  obtain ⟨C, hc, hC⟩ := capScales8_sdiff_card_bound
  filter_upwards [weight_margin C, eventually_gt_atTop (0 : ℕ)] with B hB hb
  intro q hq
  have hp : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  rw [le_div_iff₀ hp]
  exact (scaled_loss_le hb hq hc (hC B)).trans hB

def greedyTotal (B : ℕ) : ℝ :=
  ∑ m ∈ scales B, round50GreedyPrice B m

def directTotal (B : ℕ) : ℝ :=
  ∑ m ∈ scales B, capDirectPrice capPrimes8 capVal8 B 3 m

/-- Only the two averaged allocations and fifteen individual clipped-loss
limits remain on the price side. Strict inequalities allow a separate
cutoff for each member of the finite list. -/
structure PriceLimits : Prop where
  greedy : ∃ a : ℝ, Z8 / 2 < a ∧
    Tendsto (fun B : ℕ => greedyTotal B / B) atTop (nhds a)
  direct : ∃ a : ℝ, (1 - 1 / (3 : ℝ)) * Z8 < a ∧
    Tendsto (fun B : ℕ => directTotal B / B) atTop (nhds a)
  clipped : ∀ q : ℕ, 4 ≤ q → q < 19 →
    ∃ a : ℝ, a < Z8 / q ∧ Tendsto (fun B : ℕ => clippedLoss B q / B) atTop (nhds a)

theorem PriceLimits.eventual_clipped (h : PriceLimits) (q : ℕ) (hl : 4 ≤ q) (hu : q < 19) :
    ∀ᶠ B : ℕ in atTop, clippedLoss B q ≤ totalWeight B / q := by
  obtain ⟨a, ha, ht⟩ := h.clipped q hl hu
  filter_upwards [ht.eventually_lt (weight_ratio.div_const (q : ℝ)) ha,
    eventually_gt_atTop (0 : ℕ)] with B he hB
  have hb : (0 : ℝ) < B := by exact_mod_cast hB
  apply (div_le_div_iff_of_pos_right hb).mp
  convert he.le using 1
  ring

theorem PriceLimits.eventual_all_clipped (h : PriceLimits) :
    ∀ᶠ B : ℕ in atTop, ∀ q : ℕ, 4 ≤ q → clippedLoss B q ≤ totalWeight B / q := by
  have hfin : ∀ n : ℕ, n ≤ 19 → ∀ᶠ B : ℕ in atTop, ∀ q : ℕ,
      4 ≤ q → q < n → clippedLoss B q ≤ totalWeight B / q := by
    intro n
    induction n with
    | zero =>
      intro _
      exact Eventually.of_forall (fun _ _ _ hn => False.elim (by omega))
    | succ n ih =>
      intro hn
      by_cases hh : 4 ≤ n
      · filter_upwards [ih (by omega), h.eventual_clipped n hh (by omega)] with B hB hB'
        intro q hq hq'
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hq') with he | he
        · subst q; exact hB'
        · exact hB q hq he
      · exact Eventually.of_forall (fun _ _ _ hq => False.elim (by omega))
  filter_upwards [hfin 19 le_rfl, eventual_large_support] with B hf hbig
  intro q hq
  rcases lt_or_ge q 19 with hlt | hge
  · exact hf q hq hlt
  · exact hbig q hge

theorem PriceLimits.eventual_prices (h : PriceLimits) :
    ∀ᶠ B : ℕ in atTop, PriceBounds B 0 := by
  obtain ⟨_, hg, hgt⟩ := h.greedy
  obtain ⟨_, hd, hdt⟩ := h.direct
  filter_upwards [h.eventual_all_clipped, (weight_ratio.div_const 2).eventually_lt hgt hg,
      (weight_ratio.const_mul (1 - 1 / (3 : ℝ))).eventually_lt hdt hd,
      eventually_gt_atTop (0 : ℕ)] with B hB h1 h2 hb
  have hp : (0 : ℝ) < B := by exact_mod_cast hb
  refine ⟨le_rfl, ?_, ?_, ?_⟩
  · rw [sub_zero]
    change totalWeight B / 2 ≤ greedyTotal B
    apply (div_le_div_iff_of_pos_right hp).mp
    convert h1.le using 1
    ring
  · rw [sub_zero]
    change (1 - 1 / (3 : ℝ)) * totalWeight B ≤ directTotal B
    apply (div_le_div_iff_of_pos_right hp).mp
    convert h2.le using 1
    ring
  · intro q hq
    rw [add_zero]
    exact hB q hq

theorem counting_of_priceLimits_and_probes
    (hp : PriceLimits) (hc : RealizesProbes (fun _ => 0)) :
    MainCountingStatement (1730833924012 / 1000000000000 : ℝ) :=
  counting_of_prices_and_probes hp.eventual_prices hc

end OddZetaCount.Round50
