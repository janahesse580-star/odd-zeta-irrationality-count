import OddZetaCount.OriginalCounting
import OddZetaCount.DominatingSpan

/-!
# The full probe statement for every fixed ratio

The counts can be proved using one feasible ratio per β. Here we
also discharge the more general realization hypothesis from the
earlier reductions, even when β is outside the feasible region.
-/

noncomputable section
set_option autoImplicit false
namespace OddZetaCount.Round50
open FixedSpan Filter

/-- No restriction on β besides positivity is required. -/
theorem realizes_probes : RealizesProbes (fun _ => 0) := by
  intro r β hr hr1 hb
  filter_upwards [eventually_gt_atTop 0, original_span_budget hr hr1] with u hu hg
  intro ε he
  obtain ⟨a,t,ha,hat,q,hq,hq1,hqeq,ht,hu',hgain⟩ := dominant_window hg u
  have hV : 0 < variance := sub_pos.mpr W8Actual_lt
  have hcost := spanCost_decreasing hV hb hu hu'
  filter_upwards [actual_probes hq hq1 hb he ha hat ht hqeq] with k hp
  intro B idx hc _
  obtain ⟨w, hi, x, hx, hH, hX, hR⟩ := hp idx hc
  exact ⟨w, hi, x, hx, hH.trans (mul_le_mul_of_nonneg_left (add_le_add hcost le_rfl) hx.le),
    hX, hR.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left hgain ε) hx.le)⟩

theorem original_probe_construction : ProbeConstruction scales (gammaVal8 : ℝ) variance :=
  construction_of_prices all_prices realizes_probes

theorem original_feasible : FeasibleBound scales (gammaVal8 : ℝ) variance :=
  original_probe_construction.feasible

/-- The same unconditional theorem via the original two-input reduction. -/
theorem counting_via_full_probes :
    MainCountingStatement (1730833924012 / 1000000000000 : ℝ) :=
  counting_from_probes realizes_probes

end OddZetaCount.Round50
