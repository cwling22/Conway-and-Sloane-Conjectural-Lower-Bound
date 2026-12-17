module

public import AppendixC

/-!
# Conway–Sloane in large dimensions

The remaining analytic input is `GExpansion`. The expansion of Cₙ/Bₙ has
already been proved in `cExpansion`. All results below refer to the
unrestricted quantization coefficient defined in `ConwaySloane.lean`.
-/

@[expose] public section
noncomputable section

open Asymptotics Filter
open scoped Topology

namespace ConwaySloane

/-- The gap has a positive leading term with coefficient 2. -/
theorem normalized_gap_estimate (hG : GExpansion) :
    (fun n => (G n - lowerBound n) / sphereBound n - 2 * gapScale n) =O[atTop] gRate :=
  gap_remainder hG cExpansion

/-- Under the proposed estimate for Gₙ the normalized gap tends to 2. -/
theorem normalized_gap_tendsto_two (hG : GExpansion) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * (G n - lowerBound n) /
      (sphereBound n * Real.log n ^ 2)) atTop (𝓝 2) :=
  gap_limit hG cExpansion

/-- One complete unit of the leading scale is an eventual strict margin. -/
theorem positive_margin (hG : GExpansion) :
    ∀ᶠ n in atTop, sphereBound n * gapScale n < G n - lowerBound n := by
  simpa only [one_mul, mul_comm (gapScale _) (sphereBound _)] using
    eventually_gap_gt hG cExpansion (a := 1) (by norm_num)

/-- A single input suffices to prove the strict conjectural lower bound
in every sufficiently large dimension. -/
theorem large_dimensions_of_gExpansion (hG : GExpansion) :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ n : ℕ, N ≤ n → lowerBound n < G n :=
  large_dimensions hG cExpansion

/-- A weaker one-sided bound suffices if the goal is only eventual strictness.
The coefficient a in the possible loss can be any fixed number below 2. -/
theorem eventual_of_lower_estimate {a : ℝ} (ha : a < 2)
    (hG : ∀ᶠ n in atTop, mainTerm n - a * gapScale n ≤ G n / sphereBound n) :
    ∀ᶠ n in atTop, lowerBound n < G n := by
  have hc := cExpansion
  unfold CExpansion at hc
  have ho := hc.trans_isLittleO (cRate_isLittleO_gRate.trans gRate_isLittleO_gapScale)
  have he := ho.def (show 0 < (2 - a) / 2 by linarith)
  filter_upwards [eventually_gt_atTop 1, hG, he] with n hn hg hr
  have hp := gapScale_pos hn
  rw [Real.norm_eq_abs, Real.norm_of_nonneg hp.le] at hr
  apply (div_lt_div_iff_of_pos_right (sphereBound_pos n)).mp
  linarith only [hg, (le_abs_self _).trans hr, mul_pos (sub_pos.mpr ha) hp]

/-- At the same threshold the full conjecture reduces to the finite
range below N. No numerical threshold is asserted. -/
theorem finite_reduction (hG : GExpansion) :
    ∃ N : ℕ, 2 ≤ N ∧ (∀ n : ℕ, N ≤ n → lowerBound n < G n) ∧
      (Conjecture ↔ ∀ n : ℕ, 0 < n → n < N → lowerBound n ≤ G n) := by
  obtain ⟨N, hN, ht⟩ := large_dimensions_of_gExpansion hG
  refine ⟨N, hN, ht, fun h n hn _ => h n hn, ?_⟩
  intro h n hn
  rcases lt_or_ge n N with hlt | hge
  · exact h n hn hlt
  · exact (ht n hge).le

end ConwaySloane
end
end
