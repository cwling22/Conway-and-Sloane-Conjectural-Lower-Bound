module

public import ThreeChecks
public import ThreeConvex
public import ThreeDiff

/-!
# The two integrated fields and the terminal test

This file discharges the calculus hypotheses in the comparison lemmas.
All the quantities below are the explicit functions in Section 5.
-/

@[expose] public section
noncomputable section

namespace ConwaySloane.Three

theorem p2_deriv (y : ℝ) (hy : 0 < y) : HasDerivAt p2 (dp2 y) y :=
  hasDerivAt_integral_P₂ (p := p1 F0) (fun _ hz => p1_deriv F0 hz) dp1_cont hy

theorem h2_deriv (y : ℝ) (hy : 0 < y) : HasDerivAt h2 (dh2 y) y :=
  hasDerivAt_integral_H₂ (h := h1 F0) (dp := dp1 F0)
    (fun _ hz => h1_deriv F0 hz) (fun _ hz => dp1_deriv F0 hz) dh1_cont ddp1_cont hy

theorem dp2_cont : ContinuousOn dp2 (Set.Ioi 0) := continuousOn_integral_dP₂ dp1_cont

theorem dh2_cont : ContinuousOn dh2 (Set.Ioi 0) :=
  continuousOn_integral_dH₂ dh1_cont ddp1_cont

theorem terminal_test {y : ℝ} (hy : 0 < y) (hb : y ≤ 3/2) :
    0 ≤ p2 y + (y / (3/2) - 1) * h2 y :=
  low_terminal_nonneg hy hb (p2_convex p2_deriv) (h2_monotone h2_deriv)
    (p2_deriv _ (by norm_num)) p2_zero h2_tangent

theorem slope_nonpos {y : ℝ} (hy : 0 < y) (hb : y ≤ 3/2) : h2 y ≤ 0 :=
  low_H₂_nonpos hy hb (h2_monotone h2_deriv) dp2_b_pos.le h2_tangent

/-- R₂ for the lower branch, including the trace at b. -/
theorem triangle_low {y s e : ℝ} (hy : 0 < y) (hb : y ≤ 3/2)
    (hs : 0 ≤ s) (he : 0 ≤ e) (hadm : 4/3 * s + e ≤ y) :
    0 ≤ (p1 F0 y + (s - e / (2/3) - 1) * h1 F0 y) - (p2 y + (s - 1) * h2 y) -
      2 * (y - 4/3 * s - e) * (dp2 y + (s - 1) * dh2 y) :=
  low_R2_nonneg hy hs he hadm (p2_ode hy) (h2_ode hy) (low_dh2_nonneg hy hb)
    (triangle_test hy hb)

end ConwaySloane.Three
end
end
