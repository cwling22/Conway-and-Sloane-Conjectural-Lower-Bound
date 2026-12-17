module

public import ThreeEndpoints
public import ThreeA
public import ThreeTangent
public import ThreeODE

/-!
# Scalar checks for the three-dimensional comparison

The radial equations follow from integrating the derivatives of the first-level
fields. Their endpoint values determine the exponent in the continuation.
The triangle test uses the sign comparison for small y and rational estimates
on the remaining interval [4/3, 3/2].
-/

@[expose] public section
noncomputable section

namespace ConwaySloane.Three

theorem p2_ode {y : ℝ} (hy : 0 < y) :
    p2 y + 2 * (y - 4/3) * dp2 y = p1 F0 y :=
  low_p2_ode (p := p1 F0) (fun _ hz => p1_deriv F0 hz) dp1_cont hy

theorem h2_ode {y : ℝ} (hy : 0 < y) :
    h2 y + 2 * (y - 4/3) * dh2 y = h1 F0 y + 2 * (4/3) * dp2 y :=
  low_h2_ode (h := h1 F0) (dp := dp1 F0)
    (fun _ hz => h1_deriv F0 hz) (fun _ hz => dp1_deriv F0 hz) dh1_cont ddp1_cont hy

theorem dp2_b_pos : 0 < dp2 (3/2) := by
  obtain ⟨hl, hu⟩ := p1_b_bounds F0_bounds
  have h := lowDP₂_endpoint (p2_ode (by norm_num : (0 : ℝ) < 3/2)) p2_zero hl hu
  exact lt_trans (by norm_num) h.1

theorem exponent_bounds :
    0 < dh2 (3/2) / dp2 (3/2) - 1 ∧ dh2 (3/2) / dp2 (3/2) - 1 < 30 := by
  obtain ⟨hl, hu⟩ := p1_b_bounds F0_bounds
  obtain ⟨hvl, hvu⟩ := neg_h1_b_bounds F0_bounds
  have hp := p2_ode (by norm_num : (0 : ℝ) < 3/2)
  have hh := h2_ode (by norm_num : (0 : ℝ) < 3/2)
  rw [p2_zero] at hp
  rw [h2_tangent] at hh
  exact low_exponent_bounds hl hu hvl hvu hp hh

private theorem h1_le_cutoff {y : ℝ} (hy : 0 < y) (hb : y ≤ 3/2) :
    h1 F0 y ≤ -0.040 := by
  have h := (neg_h1_b_bounds F0_bounds).1
  exact (h1_monotone F0 hy (show 0 < (3/2 : ℝ) by norm_num) hb).trans (by linarith)

private theorem a2_nonneg {y : ℝ} (hy : 0 < y) (hb : y ≤ 3/2) :
    0 ≤ 2 * dp2 y - 3 * h1 F0 y / 2 := by
  have hsub : Set.Ioc (0 : ℝ) (3/2) ⊆ Set.Ioi 0 := fun _ hz => hz.1
  exact a_two_nonneg (h := h1 F0) (dh := dh1) (dp := dp1 F0)
    (fun _ hz => h1_deriv F0 hz.1) (fun _ hz => h1_ode F0 hz.1)
    (dp1_cont.mono hsub) ((dp1_monotone F0).mono hsub)
    (fun _ hz => (h1_le_cutoff hz.1 hz.2).trans (by norm_num)) hy hb

/-- Equation (10) holds on the full low range, including the point y = 4/3. -/
theorem triangle_test {y : ℝ} (hy : 0 < y) (hb : y ≤ 3/2) :
    0 ≤ y * (2 * dp2 y - 3 * h1 F0 y / 2) - 2 * (y - 4/3) * dh2 y := by
  rcases le_total y (4/3) with ha | ha
  · have hd : 0 ≤ dh2 y :=
      lowDH₂_nonneg hy hb (fun _ hz => (dh1_pos hz.1).le) (fun _ hz => (ddp1_pos hz.1).le)
    exact sub_nonneg.mpr (le_trans
      (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (sub_nonpos.mpr ha)) hd)
      (mul_nonneg hy.le (a2_nonneg hy hb)))
  · have ha' : (4/3 : ℝ) ∈ Set.Ioi (0 : ℝ) := by norm_num
    have hsub : Set.Icc (4/3 : ℝ) (3/2) ⊆ Set.Ioi 0 :=
      fun _ hz => lt_of_lt_of_le ha' hz.1
    have hp : 0.008 ≤ dp2 y := lowDP₂_ge ha hb
      (dp1_cont.mono hsub) ((dp1_monotone F0).mono hsub) (dp1_a_lower F0_bounds.1)
    have hd : dh2 y ≤ 0.24 := lowDH₂_le ha hb (dh1_cont.mono hsub) (ddp1_cont.mono hsub)
      (fun _ hz => (dh1_antitone ha' (hsub hz) hz.1).trans dh1_a_upper)
      (fun _ hz => (ddp1_antitone ha' (hsub hz) hz.1).trans ddp1_a_upper)
    exact (low_E₂_pos ha hb (low_A₂_ge hp (h1_le_cutoff hy hb)) hd).le

end ConwaySloane.Three
end
end
