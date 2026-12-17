module

public import ThreeFirst
public import ThreeLow
public import ThreeIntegral

/-!
# The scalar functions below the cutoff
The definitions are those of Section 5 with the factor 2^(3/2) divided out.
-/

@[expose] public section
noncomputable section

open scoped Real

namespace ConwaySloane.Three

/-- The angular factor, evaluated in `integral_F`. -/
def F0 : ℝ := Real.sqrt 2 * (3 * Real.arccos (1 / 3) - π)

def p2 (y : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, p1 F0 (lowZ y t)

def h2 (y : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, h1 F0 (lowZ y t) + 4/3 * (1 - t^2) * dp1 F0 (lowZ y t)

def dp2 (y : ℝ) : ℝ := lowDP₂ (dp1 F0) y

def dh2 (y : ℝ) : ℝ := lowDH₂ dh1 ddp1 y

theorem F0_bounds : 0.7789 < F0 ∧ F0 < 0.7811 := F_bounds

theorem F0_pos : 0 < F0 := lt_trans (by norm_num) F0_bounds.1

theorem dp1_cont : ContinuousOn (dp1 F0) (Set.Ioi 0) :=
  fun _ hy => (dp1_deriv F0 hy).continuousAt.continuousWithinAt

theorem dh1_cont : ContinuousOn dh1 (Set.Ioi 0) := by
  unfold dh1
  refine ContinuousOn.div (by fun_prop) (by fun_prop) ?_
  intro x hx
  have : 0 < x := hx
  positivity

theorem ddp1_cont : ContinuousOn ddp1 (Set.Ioi 0) := by
  unfold ddp1
  refine ContinuousOn.div (by fun_prop) (by fun_prop) ?_
  intro x hx
  have : 0 < x := hx
  positivity

end ConwaySloane.Three
end
end
