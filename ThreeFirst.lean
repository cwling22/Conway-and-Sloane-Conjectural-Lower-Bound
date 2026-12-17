module

public import DimensionThree
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# First-level fields for the three-dimensional comparison

Section 5 of the revised manuscript. All derivative and order statements
use positive squared radii. The scalar F is a free parameter.
-/

@[expose] public section

noncomputable section

namespace ConwaySloane.Three

def phi (F y : ℝ) : ℝ :=
  y ^ (-(3 / 2 : ℝ)) + (3 * F / (2 * (43 / 36))) * y - 5 * F / 2

def p1 (F y : ℝ) : ℝ :=
  let r := Real.sqrt y
  2 / (r * (1 + r)) + (3 * F / (2 * (43 / 36))) * (1 + y) / 2 - 5 * F / 2

def dp1 (F y : ℝ) : ℝ :=
  let r := Real.sqrt y
  (3 * F / (2 * (43 / 36))) / 2 - (1 + 2 * r) / (r ^ 3 * (1 + r) ^ 2)

def ddp1 (y : ℝ) : ℝ :=
  let r := Real.sqrt y
  (3 + 9 * r + 8 * r ^ 2) / (2 * r ^ 5 * (1 + r) ^ 3)

def h1 (F y : ℝ) : ℝ :=
  let r := Real.sqrt y
  (3 * F / (2 * (43 / 36))) / 2 - (r + 2) / (r * (1 + r) ^ 2)

def dh1 (y : ℝ) : ℝ :=
  let r := Real.sqrt y
  (r ^ 2 + 3 * r + 1) / (r ^ 3 * (1 + r) ^ 3)

/-! ## Explicit one-variable derivatives -/

theorem p1_deriv (F : ℝ) {y : ℝ} (hy : 0 < y) : HasDerivAt (p1 F) (dp1 F y) y := by
  have hr := Real.sqrt_pos.mpr hy
  have h := Real.hasDerivAt_sqrt hy.ne'
  have hg := (hasDerivAt_const y (2 : ℝ)).div (h.mul (h.const_add 1))
    (show Real.sqrt y * (1 + Real.sqrt y) ≠ 0 by positivity)
  have hc := (((hasDerivAt_id' y).const_add 1).const_mul (3 * F / (2 * (43 / 36)))).div_const 2
  convert! (hg.add hc).sub_const (5 * F / 2) using 1
  simp only [dp1, Pi.mul_apply]
  field_simp
  ring

theorem h1_deriv (F : ℝ) {y : ℝ} (hy : 0 < y) : HasDerivAt (h1 F) (dh1 y) y := by
  have hr := Real.sqrt_pos.mpr hy
  have h := Real.hasDerivAt_sqrt hy.ne'
  have hg := (h.add_const 2).div (h.mul ((h.const_add 1).pow 2))
    (show Real.sqrt y * (1 + Real.sqrt y) ^ 2 ≠ 0 by positivity)
  convert! (hasDerivAt_const y ((3 * F / (2 * (43 / 36))) / 2)).sub hg using 1
  norm_num [dh1]
  field_simp
  ring

theorem dp1_deriv (F : ℝ) {y : ℝ} (hy : 0 < y) : HasDerivAt (dp1 F) (ddp1 y) y := by
  have hr := Real.sqrt_pos.mpr hy
  have h := Real.hasDerivAt_sqrt hy.ne'
  have hg := ((h.const_mul 2).const_add 1).div ((h.pow 3).mul ((h.const_add 1).pow 2))
    (show Real.sqrt y ^ 3 * (1 + Real.sqrt y) ^ 2 ≠ 0 by positivity)
  convert! (hasDerivAt_const y ((3 * F / (2 * (43 / 36))) / 2)).sub hg using 1
  norm_num [ddp1]
  field_simp
  ring

/-- The first scalar identity of (8) at level one. -/
theorem p1_ode (F : ℝ) {y : ℝ} (hy : 0 < y) :
    p1 F y + (y - 1) * dp1 F y = phi F y := by
  have hr := Real.sqrt_pos.mpr hy
  have he : y ^ (-(3 / 2 : ℝ)) = ((Real.sqrt y) ^ 3)⁻¹ := by
    rw [Real.rpow_neg hy.le, Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hy.le]
    norm_num
  simp only [p1, dp1, phi, he]
  generalize hs : Real.sqrt y = r at *
  have hu : r ^ 2 = y := hs ▸ Real.sq_sqrt hy.le
  rw [← hu]
  field_simp
  ring

/-- The second scalar identity of (8) at level one. -/
theorem h1_ode (F : ℝ) {y : ℝ} (hy : 0 < y) :
    h1 F y + (y - 1) * dh1 y = dp1 F y := by
  have hr := Real.sqrt_pos.mpr hy
  simp only [h1, dh1, dp1]
  generalize hs : Real.sqrt y = r at *
  have hu : r ^ 2 = y := hs ▸ Real.sq_sqrt hy.le
  rw [← hu]
  field_simp
  ring

theorem dh1_pos {y : ℝ} (hy : 0 < y) : 0 < dh1 y := by
  unfold dh1
  dsimp only
  positivity

theorem ddp1_pos {y : ℝ} (hy : 0 < y) : 0 < ddp1 y := by
  unfold ddp1
  dsimp only
  positivity

/-! ## Order properties of the fields and their derivatives -/

private theorem dh1_split {y : ℝ} (hy : 0 < y) :
    dh1 y = (1 / Real.sqrt y + 3 / Real.sqrt y ^ 2 + 1 / Real.sqrt y ^ 3) /
      (1 + Real.sqrt y) ^ 3 := by
  have hr := Real.sqrt_pos.mpr hy
  simp only [dh1]
  field_simp

private theorem ddp1_split {y : ℝ} (hy : 0 < y) :
    ddp1 y = (3 / Real.sqrt y ^ 5 + 9 / Real.sqrt y ^ 4 + 8 / Real.sqrt y ^ 3) /
      (2 * (1 + Real.sqrt y) ^ 3) := by
  have hr := Real.sqrt_pos.mpr hy
  simp only [ddp1]
  field_simp

theorem dh1_antitone : AntitoneOn dh1 (Set.Ioi 0) := by
  intro x hx y hy hxy
  change 0 < x at hx
  change 0 < y at hy
  rw [dh1_split hx, dh1_split hy]
  have hr := Real.sqrt_pos.mpr hx
  have hr' := Real.sqrt_pos.mpr hy
  have h := Real.sqrt_le_sqrt hxy
  gcongr

theorem ddp1_antitone : AntitoneOn ddp1 (Set.Ioi 0) := by
  intro x hx y hy hxy
  change 0 < x at hx
  change 0 < y at hy
  rw [ddp1_split hx, ddp1_split hy]
  have hr := Real.sqrt_pos.mpr hx
  have hr' := Real.sqrt_pos.mpr hy
  have h := Real.sqrt_le_sqrt hxy
  gcongr

theorem h1_monotone (F : ℝ) : MonotoneOn (h1 F) (Set.Ioi 0) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := dh1) (convex_Ioi _) ?_ ?_ ?_
  · exact fun _ hx => (h1_deriv F hx).continuousAt.continuousWithinAt
  · exact fun _ hx => (h1_deriv F (interior_subset hx)).hasDerivWithinAt
  · exact fun _ hx => (dh1_pos (interior_subset hx)).le

theorem dp1_monotone (F : ℝ) : MonotoneOn (dp1 F) (Set.Ioi 0) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := ddp1) (convex_Ioi _) ?_ ?_ ?_
  · exact fun _ hx => (dp1_deriv F hx).continuousAt.continuousWithinAt
  · exact fun _ hx => (dp1_deriv F (interior_subset hx)).hasDerivWithinAt
  · exact fun _ hx => (ddp1_pos (interior_subset hx)).le

theorem phi_deriv (F : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (phi F) ((-(3 / 2 : ℝ)) * y ^ (-(5 / 2 : ℝ)) +
      (3 * F / (2 * (43 / 36)))) y := by
  have hp := Real.hasDerivAt_rpow_const (x := y) (p := -(3 / 2 : ℝ)) (Or.inl hy.ne')
  have hc := (hasDerivAt_id' y).const_mul (3 * F / (2 * (43 / 36)))
  convert! (hp.add hc).sub_const (5 * F / 2) using 1
  rw [mul_one, show -(3 / 2 : ℝ) - 1 = -(5 / 2 : ℝ) by norm_num]

theorem phi_monotone (F : ℝ) (hF : 0.7789 < F) :
    MonotoneOn (phi F) (Set.Ici (3 / 2)) := by
  have hpos {y : ℝ} (hy : y ∈ Set.Ici (3 / 2 : ℝ)) : 0 < y :=
    lt_of_lt_of_le (by norm_num : (0 : ℝ) < 3 / 2) hy
  refine monotoneOn_of_hasDerivWithinAt_nonneg
    (f' := fun y => (-(3 / 2 : ℝ)) * y ^ (-(5 / 2 : ℝ)) + (3 * F / (2 * (43 / 36))))
    (convex_Ici _) ?_ ?_ ?_
  · exact fun _ hx => (phi_deriv F (hpos hx)).continuousAt.continuousWithinAt
  · exact fun _ hx => (phi_deriv F (hpos (interior_subset hx))).hasDerivWithinAt
  · intro y hy
    have hy' : (3 / 2 : ℝ) ≤ y := interior_subset hy
    have hu : y ^ (-(5 / 2 : ℝ)) ≤ 4 / 9 := by
      rw [Real.rpow_neg (by linarith : 0 ≤ y), ← one_div]
      have hpow : y ^ (2 : ℝ) ≤ y ^ (5 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      rw [Real.rpow_two] at hpow
      rw [div_le_iff₀ (by nlinarith : 0 < y ^ (5 / 2 : ℝ))]
      nlinarith
    have hc : 2 / 3 < 3 * F / (2 * (43 / 36)) := by
      rw [lt_div_iff₀ (by norm_num)]
      linarith
    linarith only [hu, hc]

end ConwaySloane.Three

end

end
