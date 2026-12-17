module

public import DimensionThree
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Exact normalization of the scalar integral in dimension three

The antiderivative uses the substitution t / (√2 (3 r + 4)), where
r = √(4/3 + t²/6). The double-angle formula identifies the value at t = 1.
-/

@[expose] public section

noncomputable section

open scoped Real

namespace ConwaySloane.Three

private def radius (t : ℝ) : ℝ := Real.sqrt (4 / 3 + t ^ 2 / 6)

private theorem radius_pos (t : ℝ) : 0 < radius t := by
  unfold radius
  positivity

private theorem radius_sq (t : ℝ) : radius t ^ 2 = 4 / 3 + t ^ 2 / 6 :=
  Real.sq_sqrt (by positivity)

private def arg (t : ℝ) : ℝ := t / (Real.sqrt 2 * (3 * radius t + 4))

private theorem radius_deriv (t : ℝ) :
    HasDerivAt radius (t / (6 * radius t)) t := by
  have h : HasDerivAt (fun x : ℝ => 4 / 3 + x ^ 2 / 6) (t / 3) t := by
    have h' := (((hasDerivAt_id' t).pow 2).div_const 6).const_add (4 / 3)
    norm_num only [Pi.pow_apply, Nat.cast_ofNat, pow_one, Nat.reduceSub, mul_one] at h'
    convert h' using 1
    ring
  have hs := h.sqrt (by positivity)
  rw [show t / (6 * radius t) = t / 3 / (2 * radius t) by ring]
  exact hs

private theorem arg_deriv (t : ℝ) :
    HasDerivAt arg (4 * (1 + radius t) /
      (radius t * Real.sqrt 2 * (3 * radius t + 4) ^ 2)) t := by
  have hr := radius_pos t
  have h := (((radius_deriv t).const_mul 3).add_const 4).const_mul (Real.sqrt 2)
  have he := (hasDerivAt_id' t).div h (by positivity)
  change HasDerivAt ((fun x : ℝ => x) / (fun y => Real.sqrt 2 * (3 * radius y + 4))) _ t
  convert he using 1
  field_simp
  nlinarith [radius_sq t]

private theorem arg_sq (t : ℝ) :
    1 + arg t ^ 2 = 12 * (1 + radius t) ^ 2 / (3 * radius t + 4) ^ 2 := by
  have hr := radius_pos t
  rw [arg, div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  field_simp
  nlinarith [radius_sq t]

private theorem primitive_deriv (t : ℝ) :
    HasDerivAt (fun x => 6 * Real.sqrt 2 * Real.arctan (arg x))
      (2 / (radius t * (1 + radius t))) t := by
  have hr := radius_pos t
  have h := (arg_deriv t).arctan.const_mul (6 * Real.sqrt 2)
  rw [arg_sq] at h
  convert h using 1
  field_simp
  norm_num

private theorem arg_one_sq : arg 1 ^ 2 = 1 / (59 + 24 * Real.sqrt 6) := by
  have he : radius 1 = Real.sqrt 6 / 2 := by
    unfold radius
    rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by positivity), div_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]
    norm_num
  rw [arg, he, div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_pow]
  congr 1
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]

private theorem cos_endpoint :
    Real.cos (2 * Real.arctan (arg 1)) = Real.cos (Real.arccos (1 / 3) - π / 3) := by
  have he : Real.sqrt (1 - (1 / 3 : ℝ) ^ 2) = 2 * Real.sqrt 2 / 3 := by
    rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by positivity), div_pow, div_pow, mul_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  rw [Real.cos_two_mul, Real.cos_arctan, div_pow, Real.sq_sqrt (by positivity),
    arg_one_sq, Real.cos_sub, Real.cos_arccos (by norm_num) (by norm_num),
    Real.cos_pi_div_three, Real.sin_arccos, he, Real.sin_pi_div_three,
    show 2 * Real.sqrt 2 / 3 * (Real.sqrt 3 / 2) = Real.sqrt 6 / 3 by
      rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      ring]
  field_simp
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]

private theorem endpoint :
    2 * Real.arctan (arg 1) = Real.arccos (1 / 3) - π / 3 := by
  have h₁ : 0 ≤ 2 * Real.arctan (arg 1) := by
    have hr := radius_pos 1
    exact mul_nonneg (by norm_num) (Real.arctan_nonneg.mpr (by unfold arg; positivity))
  have h₂ : 2 * Real.arctan (arg 1) ≤ π := by
    linarith [Real.arctan_lt_pi_div_two (arg 1)]
  have h₃ : 0 ≤ Real.arccos (1 / 3) - π / 3 := by
    have hpi := Real.pi_pos
    have h := Real.arccos_le_arccos (by norm_num : (1 / 3 : ℝ) ≤ 1 / 2)
    rw [← Real.cos_pi_div_three, Real.arccos_cos (by positivity) (by linarith)] at h
    exact sub_nonneg.mpr h
  have h₄ : Real.arccos (1 / 3) - π / 3 ≤ π := by
    linarith [Real.arccos_le_pi (1 / 3), Real.pi_pos]
  exact (Real.arccos_cos h₁ h₂).symm.trans
    ((congrArg Real.arccos cos_endpoint).trans (Real.arccos_cos h₃ h₄))

/-- The integral F in Section 5 equals √2 times the solid angle of a regular tetrahedron. -/
theorem integral_F :
    (∫ t in (0 : ℝ)..1, 2 / (Real.sqrt (4 / 3 + (3 / 2 - 4 / 3) * t ^ 2) *
      (1 + Real.sqrt (4 / 3 + (3 / 2 - 4 / 3) * t ^ 2)))) =
      Real.sqrt 2 * (3 * Real.arccos (1 / 3) - π) := by
  have hc : Continuous radius :=
    (continuous_const.add ((continuous_id.pow 2).div_const 6)).sqrt
  have hi : Continuous (fun t => 2 / (radius t * (1 + radius t))) :=
    continuous_const.div (hc.mul (continuous_const.add hc))
      (fun t => (mul_pos (radius_pos t) (add_pos zero_lt_one (radius_pos t))).ne')
  have hf := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => primitive_deriv t) (hi.intervalIntegrable (0 : ℝ) 1)
  have hs (t : ℝ) : Real.sqrt (4 / 3 + (3 / 2 - 4 / 3) * t ^ 2) = radius t := by
    unfold radius
    congr 1
    ring
  simp_rw [hs]
  rw [hf, show arg 0 = 0 by simp [arg], Real.arctan_zero, mul_zero, sub_zero,
    show 6 * Real.sqrt 2 * Real.arctan (arg 1) =
      3 * Real.sqrt 2 * (2 * Real.arctan (arg 1)) by ring, endpoint]
  ring

/-- Converting F to the power base in the original equation (4). -/
theorem integral_F_normalized :
    8 * 2 * Real.sqrt 2 * (∫ t in (0 : ℝ)..1,
      2 / (Real.sqrt (4 / 3 + (3 / 2 - 4 / 3) * t ^ 2) *
        (1 + Real.sqrt (4 / 3 + (3 / 2 - 4 / 3) * t ^ 2)))) / (4 * π / 3) =
      24 * (3 * Real.arccos (1 / 3) - π) / π := by
  rw [integral_F, ← mul_assoc, mul_assoc (8 * 2 : ℝ), ← sq,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  ring

/-! ## Rational bounds for the integral

The cubic and quintic truncations bracket arctan on the nonnegative axis.
We prove the two inequalities by checking the signs of the derivatives.
-/

private theorem arctan_cubic {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 / 3 ≤ Real.arctan x := by
  have hd (t : ℝ) :
      HasDerivAt (fun z => Real.arctan z - (z - z ^ 3 / 3))
        (1 / (1 + t ^ 2) - (1 - t ^ 2)) t := by
    have h := (Real.hasDerivAt_arctan t).fun_sub
      ((hasDerivAt_id' t).fun_sub (((hasDerivAt_id' t).fun_pow 3).div_const 3))
    convert h using 1
    norm_num
  have hm := monotone_of_hasDerivAt_nonneg hd (by
    intro t
    change (0 : ℝ) ≤ 1 / (1 + t ^ 2) - (1 - t ^ 2)
    field_simp
    nlinarith [sq_nonneg (t ^ 2)])
  simpa only [Real.arctan_zero, zero_pow (by decide : (3 : ℕ) ≠ 0), zero_div,
    sub_zero, sub_nonneg] using hm hx

private theorem arctan_quintic {x : ℝ} (hx : 0 ≤ x) :
    Real.arctan x ≤ x - x ^ 3 / 3 + x ^ 5 / 5 := by
  have hd (t : ℝ) :
      HasDerivAt (fun z => (z - z ^ 3 / 3 + z ^ 5 / 5) - Real.arctan z)
        ((1 - t ^ 2 + t ^ 4) - 1 / (1 + t ^ 2)) t := by
    have h := (((hasDerivAt_id' t).fun_sub (((hasDerivAt_id' t).fun_pow 3).div_const 3)).fun_add
      (((hasDerivAt_id' t).fun_pow 5).div_const 5)).fun_sub (Real.hasDerivAt_arctan t)
    convert h using 1
    norm_num
  have hm := monotone_of_hasDerivAt_nonneg hd (by
    intro t
    change (0 : ℝ) ≤ (1 - t ^ 2 + t ^ 4) - 1 / (1 + t ^ 2)
    field_simp
    nlinarith [sq_nonneg (t ^ 3)])
  simpa only [Real.arctan_zero, zero_pow (by decide : (3 : ℕ) ≠ 0),
    zero_pow (by decide : (5 : ℕ) ≠ 0), zero_div, sub_zero, add_zero, sub_nonneg] using hm hx

private theorem arg_one_bounds : 0.09214036 < arg 1 ∧ arg 1 < 0.09214037 := by
  have hr := radius_pos 1
  have ha : 0 ≤ arg 1 := by unfold arg; positivity
  have hl : 2.44948974 < Real.sqrt 6 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hu : Real.sqrt 6 < 2.44948975 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  rw [← sq_lt_sq₀ (by norm_num : (0 : ℝ) ≤ 0.09214036) ha,
    ← sq_lt_sq₀ ha (by norm_num : (0 : ℝ) ≤ 0.09214037), arg_one_sq,
    lt_div_iff₀ (by positivity), div_lt_iff₀ (by positivity)]
  constructor <;> linarith

/-- A direct evaluation of the solid-angle formula with rational endpoints. -/
theorem F_bounds_tight :
    0.77962 < Real.sqrt 2 * (3 * Real.arccos (1 / 3) - π) ∧
    Real.sqrt 2 * (3 * Real.arccos (1 / 3) - π) < 0.77964 := by
  have he : Real.sqrt 2 * (3 * Real.arccos (1 / 3) - π) =
      6 * Real.sqrt 2 * Real.arctan (arg 1) := by
    rw [show 6 * Real.sqrt 2 * Real.arctan (arg 1) =
      3 * Real.sqrt 2 * (2 * Real.arctan (arg 1)) by ring, endpoint]
    ring
  rw [he]
  obtain ⟨hl, hu⟩ := arg_one_bounds
  have hl₂ : 1.41421356 < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hu₂ : Real.sqrt 2 < 1.41421357 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have ha : 0 < arg 1 := lt_trans (by norm_num) hl
  constructor
  · have hlo := (arctan_cubic (by norm_num : (0 : ℝ) ≤ 0.09214036)).trans
      (Real.arctan_le_arctan_iff.mpr hl.le)
    exact lt_of_lt_of_le (by norm_num) (mul_le_mul
      (mul_le_mul_of_nonneg_left hl₂.le (by norm_num : (0 : ℝ) ≤ 6)) hlo
      (by norm_num) (by positivity))
  · have hup := (Real.arctan_le_arctan_iff.mpr hu.le).trans
      (arctan_quintic (by norm_num : (0 : ℝ) ≤ 0.09214037))
    exact lt_of_le_of_lt (mul_le_mul
      (mul_le_mul_of_nonneg_left hu₂.le (by norm_num : (0 : ℝ) ≤ 6)) hup
      (Real.arctan_nonneg.mpr ha.le) (by norm_num)) (by norm_num)

/-- The enclosure used in Section 5. -/
theorem F_bounds :
    0.7789 < Real.sqrt 2 * (3 * Real.arccos (1 / 3) - π) ∧
    Real.sqrt 2 * (3 * Real.arccos (1 / 3) - π) < 0.7811 :=
  ⟨lt_trans (by norm_num) F_bounds_tight.1, lt_trans F_bounds_tight.2 (by norm_num)⟩

end ConwaySloane.Three

end

end
