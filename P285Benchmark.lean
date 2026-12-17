module

public import DimensionThree
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Rational enclosure of the tetrahedral benchmark

For equation (1) we enclose arcsin(1/3) by monotonicity of sine.
Its eight-term alternating expansion controls both endpoints.
Cubing the positive quantities removes the final real exponent.
-/

@[expose] public section
noncomputable section

open scoped Real
namespace ConwaySloane.Paper285

private theorem asin_lo : 0.339836909454121937 < Real.arcsin (1/3) := by
  apply (Real.lt_arcsin_iff_sin_lt (by constructor <;> linarith [Real.pi_gt_three])
    (by constructor <;> norm_num)).mpr
  have hh := (abs_le.mp (Real.abs_sin_sub_sum_range_le
    (r := 0.339836909454121937) (by norm_num) 8)).2
  norm_num [Finset.sum_range_succ, Nat.factorial] at hh
  linarith only [hh]

private theorem asin_hi : Real.arcsin (1/3) < 0.339836909454121938 := by
  apply (Real.arcsin_lt_iff_lt_sin (by constructor <;> norm_num)
    (by constructor <;> linarith [Real.pi_gt_three])).mpr
  have hh := (abs_le.mp (Real.abs_sin_sub_sum_range_le
    (r := 0.339836909454121938) (by norm_num) 8)).1
  norm_num [Finset.sum_range_succ, Nat.factorial] at hh
  linarith only [hh]

theorem benchmark_bounds :
    0.2336249541074657 < 3 * lowerBound 3 ∧
    3 * lowerBound 3 < 0.2336249541074659 := by
  let z := 24 * (3 * Real.arccos (1/3) - π) / π
  have h1 : 4.2115117462037234 < z := by
    apply (lt_div_iff₀ Real.pi_pos).mpr
    rw [Real.arccos]
    linarith only [asin_hi, Real.pi_gt_d20]
  have h2 : z < 4.2115117462037235 := by
    apply (div_lt_iff₀ Real.pi_pos).mpr
    rw [Real.arccos]
    linarith only [asin_lo, Real.pi_lt_d20]
  have hz : 0 < z := lt_trans (by norm_num) h1
  have hc : (3 * lowerBound 3)^3 = (3 * (43/1440:ℝ))^3 * z^2 := by
    rw [lowerBound_three_closed, ← mul_assoc, mul_pow]
    change _ * (z ^ (2/3:ℝ))^3 = _
    rw [← Real.rpow_mul_natCast hz.le, show (2/3:ℝ) * (3:ℕ) = (2:ℕ) by norm_num,
      Real.rpow_natCast]
  constructor
  · have hb : 0 ≤ 3 * lowerBound 3 := by
      rw [lowerBound_three_closed]
      change 0 ≤ 3 * ((43/1440:ℝ) * z ^ (2/3:ℝ))
      positivity
    apply lt_of_pow_lt_pow_left₀ 3 hb
    rw [hc]
    exact lt_trans (by norm_num) (mul_lt_mul_of_pos_left
      (pow_lt_pow_left₀ h1 (by norm_num) (by decide : (2:ℕ) ≠ 0)) (by norm_num))
  · apply lt_of_pow_lt_pow_left₀ 3 (by norm_num)
    rw [hc]
    exact lt_trans (mul_lt_mul_of_pos_left
      (pow_lt_pow_left₀ h2 hz.le (by decide : (2:ℕ) ≠ 0)) (by norm_num)) (by norm_num)

theorem first_margin : 3 * lowerBound 3 + 0.00000015113 < 0.233625105239890206 := by
  linarith only [benchmark_bounds.2]

theorem strict_comparison : 3 * lowerBound 3 < 0.23364143 := by
  linarith only [benchmark_bounds.2]

end ConwaySloane.Paper285
end
end
