module

public import DimensionThree
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Three moments of the radial cone distribution

Under the probability density 3t² on [0,1] the squared radial distance
is t²y. A cutoff δ in squared distance gives the parameter interval
from 0 to √(δ/y). All formulas include the endpoint δ = y.
-/

@[expose] public section
noncomputable section

open MeasureTheory

namespace ConwaySloane.Three

private theorem cone_primitive (r : ℝ) :
    (∫ t in (0 : ℝ)..r, 3 * t ^ 2) = r ^ 3 := by
  rw [intervalIntegral.integral_const_mul, integral_pow]
  norm_num
  ring

theorem cone_mass :
    (∫ t in (0 : ℝ)..1, (3 * t ^ 2) * (1 : ℝ)) = 1 := by
  simp only [mul_one, cone_primitive, one_pow]

theorem cone_y (y : ℝ) :
    (∫ t in (0 : ℝ)..1, (3 * t ^ 2) * (0 + t ^ 2 * (y - 0))) = (3/5) * y := by
  simp_rw [show ∀ t : ℝ, 3 * t ^ 2 * (0 + t ^ 2 * (y - 0)) = (3 * y) * t ^ 4 by
    intro t; ring]
  rw [intervalIntegral.integral_const_mul, integral_pow]
  norm_num
  ring

theorem cone_ball {δ y : ℝ} (hd : 0 < δ) (hy : δ ≤ y) :
    (∫ t in (0 : ℝ)..1, (3 * t ^ 2) * (if (0 + t ^ 2 * (y - 0)) ≤ δ then (1 : ℝ) else 0)) =
      δ ^ (3/2 : ℝ) * y ^ (-(3/2 : ℝ)) := by
  have hy0 := hd.trans_le hy
  let r := Real.sqrt (δ / y)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hr1 : r ≤ 1 := Real.sqrt_le_one.mpr ((div_le_one hy0).mpr hy)
  calc
    _ = ∫ t in (0 : ℝ)..1, (Set.Iic r).indicator (fun z => 3 * z ^ 2) t := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le zero_le_one] at ht
      have hiff : 0 + t ^ 2 * (y - 0) ≤ δ ↔ t ≤ r := by
        rw [zero_add, sub_zero, ← le_div_iff₀ hy0, Real.le_sqrt ht.1 (by positivity)]
      simp only [hiff, Set.indicator, Set.mem_Iic, mul_ite, mul_one, mul_zero]
    _ = r ^ 3 := by
      rw [intervalIntegral.integral_of_le zero_le_one, setIntegral_indicator measurableSet_Iic,
        Set.Ioc_inter_Iic, inf_eq_right.mpr hr1, ← intervalIntegral.integral_of_le hr, cone_primitive]
    _ = _ := by
      unfold r
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast (by positivity),
        show (1 / 2 : ℝ) * (↑(3 : ℕ) : ℝ) = 3 / 2 by norm_num,
        Real.div_rpow hd.le hy0.le, Real.rpow_neg hy0.le, div_eq_mul_inv]

end ConwaySloane.Three

end
end
