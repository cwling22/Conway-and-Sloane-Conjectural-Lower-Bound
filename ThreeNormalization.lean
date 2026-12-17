module

public import ThreeBase

/-!
# Rescaling the angular factor to equation (4)

The angular integral uses the unit ball of volume 4π/3. Its normalization
introduces a factor of 16√2 whose two-thirds power is exactly 8.
-/

@[expose] public section
noncomputable section

open scoped Real

namespace ConwaySloane.Three

private theorem scale_rpow : (16 * Real.sqrt 2) ^ (2 / (3 : ℝ)) = 8 := by
  have hs : (16 * Real.sqrt 2) ^ 2 = (8 : ℝ) ^ 3 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  rw [show (2 / (3 : ℝ)) = ↑(2 : ℕ) * (1 / (3 : ℝ)) by norm_num,
    Real.rpow_natCast_mul (by positivity), hs,
    ← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 8)]
  norm_num

/-- The angular factor and the sphere-volume normalization give exactly
three times the per-coordinate lower bound in dimension three. -/
theorem normalized_eq :
    3 * lowerBound 3 = (3/5) * (43/36) * (F0 / (4 * π / 3)) ^ (2 / (3 : ℝ)) := by
  have hbase : 24 * (3 * Real.arccos (1 / 3) - π) / π =
      16 * Real.sqrt 2 * (F0 / (4 * π / 3)) := by
    rw [← integral_F_normalized, integral_F]
    unfold F0
    ring
  have hF : 0 ≤ F0 / (4 * π / 3) := div_nonneg F0_pos.le (by positivity)
  rw [lowerBound_three_closed, hbase, Real.mul_rpow (by positivity) hF, scale_rpow]
  ring

/-- A lower estimate on the scaled volume yields the desired lower
estimate on the total squared error. -/
theorem normalized_lower {l : ℝ} (hl : 0 ≤ l) (h : F0 ≤ l * (4 * π / 3)) :
    3 * lowerBound 3 ≤ l ^ (2 / (3 : ℝ)) * (3/5 * (43/36)) := by
  have hvol : 0 < 4 * π / 3 := by positivity
  rw [normalized_eq, mul_comm]
  exact mul_le_mul
    (Real.rpow_le_rpow (div_nonneg F0_pos.le hvol.le) ((div_le_iff₀ hvol).mpr h)
      (by norm_num)) le_rfl (by norm_num) (Real.rpow_nonneg hl _)

end ConwaySloane.Three
end
end
