module

public import DimensionThree
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Volume of a scaled squared-distance ball

The cube and the quantization error use product Lebesgue measure on
coordinate functions. The map to Euclidean space preserves this measure
and turns the sum of squared coordinate differences into distance squared.
-/

@[expose] public section
noncomputable section

open MeasureTheory

namespace ConwaySloane.Three

private theorem ball_volume_ennreal {L δ : ℝ} (hL : 0 < L) (hd : 0 < δ) (p : Point 3) :
    volume {x : Point 3 | L ^ 2 * sqDist x p ≤ δ} =
      ENNReal.ofReal (Real.sqrt δ / L) ^ 3 * ENNReal.ofReal (Real.pi * 4 / 3) := by
  have he : {x : Point 3 | L ^ 2 * sqDist x p ≤ δ} =
      WithLp.toLp 2 ⁻¹' Metric.closedBall (WithLp.toLp 2 p) (Real.sqrt δ / L) := by
    ext x
    have hs : dist (WithLp.toLp 2 x) (WithLp.toLp 2 p) ^ 2 = sqDist x p := by
      rw [EuclideanSpace.dist_sq_eq]
      simp only [Real.dist_eq, sq_abs, sqDist]
    rw [Set.mem_ofPred, Set.mem_preimage, Metric.mem_closedBall, le_div_iff₀ hL,
      Real.le_sqrt (mul_nonneg dist_nonneg hL.le) hd.le, mul_pow, hs, mul_comm]
  rw [he, (PiLp.volume_preserving_toLp (Fin 3)).measure_preimage
    Metric.isClosed_closedBall.measurableSet.nullMeasurableSet,
    EuclideanSpace.volume_closedBall_fin_three]

/-- Three-dimensional volume of the ball of radius √δ / L. -/
theorem ball_volume {L δ : ℝ} (hL : 0 < L) (hd : 0 < δ) (p : Point 3) :
    (volume {x : Point 3 | L ^ 2 * sqDist x p ≤ δ}).toReal =
      (4 * Real.pi / 3) * δ ^ (3 / 2 : ℝ) / L ^ 3 := by
  have hs : Real.sqrt δ ^ 3 = δ ^ (3 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hd.le]
    norm_num
  rw [ball_volume_ennreal hL hd p, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity),
    div_pow, hs]
  ring

theorem ball_finite {L δ : ℝ} (hL : 0 < L) (hd : 0 < δ) (p : Point 3) :
    volume {x : Point 3 | L ^ 2 * sqDist x p ≤ δ} ≠ ⊤ := by
  rw [ball_volume_ennreal hL hd p]
  exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top

end ConwaySloane.Three
end
end
