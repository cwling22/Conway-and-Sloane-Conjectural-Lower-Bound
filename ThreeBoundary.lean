module

public import ThreePatch
public import ThreeOmitted

/-!
# Boundary averages for the signed cone formula

At a triangle the common measure on the dual segment can be integrated
after summing the three incident terms. At a tetrahedron it is a single
weighted point mass.
-/

@[expose] public section
noncomputable section

open MeasureTheory

namespace ConwaySloane.Three.VF

variable {M : UnitMotif}

/-- Combine the three contributions along the dual segment of a triangle. -/
theorem avg_polygon (T : VF M 2) {L : ℝ} (hL : 0 < L)
    (g : ℝ → ℝ → ℝ → ℝ) (hg : RadialTest g) :
    (∑ v : ↥T.B, (T.simplex hL).l (point L v.val) *
      T.avg L (coneAvg 2 (g ((T.down v).sVal hL) (L^2 * (T.down v).rad))
        (L^2 * (T.down v).rad))) =
      ∫ y, (T.opposite hL).sum 2 g y ∂(T.patch hL).μ := by
  have hi (v : ↥T.B) : Integrable
      (coneAvg 2 (g ((T.down v).sVal hL) (L^2 * (T.down v).rad)) (L^2 * (T.down v).rad))
      (T.patch hL).μ := by
    have hr : 0 < L^2 * (T.down v).rad :=
      mul_pos (pow_pos hL _) (T.down v).rad_pos
    have he : L^2 * (T.down v).rad ≤ (T.patch hL).T.r := by
      rw [← simplex_r _ hL, patch_T]
      apply Simplex.radius_le
      rw [← T.erase_eq_down v hL]
      exact Finset.erase_subset _ _
    exact cone_test_integrable (T.patch hL) hr he g hg _
  simp_rw [T.opposite_sum hL 2 g]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun v _ => ?_
    rw [T.avg_patch_ae hL _ (hi v).aestronglyMeasurable, integral_const_mul]
  · exact fun v _ => (hi v).const_mul _

/-- Combine the four contributions at the dual point of a tetrahedron. -/
theorem avg_segment (T : VF M 3) {L : ℝ} (hL : 0 < L)
    (g : ℝ → ℝ → ℝ → ℝ) :
    (∑ v : ↥T.B, (T.simplex hL).l (point L v.val) *
      T.avg L (coneAvg 1 (g ((T.down v).sVal hL) (L^2 * (T.down v).rad))
        (L^2 * (T.down v).rad))) =
      (T.vertex hL).weight * (T.opposite hL).sum 1 g (T.vertex hL).T.r := by
  rw [T.opposite_sum hL 1 g, Finset.mul_sum, vertex_T, simplex_r]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [T.avg_vertex hL, mul_left_comm]

end ConwaySloane.Three.VF
end
end
