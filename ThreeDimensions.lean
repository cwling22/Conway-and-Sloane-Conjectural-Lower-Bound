module

public import ThreeAssemble
public import ThreeAverageTest
public import ThreeBoundary
public import ThreeFaceTransfer
public import ThreeSiteAverage
public import ThreeMeasurable
public import ThreeComparison

/-!
# Conway–Sloane in dimension three

The weighted faces of a periodic motif satisfy the spatial law and
both signed boundary laws. The resulting comparison holds for all
finite nonempty codebooks, hence also for the high-rate coefficient.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter
open scoped Real Topology

namespace ConwaySloane
namespace Three

open VF

private theorem edge_sum {M : UnitMotif} (T : VF M 1) {L : ℝ} (hL : 0 < L) :
    (∑ v : ↥T.B, (T.simplex hL).l (point L v.val)) = 1 := by
  have he := (T.simplex hL).unit
  rw [simplex_B, Finset.sum_image (point_inj hL).injOn, ← Finset.sum_coe_sort] at he
  exact he

/-- Simultaneous construction of all dual-face measures on the periodic complex. -/
theorem periodicConeDecomposition : PeriodicConeDecomposition := by
  intro M hs L hL
  apply assemble_faces M hL
  · intro g hg
    have hu := sum_avg_cones M 0 (by decide) hL (fun _ _ => g) (fun _ => by
      obtain ⟨d,u,v,ha,hb,he⟩ := hg
      exact ⟨d,u,v,ha.continuousOn,hb.continuousOn,he⟩)
    rw [← sum_avg_site hs L g hg]
    refine hu.trans ?_
    refine Finset.sum_congr rfl fun T _ => ?_
    simp only [rad_zero, mul_zero, Nat.sub_zero]
    rw [← Finset.sum_mul, edge_sum T.val hL, one_mul]
    exact T.val.avg_patch hL _ (cone_spatial_measurable g hg)
  · intro g hg
    have hu := sum_avg_cones M 1 (by decide) hL g (fun F => F.regular_test hL g hg)
    refine Eq.trans ?_ (hu.trans ?_)
    · exact Finset.sum_congr rfl fun F _ => (F.val.testAvg_patch hL g hg).symm
    · exact Finset.sum_congr rfl fun T _ => T.val.avg_polygon hL g hg
  · intro g hg
    have hu := sum_avg_cones M 2 (by decide) hL g (fun F => F.regular_test hL g hg)
    refine Eq.trans ?_ (hu.trans ?_)
    · exact Finset.sum_congr rfl fun T _ => (T.val.testAvg_patch hL g hg).symm
    · exact Finset.sum_congr rfl fun V _ => V.val.avg_segment hL g

end Three

/-- Equation (4) of Conway and Sloane holds at dimension three. -/
theorem conjectureThree : ConjectureThree :=
  Three.conjectureThree_of_geometry Three.periodicConeDecomposition

theorem lowerBound_three_le_G : lowerBound 3 ≤ G 3 := conjectureThree

/-- Every finite nonempty codebook satisfies the inequality. -/
theorem lowerBound_three_le_nsm (C : Codebook 3) : lowerBound 3 ≤ nsm C :=
  conjectureThree_iff_codebooks.mp conjectureThree C

/-- The lower bound at every positive output budget. -/
theorem lowerBound_three_le_scaledOptimal (N : ℕ) (hN : 0 < N) :
    lowerBound 3 ≤ scaledOptimal 3 N :=
  conjectureThree_iff_budgets.mp conjectureThree N hN

/-- Assignments may have different cell volumes and shapes. -/
theorem three_dimensional_assignment (C : Codebook 3) (q : Point 3 → Point 3)
    (hq : Measurable q) (hC : ∀ᵐ x ∂volume.restrict (cube 3), q x ∈ C.sites) :
    lowerBound 3 ≤ (C.sites.card : ℝ) ^ (2 / (3 : ℝ)) *
      ((∫ x in cube 3, sqDist x (q x)) / 3) :=
  conjectureThree_iff_assignments.mp conjectureThree C q hq hC

/-- The output budget tends to infinity at the fixed dimension three. -/
theorem three_dimensional_limit :
    Tendsto (fun m : ℕ => (m : ℝ) ^ (2 / (3 : ℝ)) * optimalMSE 3 m) atTop (𝓝 (G 3)) ∧
      lowerBound 3 ≤ G 3 := by
  refine ⟨?_, conjectureThree⟩
  have he : scaledOptimal 3 = fun m : ℕ => (m : ℝ) ^ (2 / (3 : ℝ)) * optimalMSE 3 m := by
    funext m
    simp only [scaledOptimal, Nat.cast_ofNat]
  rw [← he]
  exact tendsto_scaledOptimal (by decide)

/-- The exact per-coordinate bound. -/
theorem three_dimensional_bound :
    43 / 1440 * (24 * (3 * Real.arccos (1 / 3) - π) / π) ^ (2 / (3 : ℝ)) ≤ G 3 := by
  rw [← lowerBound_three_closed]
  exact conjectureThree

end ConwaySloane
end
end

