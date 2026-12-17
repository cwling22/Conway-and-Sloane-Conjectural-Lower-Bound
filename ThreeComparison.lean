module

public import ThreeGeometry

/-!
# The three-dimensional inequality from the periodic geometric decomposition

This implication uses the explicit Section 5 fields, without an
asymptotic hypothesis or the numerical certificate from later sections.
-/

@[expose] public section
noncomputable section

namespace ConwaySloane.Three

theorem periodic_bound (geometry : PeriodicConeDecomposition)
    (M : UnitMotif) (hs : Simplicial M) :
    3 * lowerBound 3 ≤ periodicQ M := by
  obtain ⟨L, hL, hJ, hQ⟩ := choose_scale M
  obtain ⟨D⟩ := (geometry M hs L hL).transfer hL
  exact (D.normalized (by positivity) hJ).trans_eq hQ

/-- The nonasymptotic inequality for the original unrestricted infimum. -/
theorem conjectureThree_of_geometry (geometry : PeriodicConeDecomposition) :
    ConjectureThree := by
  have h := G_bound_of_simplicial (periodic_bound geometry)
  exact le_of_mul_le_mul_left h (by norm_num : (0 : ℝ) < 3)

end ConwaySloane.Three
end
end
