module

public import ThreeRays
public import ThreeSpatial
public import ThreePerturb

/-!
# Periodic cone identities

The three radial disintegrations are a sufficient version of the geometric
input in Section 4.1. Their simultaneous realization for actual periodic
Voronoi complexes is proved in ThreeDimensions.

The condition on empty spheres below has already been removed from the
quantization theorem by the generic approximation in ThreePerturb.
-/

@[expose] public section
noncomputable section

namespace ConwaySloane.Three

/-- At scale L the spatial law and the two boundary laws must use
the same edge measures. No lower bound is part of this proposition. -/
def HasConeDecomposition (M : UnitMotif) (L : ℝ) : Prop :=
  ∃ (n : ℕ) (E : Fin n → Patch 1), SpatialLaw M L E ∧ Nonempty (SignedCones E)

/-- The geometric statement used by ThreeComparison. -/
def PeriodicConeDecomposition : Prop :=
  ∀ M : UnitMotif, Simplicial M → ∀ L : ℝ, 0 < L → HasConeDecomposition M L

theorem HasConeDecomposition.transfer {M : UnitMotif} {L : ℝ}
    (h : HasConeDecomposition M L) (hL : 0 < L) :
    Nonempty (Transfer (L^2 * spatialJ M) ((M.sites.card : ℝ) / L^3)) := by
  obtain ⟨n, E, hlaw, ⟨D⟩⟩ := h
  obtain ⟨h0, h1, h2⟩ := spatial_moments hL hlaw
  exact ⟨⟨n, D.nt, D.nv, E, D.T, D.V, h0, h1, h2, D.edge, D.triangle⟩⟩

end ConwaySloane.Three
end
end
