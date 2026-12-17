module

public import ThreeGeometry
public import ThreePatch
public import ThreeOrbits
public import ThreeOmitted

/-!
# Assembling a cone decomposition from periodic face representatives

Each dimension uses a single enumeration of its translation classes.
In particular, the same edge patches occur in the spatial and polygon
identities, and the same triangle patches in the two boundary identities.
-/

@[expose] public section
noncomputable section

open MeasureTheory

namespace ConwaySloane.Three.VF

/-- Reindex the three cone identities by finite ordinals, preserving
the weighted patches and all their signed opposite-face data. -/
theorem assemble_faces (M : UnitMotif) {L : ℝ} (hL : 0 < L)
    (spatial : ∀ g : ℝ → ℝ, (∃ (d : ℝ) (u v : ℝ → ℝ), Continuous u ∧ Continuous v ∧
        ∀ z, g z = if z ≤ d then u z else v z) →
      (∫ x in cube 3, g (L^2 * periodicError M x)) =
        ∑ F : Rep M 1, ∫ y, coneAvg 3 g 0 y ∂(F.val.patch hL).μ)
    (polygon : ∀ g, RadialTest g →
      (∑ F : Rep M 1, (F.val.patch hL).eval g) =
        ∑ T : Rep M 2, ∫ y, (T.val.opposite hL).sum 2 g y ∂(T.val.patch hL).μ)
    (segment : ∀ g, RadialTest g →
      (∑ T : Rep M 2, (T.val.patch hL).eval g) =
        ∑ V : Rep M 3, (V.val.vertex hL).weight *
          (V.val.opposite hL).sum 1 g (V.val.vertex hL).T.r) :
    HasConeDecomposition M L := by
  let e := (Fintype.equivFin (Rep M 1)).symm
  let t := (Fintype.equivFin (Rep M 2)).symm
  let v := (Fintype.equivFin (Rep M 3)).symm
  let E := fun i => (e i).val.patch hL
  let T := fun i => (t i).val.patch hL
  let V := fun i => (v i).val.vertex hL
  refine ⟨_, E, ?_, ⟨⟨_, _, T, V, fun i => (t i).val.opposite hL,
    fun i => (v i).val.opposite hL, ?_, ?_⟩⟩⟩
  · intro g hg
    rw [spatial g hg]
    exact (Fintype.sum_equiv e _ _ (fun _ => rfl)).symm
  · intro g hg
    refine Eq.trans ?_ ((polygon g hg).trans ?_)
    · exact Fintype.sum_equiv e _ _ fun _ => rfl
    · exact (Fintype.sum_equiv t _ _ fun _ => rfl).symm
  · intro g hg
    refine Eq.trans ?_ ((segment g hg).trans ?_)
    · exact Fintype.sum_equiv t _ _ fun _ => rfl
    · exact (Fintype.sum_equiv v _ _ fun _ => rfl).symm

end ConwaySloane.Three.VF
end
end
