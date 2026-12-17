module

public import ThreeCircum

/-!
# Unit conormals and signed heights on the dual facets
-/

@[expose] public section
noncomputable section

namespace ConwaySloane.Three.VF

variable {M : UnitMotif} {k : ℕ}

/-- The component of the new vertex displacement normal to the old simplex. -/
def footVec (F : VF M k) (v : F.Next) : F.space :=
  F.space.orthogonalProjectionOnto (M.vec v.val - F.o)

/-- The outward unit conormal to the new dual face in the old one. -/
def unitVec (F : VF M k) (v : F.Next) : F.space := ‖F.footVec v‖⁻¹ • F.footVec v

/-- Signed displacement between circumcenters along the outward conormal. -/
def height (F : VF M k) (v : F.Next) : ℝ :=
  inner ℝ (F.unitVec v).val ((F.up v).o - F.o)

end ConwaySloane.Three.VF
end
end
