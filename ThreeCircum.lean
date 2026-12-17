module

public import ThreeVF

/-!
# Circumgeometry of periodic Delaunay faces

The face incidence theorem gives affine independence of the sites.
An enumeration makes the face into a Euclidean simplex. Its circumcenter
and the orthogonal complement of its direction space describe the flat
of equidistant points.
-/

@[expose] public section
noncomputable section

namespace ConwaySloane.Three.VF

variable {M : UnitMotif} {k : ℕ}

/-- An enumeration of the sites of a face. -/
def enum (F : VF M k) : Fin (k + 1) ≃ ↥F.B :=
  (Fintype.equivFinOfCardEq ((Fintype.card_coe _).trans F.card)).symm

/-- The unscaled Euclidean Delaunay simplex. -/
def geom (F : VF M k) : Affine.Simplex ℝ Vec k where
  points i := M.vec (F.enum i)
  independent := by
    have ha := incident_affineIndependent F.good F.B F.nonempty F.meet
    have hb := ((WithLp.linearEquiv 2 ℝ (Point 3)).symm.toAffineEquiv.affineIndependent_iff).mpr ha
    exact hb.comp_embedding F.enum.toEmbedding

theorem geom_range (F : VF M k) :
    Set.range F.geom.points = M.vec '' (F.B : Set M.Index) := by
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨(F.enum i).val, (F.enum i).property, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨i, hi⟩ := F.enum.surjective ⟨p, hp⟩
    exact ⟨i, show M.vec (F.enum i) = M.vec p by rw [hi]⟩

def o (F : VF M k) : Vec := F.geom.circumcenter

def rad (F : VF M k) : ℝ := F.geom.circumradius ^ 2

def vol (F : VF M k) : ℝ := F.geom.volume

def space (F : VF M k) : Submodule ℝ Vec := (vectorSpan ℝ (Set.range F.geom.points))ᗮ

theorem dim_space (F : VF M k) : Module.finrank ℝ F.space = 3 - k := by
  have hc := (vectorSpan ℝ (Set.range F.geom.points)).finrank_add_finrank_orthogonal
  rw [F.geom.independent.finrank_vectorSpan (Fintype.card_fin _),
    show Module.finrank ℝ Vec = 3 by simp [Vec]] at hc
  unfold space
  omega

theorem dist_sq (F : VF M k) {p : M.Index} (hp : p ∈ F.B) :
    ‖M.vec p - F.o‖ ^ 2 = F.rad := by
  have hv : M.vec p ∈ Set.range F.geom.points := F.geom_range.symm ▸ Set.mem_image_of_mem _ hp
  obtain ⟨i, hi⟩ := hv
  rw [← hi, ← dist_eq_norm, o, F.geom.dist_circumcenter_eq_circumradius, rad]

theorem vec_sub_o_mem (F : VF M k) {p : M.Index} (hp : p ∈ F.B) :
    M.vec p - F.o ∈ F.spaceᗮ := by
  have hv : M.vec p ∈ Set.range F.geom.points := by
    rw [F.geom_range]
    exact Set.mem_image_of_mem _ hp
  rw [space, Submodule.orthogonal_orthogonal, ← direction_affineSpan]
  exact AffineSubspace.vsub_mem_direction (mem_affineSpan ℝ hv) F.geom.circumcenter_mem_affineSpan

theorem in_space_iff (F : VF M k) (x : Vec) :
    x ∈ F.space ↔ ∀ p ∈ F.B, inner ℝ (M.vec p - F.o) x = 0 := by
  constructor
  · intro hx p hp
    exact (F.space.mem_orthogonal' _).mp (F.vec_sub_o_mem hp) x hx
  · intro h
    obtain ⟨p, hp⟩ := F.nonempty
    rw [space, F.geom_range, vectorSpan_eq_span_vsub_set_right ℝ
      (show M.vec p ∈ M.vec '' (F.B : Set M.Index) from Set.mem_image_of_mem _ hp),
      Submodule.mem_orthogonal]
    intro u hu
    induction hu using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨_, ⟨q, hq, rfl⟩, rfl⟩ := hu
      change inner ℝ (M.vec q - M.vec p) x = 0
      rw [← sub_sub_sub_cancel_right (M.vec q) (M.vec p) F.o,
        inner_sub_left, h q hq, h p hp, sub_zero]
    | zero => exact inner_zero_left _
    | add a b _ _ ha hb => rw [inner_add_left, ha, hb, add_zero]
    | smul c u _ hu => rw [real_inner_smul_left, hu, mul_zero]

end ConwaySloane.Three.VF
end
end
