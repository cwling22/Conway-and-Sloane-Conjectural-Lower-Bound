module

public import ThreeCircum

/-!
# Geometry of a periodic Voronoi face

A common point of the cells is equidistant from the defining sites.
Its projection onto their affine span is the circumcenter, so the common
cell lies in the perpendicular flat through the circumcenter.
-/

@[expose] public section
noncomputable section

open EuclideanGeometry

namespace ConwaySloane.Three.VF

variable {M : UnitMotif} {k : ℕ}

theorem eu_sqDist (x y : Point 3) : ‖eu x - eu y‖^2 = sqDist x y := by
  rw [EuclideanSpace.real_norm_sq_eq]
  rfl

theorem dual_nonempty (F : VF M k) : F.dual.Nonempty := by
  obtain ⟨x, hx⟩ := F.meet
  exact ⟨eu x, hx⟩

theorem dual_compact (F : VF M k) : IsCompact F.dual := by
  obtain ⟨p, hp⟩ := F.nonempty
  have hc : Continuous eu := PiLp.continuous_toLp 2 _
  refine ((cell_compact M p).image hc).of_isClosed_subset ?_ ?_
  · unfold dual
    rw [Set.ofPred_forall]
    refine isClosed_iInter fun q => ?_
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun _ => (cell_closed M q).preimage (PiLp.continuous_ofLp 2 _)
  · intro x hx
    exact ⟨x.ofLp, hx p hp, rfl⟩

private theorem dual_dist_eq (F : VF M k) {x : Vec} (hx : x ∈ F.dual)
    {p : M.Index} (hp : p ∈ F.B) :
    ∀ i, dist (F.geom.points i) x = ‖x - M.vec p‖ := by
  intro i
  rw [dist_comm, dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
  change ‖eu x.ofLp - eu (M.site (F.enum i))‖^2 = ‖eu x.ofLp - eu (M.site p)‖^2
  rw [eu_sqDist, eu_sqDist]
  exact (hx _ (F.enum i).property).trans (hx p hp).symm

theorem equidistant_in_space (F : VF M k) {x : Vec} {r : ℝ}
    (h : ∀ p ∈ F.B, ‖M.vec p - x‖^2 = r) : x - F.o ∈ F.space := by
  have heq : ∀ i, dist (F.geom.points i) x = Real.sqrt r := by
    intro i
    rw [dist_eq_norm, ← h _ (F.enum i).property, Real.sqrt_sq (norm_nonneg _)]
    rfl
  have he := F.geom.orthogonalProjection_eq_circumcenter_of_dist_eq heq
  rw [Affine.Simplex.orthogonalProjectionSpan, coe_orthogonalProjection_eq_iff_mem,
    direction_affineSpan] at he
  exact he.2

theorem dual_in_space (F : VF M k) {x : Vec} (hx : x ∈ F.dual) :
    x - F.o ∈ F.space := by
  apply F.equidistant_in_space (r := periodicError M x.ofLp)
  intro p hp
  rw [norm_sub_rev]
  exact (eu_sqDist x.ofLp (M.site p)).trans (hx p hp)

theorem dual_norm (F : VF M k) {x : Vec} (hx : x ∈ F.dual)
    {p : M.Index} (hp : p ∈ F.B) :
    ‖x - M.vec p‖^2 = F.rad + ‖x - F.o‖^2 := by
  have he := F.dual_dist_eq hx hp
  have h := F.geom.dist_circumcenter_sq_eq_sq_sub_circumradius he
    (F.geom.orthogonalProjection_eq_circumcenter_of_dist_eq he)
  rw [dist_eq_norm] at h
  unfold rad o
  rw [sq, sq, sq]
  linarith only [h]

end ConwaySloane.Three.VF
end
end
