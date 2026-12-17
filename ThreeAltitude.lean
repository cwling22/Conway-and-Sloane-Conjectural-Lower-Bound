module

public import ThreeFeet
import Mathlib.Geometry.Euclidean.Volume.MeasureSimplex
import Mathlib.Analysis.Convex.Combination

/-!
# Normal component, simplex height and volume

The new vertex projects onto the affine span of the old simplex.
The residual equals the projection of its displacement from the old
circumcenter to the normal space. Its length is the simplex altitude.
-/

@[expose] public section
noncomputable section

open EuclideanGeometry

namespace ConwaySloane.Three.VF

variable {M : UnitMotif} {k : ℕ}

private theorem opposite_range (F : VF M k) (v : F.Next) :
    ∃ i, (F.up v).geom.points i = M.vec v.val ∧
      Set.range ((F.up v).geom.faceOpposite i).points = Set.range F.geom.points := by
  let w : ↥(F.up v).B := ⟨v.val, Finset.mem_insert_self _ _⟩
  obtain ⟨i, hi⟩ := (F.up v).enum.surjective w
  refine ⟨i, ?_, ?_⟩
  · change M.vec ((F.up v).enum i).val = _
    rw [hi]
  · rw [Affine.Simplex.range_faceOpposite_points, F.geom_range]
    ext x
    constructor
    · rintro ⟨j, hj, rfl⟩
      have hq : ((F.up v).enum j).val ∈ insert v.val F.B := ((F.up v).enum j).property
      refine ⟨((F.up v).enum j).val, ?_, rfl⟩
      rcases Finset.mem_insert.mp hq with h | h
      · exact False.elim (hj ((F.up v).enum.injective ((Subtype.ext h).trans hi.symm)))
      · exact h
    · rintro ⟨p, hp, rfl⟩
      let q : ↥(F.up v).B := ⟨p, Finset.mem_insert_of_mem hp⟩
      obtain ⟨j, hj⟩ := (F.up v).enum.surjective q
      refine ⟨j, ?_, ?_⟩
      · change j ≠ i
        rintro rfl
        have h : p = v.val := congrArg Subtype.val (hj.symm.trans hi)
        exact v.property.1 (h ▸ hp)
      · change M.vec ((F.up v).enum j).val = M.vec p
        rw [hj]

/-- The projected vector is the vertex minus the foot of the altitude. -/
theorem footVec_eq (F : VF M k) (v : F.Next) :
    (F.footVec v).val = M.vec v.val - (F.geom.orthogonalProjectionSpan (M.vec v.val)).val := by
  change (vectorSpan ℝ (Set.range F.geom.points))ᗮ.starProjection (M.vec v.val - F.o) = _
  rw [Submodule.starProjection_orthogonal_val, Affine.Simplex.orthogonalProjectionSpan,
    orthogonalProjection_apply_mem _ F.geom.circumcenter_mem_affineSpan,
    vsub_eq_sub, vadd_eq_add, Submodule.coe_orthogonalProjectionOnto_apply,
    o]
  simp only [direction_affineSpan]
  abel

private theorem altitude_eq (F : VF M k) (v : F.Next) :
    ∃ i, (F.up v).geom.height i = ‖F.footVec v‖ ∧
      ((F.up v).geom.faceOpposite i).volume = F.vol := by
  obtain ⟨i, hi, hface⟩ := F.opposite_range v
  refine ⟨i, ?_, ?_⟩
  · rw [Affine.Simplex.height, Affine.Simplex.altitudeFoot,
      Affine.Simplex.orthogonalProjectionSpan_congr hface hi, hi, dist_eq_norm,
      ← F.footVec_eq v]
    rfl
  · rw [vol, Affine.Simplex.volume_eq_euclideanHausdorffMeasure_real_closedInterior,
      Affine.Simplex.volume_eq_euclideanHausdorffMeasure_real_closedInterior,
      ← Affine.Simplex.convexHull_eq_closedInterior, ← Affine.Simplex.convexHull_eq_closedInterior,
      hface]
    rfl

/-- The altitude is positive by affine independence of the enlarged simplex. -/
theorem footVec_pos (F : VF M k) (v : F.Next) : 0 < ‖F.footVec v‖ := by
  obtain ⟨i, hi, _⟩ := F.altitude_eq v
  exact ((F.up v).geom.height_pos i).trans_eq hi

/-- The base-times-height formula for an incident pair of simplices. -/
theorem volume_up (F : VF M k) (v : F.Next) :
    F.vol * ‖F.footVec v‖ = ((k : ℝ) + 1) * (F.up v).vol := by
  obtain ⟨i, hh, hv⟩ := F.altitude_eq v
  change _ = _ * (F.up v).geom.volume
  rw [Affine.Simplex.volume_eq _ i, hh, hv, Nat.cast_add, Nat.cast_one,
    ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul, mul_comm]

theorem unit_norm (F : VF M k) (v : F.Next) : ‖F.unitVec v‖ = 1 := by
  rw [unitVec, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (F.footVec_pos v)),
    inv_mul_cancel₀ (F.footVec_pos v).ne']

theorem unit_eval (F : VF M k) (v : F.Next) (z : F.space) :
    inner ℝ (M.vec v.val - F.o) z.val = ‖F.footVec v‖ * inner ℝ (F.unitVec v) z := by
  rw [← Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right z, unitVec]
  rw [real_inner_smul_left (F.footVec v) z, ← mul_assoc,
    mul_inv_cancel₀ (F.footVec_pos v).ne', one_mul]
  rfl

theorem unit_altitude (F : VF M k) (v : F.Next) :
    inner ℝ (M.vec v.val - F.o) (F.unitVec v).val = ‖F.footVec v‖ := by
  rw [F.unit_eval, real_inner_self_eq_norm_sq, F.unit_norm, one_pow, mul_one]

end ConwaySloane.Three.VF
end
end
