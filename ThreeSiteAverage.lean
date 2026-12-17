module

public import ThreeAverage
public import ThreeOrbits
public import ThreeUnfold

/-!
# Site averages and the periodic spatial law

A zero-dimensional simplex has unit volume and zero circumradius. Its
dual is the entire Voronoi cell, with ordinary three-dimensional volume.
Summing over representatives gives the law of the periodic squared error.
-/

@[expose] public section
noncomputable section

open MeasureTheory

namespace ConwaySloane.Three.VF

variable {M : UnitMotif}

/-- A site has zero squared circumradius. -/
theorem rad_zero (F : VF M 0) : F.rad = 0 := by
  rw [rad, ← F.geom.dist_circumcenter_eq_circumradius 0, F.geom.circumcenter_eq_point 0,
    dist_self]
  norm_num

theorem factor_zero (F : VF M 0) : F.factor = 1 := by
  simp [factor, vol, Affine.Simplex.volume_eq_one]

/-- At a site, the intrinsic average is the radial integral over the
corresponding periodic Voronoi cell in product coordinates. -/
theorem avg_site (hs : Simplicial M) (p : ↥M.sites) (L : ℝ) (g : ℝ → ℝ) :
    (siteFace hs (p,0)).avg L g = ∫ x in cell M (p,0), g (L^2 * sqDist x p.val) := by
  let F := siteFace hs (p,0)
  have hc : WithLp.toLp 2 ⁻¹' F.dual = cell M (p,0) := by
    ext x
    simp [F, dual, siteFace]
  have ho : F.o = eu p.val := by
    rw [o, F.geom.circumcenter_eq_point 0]
    change M.vec (F.enum 0).val = eu p.val
    rw [show (F.enum 0).val = (p,0) from Finset.mem_singleton.mp (F.enum 0).property]
    refine congrArg eu (show M.site (p,0) = p.val from funext fun j => ?_)
    simp [UnitMotif.site]
  have he (x : Point 3) : F.level L (WithLp.toLp 2 x) = L^2 * sqDist x p.val := by
    rw [level, ho, rad_zero, zero_add]
    exact congrArg (L^2 * ·) (eu_sqDist x p.val)
  change F.avg L g = _
  rw [avg, factor_zero, one_mul, weight, Nat.sub_zero,
    EuclideanSpace.euclideanHausdorffMeasure_eq_volume,
    ← (PiLp.volume_preserving_toLp (Fin 3)).setIntegral_preimage_emb
      (MeasurableEquiv.toLp 2 (Point 3)).measurableEmbedding (fun x => g (F.level L x)), hc]
  simp_rw [he]

/-- Unfolding the site averages recovers the distribution on the unit cube. -/
theorem sum_avg_site (hs : Simplicial M) (L : ℝ) (g : ℝ → ℝ)
    (hg : ∃ (d : ℝ) (a b : ℝ → ℝ), Continuous a ∧ Continuous b ∧
      ∀ z, g z = if z ≤ d then a z else b z) :
    (∑ F : Rep M 0, F.val.avg L g) = ∫ x in cube 3, g (L^2 * periodicError M x) := by
  rw [sum_sites hs (fun F => F.avg L g)]
  simp_rw [avg_site]
  exact (unfold_cells M (fun z => g (L^2 * z)) (spatial_test_integrable M L g hg)).symm

end ConwaySloane.Three.VF
end
end
