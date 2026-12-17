module

public import ThreeDualSpace

/-!
# Intrinsic measure of a Voronoi face

An isometric parametrization of the supporting flat identifies its
Euclidean Hausdorff measure with ordinary volume on the parameter space.
Restricting to the compact face therefore gives a finite measure.
-/

@[expose] public section
noncomputable section

open MeasureTheory

namespace ConwaySloane.Three.VF

section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {d : ℕ}

theorem measure_isometry_restrict (a : E → Vec) (ha : Isometry a)
    (hd : Module.finrank ℝ E = d) {S : Set Vec} (hs : S ⊆ Set.range a) :
    (Measure.euclideanHausdorffMeasure d).restrict S =
      (volume.restrict (a ⁻¹' S)).map a := by
  subst d
  rw [← ha.isClosedEmbedding.measurableEmbedding.restrict_map,
    ← InnerProductSpace.euclideanHausdorffMeasure_eq_volume, ha.map_euclideanHausdorffMeasure,
    Measure.restrict_restrict_of_subset hs]

theorem integral_isometry_restrict (a : E → Vec) (ha : Isometry a)
    (hd : Module.finrank ℝ E = d) {S : Set Vec} (hs : S ⊆ Set.range a)
    (f : Vec → ℝ) :
    (∫ x, f x ∂(Measure.euclideanHausdorffMeasure d).restrict S) =
      ∫ z in a ⁻¹' S, f (a z) := by
  rw [measure_isometry_restrict a ha hd hs, ha.isClosedEmbedding.integral_map]

end

variable {M : UnitMotif} {k : ℕ}

theorem isometry_shift (F : VF M k) : Isometry (fun z : F.space => F.o + z.val) := by
  refine Isometry.of_dist_eq fun x y => ?_
  exact dist_add_left _ _ _

theorem dual_subset_range (F : VF M k) :
    F.dual ⊆ Set.range (fun z : F.space => F.o + z.val) := by
  intro x hx
  exact ⟨⟨x - F.o, F.dual_in_space hx⟩, add_sub_cancel _ _⟩

instance weight_finite (F : VF M k) : IsFiniteMeasure F.weight := by
  rw [weight, measure_isometry_restrict _ F.isometry_shift F.dim_space F.dual_subset_range]
  have hc := F.isometry_shift.isClosedEmbedding.isCompact_preimage F.dual_compact
  have := isFiniteMeasure_restrict.mpr (hc.measure_lt_top (μ := volume)).ne
  exact Measure.isFiniteMeasure_map _ _

end ConwaySloane.Three.VF

end
end
