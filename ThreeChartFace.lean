module

public import ThreeIntrinsic
public import ThreeDual
public import ThreeAverage

/-!
# Intrinsic integration on an incident face

A facet in normal coordinates is an isometric copy of the dual of the
enlarged simplex. On their common locus both formulas for the squared
radius equal the squared distance to any old site.
-/

@[expose] public section
noncomputable section

open MeasureTheory

namespace ConwaySloane.Three.VF

variable {M : UnitMotif} {k : ℕ}

section
variable {ι E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (u : ι → E) (h : ι → ℝ) (v : ι) (hu : ‖u v‖ = 1)

include hu

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem image_onPlane :
    onPlane u h v ''
      (onPlane u h v ⁻¹' region u h) =
        {z | z ∈ region u h ∧ innerSL ℝ (u v) z = h v} := by
  let ℓ := innerSL ℝ (u v)
  have hunit : ℓ (u v) = 1 := by
    change inner ℝ (u v) (u v) = 1
    rw [real_inner_self_eq_norm_sq, hu, one_pow]
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨hx, ?_⟩
    have hzero : ℓ x.val = 0 := x.property
    change ℓ (x.val + h v • u v) = h v
    rw [map_add, hzero, zero_add, map_smul, hunit, smul_eq_mul, mul_one]
  · rintro ⟨hz, he⟩
    have hker : z - h v • u v ∈ ℓ.ker := by
      change ℓ (z - h v • u v) = 0
      rw [map_sub, map_smul, hunit, smul_eq_mul, mul_one]
      exact sub_eq_zero.mpr he
    let x : ℓ.ker := ⟨_, hker⟩
    have hx : onPlane u h v x = z := sub_add_cancel _ _
    exact ⟨x, Set.mem_preimage.mpr (hx.symm ▸ hz), hx⟩


private theorem plane_chart (A : E → Vec) (hi : Isometry A) {S : Set Vec}
    (hm : MeasurableSet S)
    (him : A '' {z | z ∈ region u h ∧ innerSL ℝ (u v) z = h v} = S)
    {d : ℕ} (hd : Module.finrank ℝ E = d + 1)
    (f : Vec → ℝ) (g : E → ℝ) (he : ∀ z, A z ∈ S → g z = f (A z)) :
    (∫ z in onPlane u h v ⁻¹' region u h, g (onPlane u h v z)) =
    ∫ x, f x ∂(Measure.euclideanHausdorffMeasure d).restrict S := by
  let a := A ∘ onPlane u h v
  have ha : Isometry a := by
    apply hi.comp
    refine Isometry.of_dist_eq fun x y => ?_
    exact dist_add_right _ _ _
  have hdim : Module.finrank ℝ (innerSL ℝ (u v)).ker = d := by
    obtain ⟨e, _⟩ := normal_chart _ hu
    exact Nat.add_right_cancel ((finrank_height_chart e).trans hd)
  have heq : a '' (onPlane u h v ⁻¹' region u h) = S := by
    unfold a
    rw [Set.image_comp, image_onPlane u h v hu, him]
  have hs : S ⊆ Set.range a := heq ▸ Set.image_subset_range _ _
  have hp : a ⁻¹' S = onPlane u h v ⁻¹' region u h :=
    by rw [← heq, Set.preimage_image_eq _ ha.injective]
  rw [integral_isometry_restrict a ha hdim hs, ← hp]
  exact setIntegral_congr_fun (hm.preimage ha.continuous.measurable)
    fun z hz => he _ hz

end

theorem level_up (F : VF M k) (v : F.Next) (L : ℝ) {x : Vec}
    (hx : x ∈ (F.up v).dual) :
    (F.up v).level L x = F.level L x := by
  obtain ⟨p,hp⟩ := F.nonempty
  have hx' : x ∈ F.dual := fun q hq => hx q (Finset.mem_insert_of_mem hq)
  rw [level, level, ← F.dual_norm hx' hp,
    ← (F.up v).dual_norm hx (Finset.mem_insert_of_mem hp)]

/-- Change from the facet coordinates to its intrinsic Hausdorff measure. -/
theorem integral_plane (F : VF M k) (v : F.Next) (L : ℝ) (g : ℝ → ℝ) :
    (∫ z in onPlane F.unitVec F.height v ⁻¹' region F.unitVec F.height,
      g (L^2 * (F.rad + ‖onPlane F.unitVec F.height v z‖^2))) =
    ∫ x, g ((F.up v).level L x) ∂(F.up v).weight := by
  have hd : Module.finrank ℝ F.space = 3 - (k+1) + 1 := by
    have hm := incident_card_le F.good (F.up v).B (F.up v).meet.choose_spec
    rw [(F.up v).card] at hm
    rw [F.dim_space]
    omega
  refine plane_chart F.unitVec F.height v (F.unit_norm v) _ F.isometry_shift
    (F.up v).dual_compact.measurableSet (F.dual_plane v) hd
    (fun x => g ((F.up v).level L x)) (fun z => g (L^2 * (F.rad + ‖z‖^2))) ?_
  intro z hz
  rw [F.level_up v L hz, level, add_sub_cancel_left]
  rfl

end ConwaySloane.Three.VF
end
end
