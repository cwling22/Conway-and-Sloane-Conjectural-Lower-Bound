module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Orthogonal coordinates at a facet

For a unit normal the product of intrinsic hyperplane volume and
one-dimensional volume gives the ambient Euclidean volume.
-/

@[expose] public section
noncomputable section

open MeasureTheory

namespace ConwaySloane.Three

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- A unit normal gives a volume-preserving height chart. -/
theorem normal_chart (u : E) (hu : ‖u‖ = 1) :
    ∃ e : ((innerSL ℝ u).ker × ℝ) ≃L[ℝ] E,
      (∀ z, e z = z.1.val + z.2 • u) ∧ (∀ z, innerSL ℝ u (e z) = z.2) ∧
        MeasurePreserving e volume volume := by
  let ℓ := innerSL ℝ u
  have hℓ : ℓ u = 1 := by rw [show ℓ u = inner ℝ u u from rfl, real_inner_self_eq_norm_sq, hu, one_pow]
  let f : (ℓ.ker × ℝ) →ₗ[ℝ] E := {
    toFun := fun z => z.1.val + z.2 • u
    map_add' := by
      intro z w
      simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, add_smul]
      ac_rfl
    map_smul' := by
      intro c z
      simp only [Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul_of_tower,
        RingHom.id_apply, smul_add, smul_smul, smul_eq_mul] }
  have hf (z) : ℓ (f z) = z.2 := by
    have hz : ℓ z.1.val = 0 := z.1.property
    change ℓ (z.1.val + z.2 • u) = _
    rw [map_add, hz, zero_add, map_smul, hℓ, smul_eq_mul, mul_one]
  have hk (x : E) : x - ℓ x • u ∈ ℓ.ker := by
    change ℓ (x - ℓ x • u) = 0
    rw [map_sub, map_smul, hℓ, smul_eq_mul, mul_one, sub_self]
  let e : (ℓ.ker × ℝ) ≃ₗ[ℝ] E := LinearEquiv.mk f (fun x => (⟨_, hk x⟩, ℓ x))
    (by
      intro z
      refine Prod.ext (Subtype.ext ?_) (hf z)
      change f z - ℓ (f z) • u = z.1.val
      rw [hf]
      exact add_sub_cancel_right _ _)
    (fun x => sub_add_cancel _ _)
  refine ⟨e.toContinuousLinearEquiv, fun _ => rfl, hf, ?_⟩
  let i : WithLp 2 (ℓ.ker × ℝ) ≃ₗᵢ[ℝ] E := {
    toLinearEquiv := (WithLp.linearEquiv 2 ℝ (ℓ.ker × ℝ)).trans e
    norm_map' := by
      intro z
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
      change ‖z.fst.val + z.snd • u‖ ^ 2 = ‖z.fst.val‖ ^ 2 + ‖z.snd‖ ^ 2
      have horth : inner ℝ z.fst.val (z.snd • u) = 0 := by
        have h0 : inner ℝ u z.fst.val = 0 := z.fst.property
        rw [inner_smul_right, real_inner_comm, h0, mul_zero]
      rw [sq, sq, sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth,
        norm_smul, hu, mul_one] }
  exact i.measurePreserving.comp (WithLp.volume_preserving_toLp ℓ.ker ℝ)

end ConwaySloane.Three
end
end
