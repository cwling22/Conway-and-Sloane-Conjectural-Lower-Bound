module

public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Height coordinates at a facet

Normalize the last coordinate so that the hyperplane of height h
is the slice with last coordinate one.
-/

@[expose] public section
noncomputable section

namespace ConwaySloane.Three

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A nonzero linear functional gives height coordinates relative to
any nonzero level. The level may have either sign. -/
theorem exists_height_chart [FiniteDimensional ℝ E] (ℓ : E →L[ℝ] ℝ) (hne : ℓ ≠ 0) (h : ℝ) (hh : h ≠ 0) :
    ∃ e : (ℓ.ker × ℝ) ≃L[ℝ] E, ∀ z, ℓ (e z) = z.2 * h := by
  obtain ⟨x, hx⟩ := DFunLike.ne_iff.mp hne
  change ℓ x ≠ 0 at hx
  let v := (h / ℓ x) • x
  have hv : ℓ v = h := by simp only [v, map_smul, smul_eq_mul, div_mul_cancel₀ _ hx]
  let f : (ℓ.ker × ℝ) →ₗ[ℝ] E := {
    toFun := fun z => z.1.val + z.2 • v
    map_add' := by
      intro z w
      simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, add_smul]
      ac_rfl
    map_smul' := by
      intro c z
      simp only [Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul_of_tower,
        RingHom.id_apply, smul_add, smul_smul, smul_eq_mul] }
  have hf (z) : ℓ (f z) = z.2 * h := by
    have hz : ℓ z.1.val = 0 := z.1.property
    change ℓ (z.1.val + z.2 • v) = _
    rw [map_add, hz, zero_add, map_smul, hv, smul_eq_mul]
  have hi : Function.Injective f := by
    intro z w he
    have he' := congrArg ℓ he
    rw [hf, hf] at he'
    have hzw := mul_right_cancel₀ hh he'
    refine Prod.ext (Subtype.ext ?_) hzw
    change z.1.val + z.2 • v = w.1.val + w.2 • v at he
    rw [hzw] at he
    exact add_right_cancel he
  have hs : Function.Surjective f := by
    intro y
    have hy : y - (ℓ y / h) • v ∈ ℓ.ker := by
      change ℓ (y - (ℓ y / h) • v) = 0
      rw [map_sub, map_smul, hv, smul_eq_mul, div_mul_cancel₀ _ hh, sub_self]
    exact ⟨(⟨_, hy⟩, ℓ y / h), sub_add_cancel _ _⟩
  exact ⟨(LinearEquiv.ofBijective f ⟨hi, hs⟩).toContinuousLinearEquiv, hf⟩

/-- Slicing off the height coordinate drops the dimension by one. -/
theorem finrank_height_chart {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [FiniteDimensional ℝ H] (e : (H × ℝ) ≃L[ℝ] E) :
    Module.finrank ℝ H + 1 = Module.finrank ℝ E := by
  simpa only [Module.finrank_prod, Module.finrank_self] using e.toLinearEquiv.finrank_eq

end ConwaySloane.Three
end
end
