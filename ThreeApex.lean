module

public import DimensionThree
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Generic directions for a bounded polytope

A nonzero direction increases at least one of the defining linear forms,
since otherwise a ray from a feasible point would remain feasible forever.
The excluded directions for individual facets and pairs of facets lie on
proper affine hyperplanes and have Haar measure zero.
-/

@[expose] public section
noncomputable section

open MeasureTheory

namespace ConwaySloane.Three

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {ι : Type}

/-- From any feasible point a nonconstant ray must eventually leave a compact polytope. -/
theorem exists_pos_of_compact (L : ι → E →L[ℝ] ℝ) (h : ι → ℝ)
    (hc : IsCompact {x | ∀ i, L i x ≤ h i}) (hp : ∃ x, ∀ i, L i x ≤ h i)
    {x : E} (hx : x ≠ 0) : ∃ i, 0 < L i x := by
  by_contra! hneg
  obtain ⟨y, hy⟩ := hp
  obtain ⟨C, hC⟩ := hc.isBounded.exists_norm_le
  have hc0 := (norm_nonneg y).trans (hC y hy)
  have hn := norm_pos_iff.mpr hx
  let t := (C + ‖y‖ + 1) / ‖x‖
  have ht : 0 ≤ t := by unfold t; positivity
  have hfeas : ∀ i, L i (y + t • x) ≤ h i := by
    intro i
    rw [map_add, map_smul, smul_eq_mul]
    exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos ht (hneg i))).trans (hy i)
  have hb := (norm_sub_le (y + t • x) y).trans (add_le_add_left (hC _ hfeas) ‖y‖)
  rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht, show t * ‖x‖ =
    C + ‖y‖ + 1 from div_mul_cancel₀ _ hn.ne'] at hb
  linarith

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Every level of a nonzero linear functional has Haar measure zero. -/
theorem ae_ne_linear_level (μ : Measure E) [μ.IsAddHaarMeasure] {F : E →L[ℝ] ℝ}
    (hF : F ≠ 0) (c : ℝ) : ∀ᵐ x ∂μ, F x ≠ c := by
  by_cases hc : ∃ a, F a = c
  · obtain ⟨a, rfl⟩ := hc
    have hk : F.toLinearMap.ker ≠ ⊤ := by
      intro he
      apply hF
      exact ContinuousLinearMap.ext fun x => DFunLike.congr_fun (LinearMap.ker_eq_top.mp he) x
    rw [ae_iff]
    have he : {x | ¬F x ≠ F a} = (fun x => x + -a) ⁻¹' (F.toLinearMap.ker : Set E) := by
      ext x
      simp [LinearMap.mem_ker, ← sub_eq_add_neg, sub_eq_zero]
    rw [he, measure_preimage_add_right]
    exact Measure.addHaar_submodule μ _ hk
  · exact Filter.Eventually.of_forall fun x he => hc ⟨x, he⟩

variable [Fintype ι] [Nonempty ι]

theorem ae_ray_generic (μ : Measure E) [μ.IsAddHaarMeasure] (L : ι → E →L[ℝ] ℝ) (h : ι → ℝ)
    (hc : IsCompact {x | ∀ i, L i x ≤ h i}) (hp : ∃ x, ∀ i, L i x ≤ h i)
    (hn : ∀ i, L i ≠ 0)
    (hd : ∀ i j, i ≠ j → h i ≠ 0 → h j ≠ 0 → (h i)⁻¹ • L i ≠ (h j)⁻¹ • L j) :
    ∀ᵐ x ∂μ, (∃ i, 0 < L i x) ∧ (∀ i, h i = 0 → L i x ≠ 0) ∧
      (∀ i, L i x ≠ h i) ∧
      (∀ i j, i ≠ j → h i ≠ 0 → h j ≠ 0 → L i x / h i ≠ L j x / h j) := by
  have h0 : ∀ᵐ x ∂μ, ∀ i, L i x ≠ 0 := ae_all_iff.mpr fun i => ae_ne_linear_level μ (hn i) 0
  have h1 : ∀ᵐ x ∂μ, ∀ i, L i x ≠ h i :=
    ae_all_iff.mpr fun i => ae_ne_linear_level μ (hn i) (h i)
  have h2 : ∀ᵐ x ∂μ, ∀ i j, i ≠ j → h i ≠ 0 → h j ≠ 0 → L i x / h i ≠ L j x / h j := by
    refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
    by_cases hij : i ≠ j ∧ h i ≠ 0 ∧ h j ≠ 0
    · have hne := sub_ne_zero.mpr (hd i j hij.1 hij.2.1 hij.2.2)
      filter_upwards [ae_ne_linear_level μ hne 0] with x hx
      intro _ _ _
      change (h i)⁻¹ * L i x - (h j)⁻¹ * L j x ≠ 0 at hx
      rw [div_eq_inv_mul, div_eq_inv_mul]
      exact sub_ne_zero.mp hx
    · exact Filter.Eventually.of_forall fun _ h₁ h₂ h₃ => (hij ⟨h₁, h₂, h₃⟩).elim
  filter_upwards [h0, h1, h2] with x hzero hlevel hpair
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hx : x ≠ 0 := fun he => hzero i (by rw [he, map_zero])
  exact ⟨exists_pos_of_compact L h hc hp hx, fun i _ => hzero i, hlevel, hpair⟩

end ConwaySloane.Three
end
end
