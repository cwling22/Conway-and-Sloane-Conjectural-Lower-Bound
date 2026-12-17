module

public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Topology.Algebra.Module.Equiv.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# A common measure factor for a linear chart

The pushforward of additive Haar measure under a continuous linear
equivalence is additive Haar measure. Its proportionality factor is
independent of the region and the integrand.
-/

@[expose] public section
noncomputable section

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal NNReal

namespace ConwaySloane.Three

private theorem chart_integral_of_measure {E F : Type*}
    [MeasurableSpace E] [MeasurableSpace F] {μ : Measure E} {ν : Measure F}
    {e : F → E} (he : MeasurableEmbedding e) {c : ℝ} (hc : 0 < c)
    (hm : μ = ENNReal.ofReal c • ν.map e) (s : Set E) (f : E → ℝ)
    (hf : IntegrableOn f s μ) :
    IntegrableOn (fun x => f (e x)) (e ⁻¹' s) ν ∧
      (∫ y in s, f y ∂μ) = c * ∫ x in e ⁻¹' s, f (e x) ∂ν := by
  have hs : μ.restrict s = ENNReal.ofReal c • (ν.restrict (e ⁻¹' s)).map e := by
    rw [hm, restrict_smul, he.restrict_map]
  constructor
  · unfold IntegrableOn at hf
    rw [hs, integrable_smul_measure (ENNReal.ofReal_pos.mpr hc).ne' ENNReal.ofReal_ne_top] at hf
    exact hf.comp_measurable he.measurable
  · rw [hs, integral_smul_measure, ENNReal.toReal_ofReal hc.le, smul_eq_mul, he.integral_map]

/-- Change coordinates for a set integral. The measurable embedding
allows arbitrary subsets, including those with no measurability assumption. -/
theorem exists_chart_scale {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    (μ : Measure E) [μ.IsAddHaarMeasure] (ν : Measure F) [ν.IsAddHaarMeasure]
    (e : F ≃L[ℝ] E) :
    ∃ c : ℝ, 0 < c ∧ ∀ (s : Set E) (f : E → ℝ), IntegrableOn f s μ →
      IntegrableOn (fun x => f (e x)) (e ⁻¹' s) ν ∧
      (∫ y in s, f y ∂μ) = c * ∫ x in e ⁻¹' s, f (e x) ∂ν := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  have : (ν.map e).IsAddHaarMeasure := e.isAddHaarMeasure_map ν
  let c := addHaarScalarFactor μ (ν.map e)
  have hc : 0 < c := addHaarScalarFactor_pos_of_isAddHaarMeasure μ (ν.map e)
  have he : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
  refine ⟨c, NNReal.coe_pos.mpr hc, chart_integral_of_measure he (NNReal.coe_pos.mpr hc) ?_⟩
  rw [ENNReal.ofReal_coe_nnreal]
  exact isAddLeftInvariant_eq_smul _ _

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Change the unit in the normal coordinate while fixing the base. -/
def scaleHeight (r : ℝ) (hr : r ≠ 0) : (H × ℝ) ≃L[ℝ] (H × ℝ) :=
  (ContinuousLinearEquiv.refl ℝ H).prodCongr
    (ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 r hr))

theorem scaleHeight_apply (r : ℝ) (hr : r ≠ 0) (p : H × ℝ) :
    scaleHeight r hr p = (p.1, p.2 * r) := rfl

/-- Scaling the height by a signed factor multiplies volume by its absolute value. -/
theorem scaleHeight_integral [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H]
    (ν : Measure H) [ν.IsAddHaarMeasure] (r : ℝ) (hr : r ≠ 0)
    (s : Set (H × ℝ)) (f : H × ℝ → ℝ) (hf : IntegrableOn f s (ν.prod volume)) :
    IntegrableOn (fun x => f (scaleHeight r hr x)) (scaleHeight r hr ⁻¹' s) (ν.prod volume) ∧
      (∫ y in s, f y ∂(ν.prod volume)) =
        |r| * ∫ x in scaleHeight r hr ⁻¹' s, f (scaleHeight r hr x) ∂(ν.prod volume) := by
  have : ProperSpace H := FiniteDimensional.proper ℝ H
  have he : MeasurableEmbedding (scaleHeight (H := H) r hr) :=
    (scaleHeight r hr).toHomeomorph.measurableEmbedding
  refine chart_integral_of_measure he (abs_pos.mpr hr) ?_ s f hf
  change ν.prod volume = ENNReal.ofReal |r| • (ν.prod volume).map (Prod.map id (· * r))
  rw [← map_prod_map _ _ measurable_id (measurable_mul_const r), Measure.map_id,
    ← prod_smul_right, Real.smul_map_volume_mul_right hr]

end ConwaySloane.Three
end
end
