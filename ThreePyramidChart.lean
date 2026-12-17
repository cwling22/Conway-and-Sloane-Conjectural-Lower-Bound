module

public import ThreePyramid
public import ThreeSlice
public import ThreeChart
public import ThreeChartMeasure
public import Mathlib.Basic.Real.Sign

/-!
# Integrating the signed pyramid over one facet

In height coordinates a pyramid is a product cone. Dilation in the
last coordinate has Jacobian |h|, which combines with the entry or
exit sign to give h itself, including when the origin is exterior.
-/

@[expose] public section
noncomputable section

open MeasureTheory

namespace ConwaySloane.Three

variable {ι E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (L : ι → E →L[ℝ] ℝ) (h : ι → ℝ) (i : ι)

/-- Coordinates on the supporting plane of inequality i. -/
def faceSection (e : (H × ℝ) ≃L[ℝ] E) : Set H :=
  {z | ∀ j, L j (e (z,h i)) ≤ h j}

theorem faceSection_closed (e : (H × ℝ) ≃L[ℝ] E) : IsClosed (faceSection L h i e) := by
  rw [faceSection, Set.ofPred_forall]
  exact isClosed_iInter fun j => isClosed_le
    ((L j).continuous.comp (e.continuous.comp (continuous_id.prodMk continuous_const)))
    continuous_const

theorem pyramid_coordinates (e : (H × ℝ) ≃L[ℝ] E) (he : ∀ p, L i (e p) = p.2)
    (hi : h i ≠ 0) :
    (fun p : H × ℝ => e (p.1, p.2 * h i)) ⁻¹' pyramid L h i =
      sliceCone (faceSection L h i e) := by
  ext ⟨z,t⟩
  simp only [pyramid, Set.mem_preimage, Set.mem_ofPred, he, mul_div_cancel_right₀ _ hi,
    sliceCone, Set.mem_Ioc, faceSection]
  have aux (ht : 0 < t) (j : ι) :
      L j (e (z,t * h i)) ≤ t * h j ↔ L j (e (t⁻¹ • z,h i)) ≤ h j := by
    have eq : (z,t * h i) = t • (t⁻¹ • z,h i) := by
      simp only [Prod.smul_mk, smul_inv_smul₀ ht.ne', smul_eq_mul]
    rw [eq, map_smul, map_smul, smul_eq_mul, mul_le_mul_iff_right₀ ht]
  exact ⟨fun ⟨ht, ht', hq⟩ => ⟨⟨ht, ht'⟩, fun j => (aux ht j).mp (hq j)⟩,
    fun ⟨⟨ht, ht'⟩, hq⟩ => ⟨ht, ht', fun j => (aux ht j).mpr (hq j)⟩⟩

private theorem oriented_height (r : ℝ) : Real.sign r * |r| = r := by
  rcases lt_trichotomy r 0 with hr | hr | hr
  · rw [Real.sign_of_neg hr, abs_of_neg hr, neg_one_mul, neg_neg]
  · simp [hr]
  · rw [Real.sign_of_pos hr, abs_of_pos hr, one_mul]

variable [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace H] [BorelSpace H] [FiniteDimensional ℝ H]

/-- Integration in normal coordinates, assuming the product measure is
transported by e to the prescribed measure on E. -/
theorem signed_pyramid (μ : Measure E) (ν : Measure H) [ν.IsAddHaarMeasure]
    (e : (H × ℝ) ≃L[ℝ] E) (he : ∀ p, L i (e p) = p.2)
    (hm : MeasurePreserving e (ν.prod volume) μ)
    (f : E → ℝ) (hf : IntegrableOn f (pyramid L h i) μ) :
    Real.sign (h i) * (∫ x in pyramid L h i, f x ∂μ) =
      h i * ∫ z in faceSection L h i e,
        ∫ t in Set.Ioc (0:ℝ) 1, t ^ (Module.finrank ℝ E - 1) * f (t • e (z,h i)) ∂volume ∂ν := by
  by_cases hi : h i = 0
  · simp [hi]
  have hem : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
  have hm' : μ.restrict (pyramid L h i) =
      ((ν.prod volume).restrict (e ⁻¹' pyramid L h i)).map e := by
    rw [← hm.map_eq, hem.restrict_map]
  unfold IntegrableOn at hf
  rw [hm'] at hf
  have hg := hf.comp_measurable hem.measurable
  obtain ⟨hs, heq⟩ := scaleHeight_integral ν (h i) hi (e ⁻¹' pyramid L h i)
    (fun p => f (e p)) hg
  have hs' : scaleHeight (h i) hi ⁻¹' (e ⁻¹' pyramid L h i) =
      sliceCone (faceSection L h i e) := by
    rw [← Set.preimage_comp]
    simp only [Function.comp_def, scaleHeight_apply]
    exact pyramid_coordinates L h i e he hi
  rw [hs'] at hs heq
  rw [hm', hem.integral_map, heq, integral_sliceCone ν
      (faceSection_closed L h i e).measurableSet _ hs,
      ← mul_assoc, oriented_height, ← finrank_height_chart e, Nat.add_sub_cancel]
  simp only [scaleHeight_apply, ← map_smul, Prod.smul_mk, smul_eq_mul]

end ConwaySloane.Three
end
end
