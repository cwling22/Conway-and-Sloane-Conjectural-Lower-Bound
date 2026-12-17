module

public import ThreeApex
public import ThreeMultiplicity
public import ThreePyramid

/-!
# Signed integration over pyramids

Away from exceptional rays the signed sum of the pyramid indicators
is the indicator of the polytope. Multiplying by the integrand and
integrating gives the decomposition even for an exterior apex.
-/

@[expose] public section
noncomputable section

open MeasureTheory

namespace ConwaySloane.Three

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {ι : Type} [Fintype ι] [Nonempty ι]

theorem integral_pyramid_sum (μ : Measure E) [μ.IsAddHaarMeasure]
    (L : ι → E →L[ℝ] ℝ) (h : ι → ℝ)
    (hc : IsCompact {x | ∀ i, L i x ≤ h i}) (hp : ∃ x, ∀ i, L i x ≤ h i)
    (hn : ∀ i, L i ≠ 0)
    (hd : ∀ i j, i ≠ j → h i ≠ 0 → h j ≠ 0 → (h i)⁻¹ • L i ≠ (h j)⁻¹ • L j)
    (f : E → ℝ) (hf : ∀ s : Set E, IsCompact s → IntegrableOn f s μ) :
    (∫ x in {x | ∀ i, L i x ≤ h i}, f x ∂μ) =
      ∑ i, Real.sign (h i) * ∫ x in pyramid L h i, f x ∂μ := by
  classical
  let g (i : ι) (x : E) := Real.sign (h i) * (pyramid L h i).indicator f x
  have hg (i : ι) : Integrable (g i) μ := by
    exact ((integrable_indicator_iff (measurableSet_pyramid L h i)).mpr
      (integrableOn_pyramid μ L h hc f hf i)).const_mul _
  calc
    _ = ∫ x, ∑ i, g i x ∂μ := by
      rw [← integral_indicator hc.measurableSet]
      apply integral_congr_ae
      filter_upwards [ae_ray_generic μ L h hc hp hn hd] with x hx
      have hm := cone_multiplicity (fun i => L i x) h hx.1 hx.2.1 hx.2.2.1 hx.2.2.2
      have he := congrArg (· * f x) hm.symm
      rw [Finset.sum_mul] at he
      refine Eq.trans ?_ (he.trans ?_)
      · by_cases hi : ∀ i, L i x ≤ h i
        · rw [Set.indicator_of_mem hi, ite_eq_left hi, one_mul]
        · rw [Set.indicator_of_notMem hi, ite_eq_right hi, zero_mul]
      · refine Finset.sum_congr rfl ?_
        intro i _
        unfold g
        by_cases hi : coneHit (fun j => L j x) h i
        · rw [ite_eq_left hi, Set.indicator_of_mem (show x ∈ pyramid L h i from hi)]
        · rw [ite_eq_right hi, Set.indicator_of_notMem (show x ∉ pyramid L h i from hi),
            zero_mul, mul_zero]
    _ = _ := by
      rw [integral_finsetSum _ (fun i _ => hg i)]
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold g
      rw [integral_const_mul, integral_indicator (measurableSet_pyramid L h i)]

end ConwaySloane.Three

end
end
