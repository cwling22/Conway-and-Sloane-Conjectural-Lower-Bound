module

public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# Measurability and integrability of radial pyramids

Rescaling by the positive radial parameter sends a point of the pyramid
to a point of the supporting polytope. The pyramid therefore lies in the
compact image of the polytope times the closed unit interval. The heights
need not all be positive.
-/

@[expose] public section
noncomputable section

open MeasureTheory

namespace ConwaySloane.Three

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*}

/-- The region between the origin and the face supported by inequality `i`,
with the origin excluded. -/
def pyramid (L : ι → E →L[ℝ] ℝ) (h : ι → ℝ) (i : ι) : Set E :=
  {x | 0 < L i x / h i ∧ L i x / h i ≤ 1 ∧ ∀ j, L j x ≤ L i x / h i * h j}

variable [MeasurableSpace E]

theorem measurableSet_pyramid [BorelSpace E] (L : ι → E →L[ℝ] ℝ) (h : ι → ℝ) (i : ι) :
    MeasurableSet (pyramid L h i) := by
  have ht := (L i).continuous.div_const (h i)
  unfold pyramid
  rw [Set.ofPred_and, Set.ofPred_and, Set.ofPred_forall]
  exact (isOpen_lt continuous_const ht).measurableSet.inter
    ((isClosed_le ht continuous_const).measurableSet.inter
      (isClosed_iInter fun j => isClosed_le (L j).continuous
        (ht.mul continuous_const)).measurableSet)

theorem integrableOn_pyramid (μ : Measure E) [μ.IsAddHaarMeasure]
    (L : ι → E →L[ℝ] ℝ) (h : ι → ℝ) (hc : IsCompact {x | ∀ i, L i x ≤ h i})
    (f : E → ℝ) (hf : ∀ s : Set E, IsCompact s → IntegrableOn f s μ)
    (i : ι) : IntegrableOn f (pyramid L h i) μ := by
  have hk := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod hc).image
    (continuous_fst.smul continuous_snd : Continuous (fun p : ℝ × E => p.1 • p.2))
  refine (hf _ hk).mono_set ?_
  rintro x ⟨ht, ht', hx⟩
  let t := L i x / h i
  refine ⟨(t, t⁻¹ • x), ⟨⟨ht.le, ht'⟩, ?_⟩, smul_inv_smul₀ ht.ne' x⟩
  intro j
  change L j (t⁻¹ • x) ≤ h j
  rw [map_smul, smul_eq_mul, inv_mul_le_iff₀ ht]
  exact hx j

end ConwaySloane.Three

end
end
