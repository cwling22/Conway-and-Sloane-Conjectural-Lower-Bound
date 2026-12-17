module

public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Integrating cones by horizontal slices

The slice at height t is a dilation of the base by t. We use scaling of
Haar measure on each slice and Fubini, also for the absolute value of
the integrand. This permits any integrable function on the cone.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace ConwaySloane.Three

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Cone of height one with apex omitted and base S at height one. -/
def sliceCone (S : Set H) : Set (H × ℝ) :=
  {p | p.2 ∈ Ioc (0:ℝ) 1 ∧ p.2⁻¹ • p.1 ∈ S}

variable [MeasurableSpace H] [BorelSpace H] [FiniteDimensional ℝ H]

theorem measurableSet_sliceCone {S : Set H} (hs : MeasurableSet S) :
    MeasurableSet (sliceCone S) :=
  (measurableSet_Ioc.preimage measurable_snd).inter
    (hs.preimage (measurable_snd.inv.smul measurable_fst))

private theorem ae_nonzero_height : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := by
  simp [ae_iff]

variable (μ : Measure H) [μ.IsAddHaarMeasure]

/-- Away from the null slice t = 0, dilation preserves null sets. -/
private theorem qmp_dilate :
    QuasiMeasurePreserving (fun p : H × ℝ => (p.2 • p.1, p.2))
      (μ.prod volume) (μ.prod volume) := by
  have hm : Measurable (fun p : H × ℝ => (p.2 • p.1, p.2)) :=
    (measurable_snd.smul measurable_fst).prodMk measurable_snd
  refine ⟨hm.aemeasurable, Measure.AbsolutelyContinuous.mk (fun s hs h => ?_)⟩
  rw [Measure.prod_apply_symm hs, lintegral_eq_zero_iff (measurable_measure_prodMk_right hs)] at h
  rw [Measure.map_apply hm hs, Measure.prod_apply_symm (hs.preimage hm),
    lintegral_eq_zero_iff (measurable_measure_prodMk_right (hs.preimage hm))]
  filter_upwards [h, ae_nonzero_height] with t ht ht0
  exact (μ.quasiMeasurePreserving_smul ht0).preimage_null ht

private theorem scale_slice (g : H → ℝ) {t : ℝ} (ht : t ≠ 0) :
    (∫ x, g x ∂μ) = ∫ z, |t ^ Module.finrank ℝ H| * g (t • z) ∂μ := by
  rw [integral_const_mul, μ.integral_comp_smul g t, smul_eq_mul, abs_inv,
    mul_inv_cancel_left₀ (abs_ne_zero.mpr (pow_ne_zero _ ht))]

/-- Change from product coordinates to a dilation on every slice. -/
private theorem integral_dilate (F : H × ℝ → ℝ) (hi : Integrable F (μ.prod volume)) :
    (∫ p, F p ∂(μ.prod volume)) =
      ∫ z, ∫ t : ℝ, |t ^ Module.finrank ℝ H| * F (t • z, t) ∂volume ∂μ := by
  let G (p : H × ℝ) := |p.2 ^ Module.finrank ℝ H| * F (p.2 • p.1, p.2)
  have hc : Continuous (fun p : H × ℝ => |p.2 ^ Module.finrank ℝ H|) :=
    (continuous_snd.pow _).abs
  have hm : AEStronglyMeasurable G (μ.prod volume) :=
    hc.measurable.aestronglyMeasurable.mul
      (hi.aestronglyMeasurable.comp_quasiMeasurePreserving (qmp_dilate μ))
  have hg : Integrable G (μ.prod volume) := by
    refine (integrable_prod_iff' hm).mpr ⟨?_, ?_⟩
    · filter_upwards [hi.prod_left_ae, ae_nonzero_height] with t ht ht0
      exact (ht.comp_smul ht0).const_mul |t ^ Module.finrank ℝ H|
    · refine hi.norm.integral_prod_right.congr ?_
      filter_upwards [ae_nonzero_height] with t ht
      simp only [G, norm_mul, Real.norm_eq_abs, abs_abs]
      exact scale_slice μ (fun x => |F (x,t)|) ht
  change _ = ∫ z, ∫ t : ℝ, G (z, t) ∂volume ∂μ
  rw [← integral_prod _ hg, integral_prod_symm _ hi, integral_prod_symm _ hg]
  refine integral_congr_ae ?_
  filter_upwards [ae_nonzero_height] with t ht
  exact scale_slice μ (fun x => F (x,t)) ht

/-- Integrate a cone over its base and the radial parameter. -/
theorem integral_sliceCone {S : Set H} (hs : MeasurableSet S) (f : H × ℝ → ℝ)
    (hf : IntegrableOn f (sliceCone S) (μ.prod volume)) :
    (∫ p in sliceCone S, f p ∂(μ.prod volume)) =
      ∫ z in S, ∫ t in Ioc (0:ℝ) 1, t ^ Module.finrank ℝ H * f (t • z, t) ∂volume ∂μ := by
  have hc := measurableSet_sliceCone hs
  rw [← integral_indicator hc, integral_dilate μ _ (hf.integrable_indicator hc),
    ← integral_indicator hs]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun z => ?_
  by_cases hz : z ∈ S
  · rw [indicator_of_mem hz, ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    by_cases ht : t ∈ Ioc (0:ℝ) 1
    · have h : (t • z, t) ∈ sliceCone S := ⟨ht, by simpa only [inv_smul_smul₀ ht.1.ne'] using hz⟩
      simp only [indicator_of_mem h, indicator_of_mem ht, abs_of_nonneg (pow_nonneg ht.1.le _)]
    · have h : (t • z, t) ∉ sliceCone S := fun he => ht he.1
      simp only [indicator_of_notMem h, indicator_of_notMem ht, mul_zero]
  · have h (t : ℝ) : (t • z, t) ∉ sliceCone S := by
      intro he
      exact hz (by simpa only [inv_smul_smul₀ he.1.1.ne'] using he.2)
    simp only [indicator_of_notMem hz, indicator_of_notMem (h _), mul_zero, integral_zero]

end ConwaySloane.Three
end
end
