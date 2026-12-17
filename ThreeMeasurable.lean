module

public import ThreeTest
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Measurable versions of the radial tests

For a positive lower bound on squared radius, extending each branch
constantly below that bound leaves every ray in the support unchanged.
The cone average is measurable by integration in the ray parameter.
-/

@[expose] public section
noncomputable section

open MeasureTheory
namespace ConwaySloane.Three

private theorem cone_measurable (k : ℕ) (r : ℝ) {g : ℝ → ℝ} (hg : Measurable g) :
    Measurable (coneAvg k g r) := by
  have hr : Measurable (fun x : ℝ × ℝ => ray r x.1 x.2) :=
    measurable_const.add ((measurable_snd.pow_const 2).mul (measurable_fst.sub measurable_const))
  have hm : Measurable (fun x : ℝ × ℝ =>
      ((k:ℝ) * x.2^(k-1)) * g (ray r x.1 x.2)) :=
    (measurable_const.mul (measurable_snd.pow_const (k-1))).mul (hg.comp hr)
  unfold coneAvg
  simp_rw [intervalIntegral.integral_of_le zero_le_one]
  exact (hm.stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (Set.Ioc (0:ℝ) 1))).measurable

theorem cone_spatial_measurable (g : ℝ → ℝ)
    (hg : ∃ (d : ℝ) (u v : ℝ → ℝ), Continuous u ∧ Continuous v ∧
      ∀ z, g z = if z ≤ d then u z else v z) :
    Measurable (coneAvg 3 g 0) := by
  obtain ⟨d, u, v, hu, hv, he⟩ := hg
  apply cone_measurable
  rw [funext he]
  exact Measurable.ite measurableSet_Iic hu.measurable hv.measurable

theorem radial_measurable {r : ℝ} (hr : 0 < r) (g : ℝ → ℝ)
    (hg : ∃ (d : ℝ) (u v : ℝ → ℝ), ContinuousOn u (Set.Ioi 0) ∧
      ContinuousOn v (Set.Ioi 0) ∧ ∀ z, g z = if z ≤ d then u z else v z) :
    ∃ f : ℝ → ℝ, Measurable f ∧ ∀ y, r ≤ y → f y = g y := by
  obtain ⟨d, u, v, hu, hv, he⟩ := hg
  have hm : Continuous (fun z : ℝ => max r z) := continuous_const.max continuous_id
  have hp (z : ℝ) : max r z ∈ Set.Ioi (0:ℝ) := hr.trans_le (le_max_left _ _)
  refine ⟨fun z => if z ≤ d then u (max r z) else v (max r z), ?_, ?_⟩
  · exact Measurable.ite measurableSet_Iic (hu.comp_continuous hm hp).measurable
      (hv.comp_continuous hm hp).measurable
  · intro y hy
    simp only [max_eq_right hy, he]

theorem cone_radial_measurable {r : ℝ} (hr : 0 < r) (g : ℝ → ℝ)
    (hg : ∃ (d : ℝ) (u v : ℝ → ℝ), ContinuousOn u (Set.Ioi 0) ∧
      ContinuousOn v (Set.Ioi 0) ∧ ∀ z, g z = if z ≤ d then u z else v z) :
    ∃ f : ℝ → ℝ, Measurable f ∧ ∀ y, r ≤ y → f y = coneAvg 2 g r y := by
  obtain ⟨f, hf, he⟩ := radial_measurable hr g hg
  refine ⟨coneAvg 2 f r, cone_measurable 2 r hf, fun y hy => ?_⟩
  apply intervalIntegral.integral_congr
  intro t ht
  rw [Set.uIcc_of_le zero_le_one] at ht
  simp only [he _ (ray_mem hy ht).1]

end ConwaySloane.Three
end
end
