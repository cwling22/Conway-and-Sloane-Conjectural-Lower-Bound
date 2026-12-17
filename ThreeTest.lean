module

public import ThreeSpatial
public import ThreeRays
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Integrability of spatial and radial tests

For a measurable argument confined to a compact interval almost everywhere,
both continuous branches are integrable against the image measure. For the
cone average we use this observation on the product of the patch measure
and Lebesgue measure on the unit interval.
-/

@[expose] public section
noncomputable section

open MeasureTheory
namespace ConwaySloane.Three

private theorem test_integrable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {a b : ℝ} {f : X → ℝ} (hf : Measurable f)
    (hs : ∀ᵐ x ∂μ, f x ∈ Set.Icc a b) {g u v : ℝ → ℝ} (d : ℝ)
    (hu : ContinuousOn u (Set.Icc a b)) (hv : ContinuousOn v (Set.Icc a b))
    (he : ∀ z, g z = if z ≤ d then u z else v z) :
    Integrable (fun x => g (f x)) μ := by
  have hr : ∀ᵐ z ∂μ.map f, z ∈ Set.Icc a b :=
    (ae_map_iff hf.aemeasurable measurableSet_Icc).mpr hs
  have branch {w : ℝ → ℝ} (hw : ContinuousOn w (Set.Icc a b)) : Integrable w (μ.map f) := by
    have hi : IntegrableOn w (Set.Icc a b) (μ.map f) := hw.integrableOn_Icc
    unfold IntegrableOn at hi
    rwa [Measure.restrict_eq_self_of_ae_mem hr] at hi
  have hi : Integrable g (μ.map f) := by
    have hcut : MeasurableSet (Set.Iic d) := measurableSet_Iic
    have hge : g = (Set.Iic d).piecewise u v := funext he
    rw [hge]
    exact Integrable.piecewise hcut.nullMeasurableSet (branch hu).integrableOn
      (branch hv).integrableOn
  exact hi.comp_measurable hf

/-- A fixed periodic site bounds the squared error throughout the compact cube. -/
theorem spatial_test_integrable (M : UnitMotif) (L : ℝ) (g : ℝ → ℝ)
    (hg : ∃ (d : ℝ) (u v : ℝ → ℝ), Continuous u ∧ Continuous v ∧
      ∀ z, g z = if z ≤ d then u z else v z) :
    IntegrableOn (fun x => g (L^2 * periodicError M x)) (cube 3) := by
  obtain ⟨d, u, v, hu, hv, he⟩ := hg
  obtain ⟨y, hy⟩ := M.nonempty
  let p : M.Index := (⟨y, hy⟩, 0)
  have hc : Continuous (fun x => L^2 * sqDist x (M.site p)) :=
    continuous_const.mul (continuous_finsetSum _ fun j _ =>
      ((continuous_apply j).sub continuous_const).pow 2)
  have hcomp : IsCompact (cube 3) := isCompact_Icc
  obtain ⟨B, hB⟩ := hcomp.exists_bound_of_continuousOn hc.continuousOn
  have hs : ∀ᵐ x ∂volume.restrict (cube 3), L^2 * periodicError M x ∈ Set.Icc 0 B := by
    filter_upwards [ae_restrict_mem hcomp.measurableSet] with x hx
    refine ⟨mul_nonneg (sq_nonneg L) (periodicError_nonneg M x), ?_⟩
    exact (mul_le_mul_of_nonneg_left (periodicError_le M x p) (sq_nonneg L)).trans
      ((le_abs_self _).trans (hB x hx))
  have : IsFiniteMeasure (volume.restrict (cube 3)) :=
    isFiniteMeasure_restrict.mpr (by rw [volume_cube]; simp)
  exact test_integrable (measurable_const.mul (measurable_periodicError M)) hs d
    hu.continuousOn hv.continuousOn he

/-- The area density along a ray is bounded by two. Integrating out the
ray parameter therefore yields an integrable function of the patch radius. -/
theorem cone_test_integrable (P : Patch 2) {r : ℝ} (hr : 0 < r) (hp : r ≤ P.T.r)
    (g : ℝ → ℝ → ℝ → ℝ) (hg : RadialTest g) (s : ℝ) :
    Integrable (fun y => coneAvg 2 (g s r) r y) P.μ := by
  obtain ⟨d, u, v, hu, hv, he⟩ := hg s r
  let ν := volume.restrict (Set.Ioc (0:ℝ) 1)
  let F (x : ℝ × ℝ) := ray r x.1 x.2
  have hm : Measurable F :=
    measurable_const.add ((measurable_snd.pow_const 2).mul (measurable_fst.sub measurable_const))
  have ht : ∀ᵐ x ∂P.μ.prod ν, x.2 ∈ Set.Ioc (0:ℝ) 1 :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)
  have hy : ∀ᵐ x ∂P.μ.prod ν, x.1 ∈ Set.Icc P.T.r P.upper :=
    Measure.quasiMeasurePreserving_fst.ae P.support
  have hs : ∀ᵐ x ∂P.μ.prod ν, F x ∈ Set.Icc r P.upper := by
    filter_upwards [ht, hy] with x htx hyx
    have hh := ray_mem (hp.trans hyx.1) (Set.Ioc_subset_Icc_self htx)
    exact ⟨hh.1, hh.2.trans hyx.2⟩
  have hsub : Set.Icc r P.upper ⊆ Set.Ioi 0 := fun _ hz => hr.trans_le hz.1
  have hi := test_integrable hm hs d (hu.mono hsub) (hv.mono hsub) he
  have hw : Measurable (fun x : ℝ × ℝ => 2 * x.2) := measurable_const.mul measurable_snd
  have hb : ∀ᵐ x ∂P.μ.prod ν, ‖2 * x.2‖ ≤ (2:ℝ) := by
    filter_upwards [ht] with x hx
    rw [Real.norm_of_nonneg (mul_nonneg (by norm_num) hx.1.le)]
    linarith [hx.2]
  have hi' := (hi.bdd_mul hw.aestronglyMeasurable hb).integral_prod_left
  simpa only [coneAvg, intervalIntegral.integral_of_le zero_le_one, Nat.cast_ofNat,
    Nat.reduceSub, pow_one, F, ν] using hi'

end ConwaySloane.Three
end
end
