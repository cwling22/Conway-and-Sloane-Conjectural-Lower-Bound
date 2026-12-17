module

public import P285ShortIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Volume of an equal-radius lens in three dimensions

Orthogonal coordinates put the two centers on the real axis. Cavalieri
slices are disks of squared radius r² − max(t²,(d−t)²) whenever this is
nonnegative. Reflecting across the bisecting plane gives two equal caps.
-/

@[expose] public section
noncomputable section

open MeasureTheory
open scoped Real InnerProductSpace

namespace ConwaySloane.Paper285

local notation "ℰ" => EuclideanSpace ℝ (Fin 3)
local notation "ℙ₂" => EuclideanSpace ℝ (Fin 2)
local notation "𝕏" => WithLp 2 (ℝ × ℙ₂)

private theorem lens_isometry (p q : ℰ) :
    ∃ e : 𝕏 ≃ₗᵢ[ℝ] ℰ, e (WithLp.toLp 2 (dist p q, (0 : ℙ₂))) = q - p := by
  have hc : Module.finrank ℝ 𝕏 = Module.finrank ℝ ℰ := by
    rw [(WithLp.linearEquiv 2 ℝ (ℝ × ℙ₂)).finrank_eq, Module.finrank_prod]
    simp
  let e := (stdOrthonormalBasis ℝ 𝕏).equiv (stdOrthonormalBasis ℝ ℰ) (finCongr hc)
  let a := WithLp.toLp 2 (dist p q, (0 : ℙ₂))
  have he : ‖e a‖ = ‖q - p‖ := by
    rw [e.norm_map, ← dist_eq_norm, dist_comm]
    apply (sq_eq_sq₀ (norm_nonneg _) dist_nonneg).mp
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change ‖dist p q‖ ^ 2 + ‖(0 : ℙ₂)‖ ^ 2 = _
    rw [Real.norm_of_nonneg dist_nonneg, norm_zero]
    ring
  exact ⟨e.trans (ℝ ∙ (e a - (q - p)))ᗮ.reflection, Submodule.reflection_sub he⟩

private theorem lens_chart (p q : ℰ) :
    ∃ f : ℝ × ℙ₂ → ℰ, MeasurePreserving f ∧ MeasurableEmbedding f ∧
      ∀ (s : ℝ) (y : ℙ₂), dist (f (s,y)) p ^ 2 = s ^ 2 + ‖y‖ ^ 2 ∧
        dist (f (s,y)) q ^ 2 = (dist p q - s) ^ 2 + ‖y‖ ^ 2 := by
  obtain ⟨e, he⟩ := lens_isometry p q
  let f (z : ℝ × ℙ₂) := e (WithLp.toLp 2 z) + p
  refine ⟨f, (measurePreserving_add_right volume p).comp (e.measurePreserving.comp
    (WithLp.volume_preserving_toLp ℝ ℙ₂)), ?_, ?_⟩
  · exact (MeasurableEquiv.addRight p).measurableEmbedding.comp
      (e.toMeasurableEquiv.measurableEmbedding.comp (MeasurableEquiv.toLp 2 _).measurableEmbedding)
  intro s y
  constructor
  · rw [dist_eq_norm, show f (s,y) - p = e (WithLp.toLp 2 (s,y)) by simp [f],
      e.norm_map, WithLp.prod_norm_sq_eq_of_L2]
    change ‖s‖ ^ 2 + ‖y‖ ^ 2 = _
    rw [Real.norm_eq_abs, sq_abs]
  · have hd : f (s,y) - q = e (WithLp.toLp 2 (s,y) - WithLp.toLp 2 (dist p q, (0 : ℙ₂))) := by
      rw [map_sub, he]
      unfold f
      abel
    rw [dist_eq_norm, hd, e.norm_map, WithLp.prod_norm_sq_eq_of_L2]
    change ‖s - dist p q‖ ^ 2 + ‖y - 0‖ ^ 2 = _
    rw [Real.norm_eq_abs, sq_abs, sub_zero, sub_sq_comm]

private theorem disk_volume (a : ℝ) :
    (∫ y : ℙ₂, {z : ℙ₂ | ‖z‖ ^ 2 ≤ a}.indicator (fun _ => (1 : ℝ)) y) =
      π * max a 0 := by
  rcases le_or_gt 0 a with ha | ha
  · have he : {z : ℙ₂ | ‖z‖ ^ 2 ≤ a} = Metric.closedBall (0 : ℙ₂) (Real.sqrt a) := by
      ext z
      rw [Set.mem_ofPred, Metric.mem_closedBall, dist_zero_right, Real.le_sqrt (norm_nonneg _) ha]
    rw [he, integral_indicator_const _ measurableSet_closedBall, smul_eq_mul, mul_one,
      Measure.real, EuclideanSpace.volume_closedBall_fin_two, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal (Real.sqrt_nonneg _), ENNReal.toReal_ofReal Real.pi_pos.le,
      Real.sq_sqrt ha, max_eq_left ha, mul_comm]
  · have he : {z : ℙ₂ | ‖z‖ ^ 2 ≤ a} = ∅ :=
      Set.eq_empty_of_forall_notMem fun z hz => (ha.trans_le (sq_nonneg ‖z‖)).not_ge hz
    simp [he, max_eq_right ha.le]

private def sectionArea (d r s : ℝ) : ℝ :=
  π * max (r^2 - max (s^2) ((d-s)^2)) 0

private theorem lens_slices (p q : ℰ) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (Metric.closedBall p r ∩ Metric.closedBall q r) =
      ∫ s : ℝ, sectionArea (dist p q) r s := by
  let S := Metric.closedBall p r ∩ Metric.closedBall q r
  let χ := S.indicator (fun _ => (1 : ℝ))
  have hm : MeasurableSet S := measurableSet_closedBall.inter measurableSet_closedBall
  have hc : IsCompact S := (isCompact_closedBall _ _).inter_right Metric.isClosed_closedBall
  have hi : Integrable χ volume :=
    (integrable_indicator_iff hm).mpr (integrableOn_const hc.measure_ne_top)
  obtain ⟨f, hf, he, hd⟩ := lens_chart p q
  have hi' : Integrable (fun z => χ (f z)) ((volume : Measure ℝ).prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (hf.integrable_comp hi.aestronglyMeasurable).mpr hi
  have heq : volume.real S = ∫ x, χ x := by
    rw [show (∫ x, χ x) = _ from integral_indicator_const 1 hm, smul_eq_mul, mul_one]
  rw [heq, ← hf.integral_comp he, Measure.volume_eq_prod, integral_prod _ hi']
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun s => ?_
  unfold sectionArea
  rw [← disk_volume]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun y => ?_
  have hy : f (s,y) ∈ S ↔ ‖y‖ ^ 2 ≤ r ^ 2 - max (s ^ 2) ((dist p q - s) ^ 2) := by
    rw [Set.mem_inter_iff, Metric.mem_closedBall, Metric.mem_closedBall,
      ← sq_le_sq₀ dist_nonneg hr, ← sq_le_sq₀ (dist_nonneg (x := f (s,y)) (y := q)) hr,
      (hd s y).1, (hd s y).2, le_sub_iff_add_le, add_comm (‖y‖ ^ 2), ← max_add_add_right,
      max_le_iff]
  classical
  simp only [χ, Set.indicator_apply, Set.mem_ofPred, hy]

private theorem sectionArea_upper {d r s : ℝ} (hd : 0 ≤ d)
    (hs : s ∈ Set.Icc (d/2) r) : sectionArea d r s = π * (r^2 - s^2) := by
  have hm : (d-s)^2 ≤ s^2 := by nlinarith [hs.1]
  have hn : 0 ≤ s := by linarith [hs.1]
  rw [sectionArea, max_eq_left hm, max_eq_left (sub_nonneg.mpr (pow_le_pow_left₀ hn hs.2 2))]

private theorem sectionArea_support {d r s : ℝ} (hr : 0 ≤ r) (hs : s ∉ Set.Icc (d-r) r) :
    sectionArea d r s = 0 := by
  have hm : r^2 ≤ max (s^2) ((d-s)^2) := by
    by_cases h : s ≤ r
    · have h' : s < d-r := lt_of_not_ge (fun hh => hs ⟨hh,h⟩)
      exact le_max_of_le_right (pow_le_pow_left₀ hr (by linarith : r ≤ d-s) 2)
    · exact le_max_of_le_left (pow_le_pow_left₀ hr (le_of_not_ge h) 2)
  rw [sectionArea, max_eq_right (sub_nonpos.mpr hm), mul_zero]

private theorem sectionArea_integral {d r : ℝ} (hd : 0 ≤ d) (hr : 0 ≤ r) :
    (∫ s : ℝ, sectionArea d r s) = lensFormula d r := by
  have hcut : (∫ s : ℝ, sectionArea d r s) = ∫ s in Set.Icc (d-r) r, sectionArea d r s := by
    rw [← integral_indicator measurableSet_Icc]
    exact integral_congr_ae (Filter.Eventually.of_forall fun s => by
      by_cases hs : s ∈ Set.Icc (d-r) r
      · rw [Set.indicator_of_mem hs]
      · rw [Set.indicator_of_notMem hs, sectionArea_support hr hs])
  rw [hcut]
  rcases le_or_gt (d/2) r with h | h
  · have hh : d - r ≤ r := by linarith
    have hc : Continuous (sectionArea d r) := by unfold sectionArea; fun_prop
    have hsymm : (∫ s in (d-r)..(d/2), sectionArea d r s) =
        ∫ s in (d/2)..r, sectionArea d r s := by
      have he : (fun s => sectionArea d r (d-s)) = sectionArea d r := by
        funext s
        rw [sectionArea, sectionArea, sub_sub_cancel, max_comm ((d-s)^2)]
      have hs := intervalIntegral.integral_comp_sub_left (a := d/2) (b := r) (sectionArea d r) d
      rw [he, show d - d/2 = d/2 by ring] at hs
      exact hs.symm
    have hcap : (∫ s in (d/2)..r, sectionArea d r s) =
        π * (r^2*r - r^3/3) - π * (r^2*(d/2) - (d/2)^3/3) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun s => π * (r^2*s - s^3/3)) ?_ (hc.intervalIntegrable _ _)
      intro s hs
      rw [Set.uIcc_of_le h] at hs
      rw [sectionArea_upper hd hs]
      have h₁ := (hasDerivAt_id' s).const_mul (r^2)
      have h₂ := ((hasDerivAt_id' s).pow 3).div_const 3
      convert (h₁.sub h₂).const_mul π using 1
      norm_num
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hh,
      ← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (d-r) (d/2))
        (hc.intervalIntegrable (d/2) r), hsymm, hcap, lensFormula,
      max_eq_left (sub_nonneg.mpr h), v]
    ring
  · have he : r < d-r := by linarith
    rw [Set.Icc_eq_empty_of_lt he, setIntegral_empty, lensFormula,
      max_eq_right (sub_nonpos.mpr h.le)]
    ring

/-- The volume of a pair of overlapping closed balls, including coincident
centers and the tangent and disjoint cases. -/
theorem volume_lens (p q : ℰ) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (Metric.closedBall p r ∩ Metric.closedBall q r) =
      lensFormula (dist p q) r :=
  (lens_slices p q hr).trans (sectionArea_integral dist_nonneg hr)

theorem volume_pairLens {ι : Type*} (x : ι → ℰ) (i j : ι) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (pairLens x r i j) = lensFormula (dist (x i) (x j)) r :=
  volume_lens _ _ hr

open scoped Classical in
/-- The short-radius lower bound (3) for the full spatial integral of a
finite separated family in Euclidean three-space. -/
theorem sum_radial_short_volume_le {ι : Type*} [Fintype ι] (x : ι → ℰ)
    (hs : ∀ i j, i ≠ j → h ≤ dist (x i) (x j)) :
    (∑ i, ∑ j ∈ Finset.univ.erase i, v * Radial.short (dist (x i) (x j))) ≤
      shortExcess volume x :=
  sum_radial_short_le volume x hs (fun i j _ _ hr => volume_pairLens x i j hr.1)

end ConwaySloane.Paper285
end
end
