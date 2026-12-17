module

public import DimensionThree
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-!
# Differentiating the level-two integrals

In dimension three, writing the last ratio as t² makes t uniform on
[0,1]. For every y > 0 the argument 4/3 + (y − 4/3)t² stays in (0,∞).
Local domination follows from compactness on a rectangle around y.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology Interval

namespace ConwaySloane.Three

private abbrev strip : Set (ℝ × ℝ) := Ioi 0 ×ˢ Icc 0 1

private theorem unit_integral_continuousOn {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn f.uncurry strip) :
    ContinuousOn (fun y => ∫ t in (0 : ℝ)..1, f y t) (Ioi 0) := by
  apply (contDiffOn_zero (𝕜 := ℝ)).mp
  apply ContDiffOn.parametric_intervalIntegral (f := f) (n := 0) isOpen_Ioi
  rw [uIcc_of_le zero_le_one]
  exact contDiffOn_zero.mpr hf

private theorem unit_integral_hasDerivAt {f d : ℝ → ℝ → ℝ}
    (hf : ContinuousOn f.uncurry strip) (hd : ContinuousOn d.uncurry strip)
    (hder : ∀ x : ℝ, 0 < x → ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun y => f y t) (d x t) x)
    {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun x => ∫ t in (0 : ℝ)..1, f x t)
      (∫ t in (0 : ℝ)..1, d y t) y := by
  let s := Icc (y / 2) (y + 1)
  have hs : s ∈ 𝓝 y := Icc_mem_nhds (by linarith) (by linarith)
  have hsub : s ⊆ Ioi 0 := fun _ hx => lt_of_lt_of_le (by positivity) hx.1
  have ht : Ι (0 : ℝ) 1 ⊆ Icc (0 : ℝ) 1 := by
    rw [uIoc_of_le zero_le_one]
    exact Ioc_subset_Icc_self
  have hcomp : IsCompact (s ×ˢ Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn
    (hd.mono (Set.prod_mono hsub (Set.Subset.refl _)))
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := f) (F' := d) (bound := fun _ => C) hs ?_ ?_ ?_ ?_ intervalIntegrable_const ?_).2
  · filter_upwards [hs] with x hx
    exact ((hf.uncurry_left x (hsub hx)).intervalIntegrable_of_Icc
      zero_le_one).def'.aestronglyMeasurable
  · exact (hf.uncurry_left y hy).intervalIntegrable_of_Icc zero_le_one
  · exact ((hd.uncurry_left y hy).intervalIntegrable_of_Icc
      zero_le_one).def'.aestronglyMeasurable
  · exact Eventually.of_forall fun t ht' x hx => hC (x,t) ⟨hx, ht ht'⟩
  · exact Eventually.of_forall fun t ht' x hx => hder x (hsub hx) t (ht ht')

private theorem radial_arg_pos {x t : ℝ} (hx : 0 < x) (ht : t ∈ Icc (0 : ℝ) 1) :
    0 < 4/3 + (x - 4/3) * t ^ 2 := by
  have ht' : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  rcases le_total (4/3 : ℝ) x with h | h
  · linarith only [mul_nonneg (sub_nonneg.mpr h) (sq_nonneg t)]
  · linarith only [hx, mul_nonneg (sub_nonneg.mpr h) ht']

private theorem radial_comp {f : ℝ → ℝ} (hf : ContinuousOn f (Ioi 0)) :
    ContinuousOn (fun z : ℝ × ℝ => f (4/3 + (z.1 - 4/3) * z.2 ^ 2)) strip := by
  refine hf.comp (f := fun z : ℝ × ℝ => 4/3 + (z.1 - 4/3) * z.2 ^ 2) (by fun_prop) ?_
  exact fun _ hz => radial_arg_pos hz.1 hz.2

private theorem radial_deriv {f d : ℝ → ℝ} (hf : ∀ x, 0 < x → HasDerivAt f (d x) x)
    {x t : ℝ} (hx : 0 < x) (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun y => f (4/3 + (y - 4/3) * t ^ 2))
      (d (4/3 + (x - 4/3) * t ^ 2) * t ^ 2) x := by
  have hz : HasDerivAt (fun y : ℝ => 4/3 + (y - 4/3) * t ^ 2) (t ^ 2) x := by
    simpa only [one_mul] using
      ((((hasDerivAt_id' x).sub_const (4/3)).mul_const (t ^ 2)).const_add (4/3))
  exact (hf _ (radial_arg_pos hx ht)).comp x hz

private theorem weighted_continuous {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Ioi 0)) (hg : ContinuousOn g (Ioi 0)) :
    ContinuousOn (fun z : ℝ × ℝ =>
      f (4/3 + (z.1 - 4/3) * z.2 ^ 2) +
      4/3 * (1 - z.2 ^ 2) * g (4/3 + (z.1 - 4/3) * z.2 ^ 2)) strip :=
  (radial_comp hf).add ((continuousOn_const.mul
    (continuousOn_const.sub (continuous_snd.pow 2).continuousOn)).mul (radial_comp hg))

theorem continuousOn_integral_dP₂ {dp : ℝ → ℝ} (hdp : ContinuousOn dp (Ioi 0)) :
    ContinuousOn (fun y => ∫ t in (0 : ℝ)..1,
      dp (4/3 + (y - 4/3) * t ^ 2) * t ^ 2) (Ioi 0) := by
  apply unit_integral_continuousOn
  exact (radial_comp hdp).mul (continuous_snd.pow 2).continuousOn

theorem continuousOn_integral_dH₂ {dh ddp : ℝ → ℝ}
    (hdh : ContinuousOn dh (Ioi 0)) (hddp : ContinuousOn ddp (Ioi 0)) :
    ContinuousOn (fun y => ∫ t in (0 : ℝ)..1,
      (dh (4/3 + (y - 4/3) * t ^ 2) +
        4/3 * (1 - t ^ 2) * ddp (4/3 + (y - 4/3) * t ^ 2)) * t ^ 2) (Ioi 0) := by
  apply unit_integral_continuousOn
  exact (weighted_continuous hdh hddp).mul (continuous_snd.pow 2).continuousOn

/-- Differentiation of P₂ using a continuous first derivative of P₁. -/
theorem hasDerivAt_integral_P₂ {p dp : ℝ → ℝ}
    (hp : ∀ y, 0 < y → HasDerivAt p (dp y) y) (hdp : ContinuousOn dp (Ioi 0))
    {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun x => ∫ t in (0 : ℝ)..1, p (4/3 + (x - 4/3) * t ^ 2))
      (∫ t in (0 : ℝ)..1, dp (4/3 + (y - 4/3) * t ^ 2) * t ^ 2) y := by
  have hp' : ContinuousOn p (Ioi 0) := fun x hx => (hp x hx).continuousAt.continuousWithinAt
  refine unit_integral_hasDerivAt
    (d := fun x t => dp (4/3 + (x - 4/3) * t ^ 2) * t ^ 2) ?_ ?_ ?_ hy
  · exact radial_comp hp'
  · exact (radial_comp hdp).mul (continuous_snd.pow 2).continuousOn
  · exact fun _ hx _ ht => radial_deriv hp hx ht

/-- Differentiation of H₂ using the first derivative of H₁ and the
second derivative of P₁. The weight 4/3 (1 − t²) is independent of y. -/
theorem hasDerivAt_integral_H₂ {h dp dh ddp : ℝ → ℝ}
    (hh : ∀ y, 0 < y → HasDerivAt h (dh y) y)
    (hdp : ∀ y, 0 < y → HasDerivAt dp (ddp y) y)
    (hdh : ContinuousOn dh (Ioi 0)) (hddp : ContinuousOn ddp (Ioi 0))
    {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun x => ∫ t in (0 : ℝ)..1,
      h (4/3 + (x - 4/3) * t ^ 2) + 4/3 * (1 - t ^ 2) * dp (4/3 + (x - 4/3) * t ^ 2))
      (∫ t in (0 : ℝ)..1, (dh (4/3 + (y - 4/3) * t ^ 2) +
        4/3 * (1 - t ^ 2) * ddp (4/3 + (y - 4/3) * t ^ 2)) * t ^ 2) y := by
  have hh' : ContinuousOn h (Ioi 0) := fun x hx => (hh x hx).continuousAt.continuousWithinAt
  have hdp' : ContinuousOn dp (Ioi 0) := fun x hx => (hdp x hx).continuousAt.continuousWithinAt
  refine unit_integral_hasDerivAt
    (d := fun x t => (dh (4/3 + (x - 4/3) * t ^ 2) +
      4/3 * (1 - t ^ 2) * ddp (4/3 + (x - 4/3) * t ^ 2)) * t ^ 2) ?_ ?_ ?_ hy
  · exact weighted_continuous hh' hdp'
  · exact (weighted_continuous hdh hddp).mul (continuous_snd.pow 2).continuousOn
  · intro x hx t ht
    rw [add_mul, mul_assoc (4/3 * (1 - t ^ 2))]
    exact (radial_deriv hh hx ht).add ((radial_deriv hdp hx ht).const_mul _)

end ConwaySloane.Three

end
end
