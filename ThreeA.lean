module

public import DimensionThree
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# A direct lower bound for A₂ in dimension three

Write h = H₁, dh = H₁′ and dp = P₁′. Using the radial identity (8), the
derivative of t³ h(1 + (y − 1)t²) is t² (2 dp + h) at the same argument.
Monotonicity of dp and the sign of h then give a direct comparison with
the integral for 2 P₂′. This avoids the joint-density estimate in Lemma 4.3.
-/

@[expose] public section
noncomputable section

namespace ConwaySloane.Three

private def radialArg (a y t : ℝ) : ℝ := a + (y - a) * t ^ 2

private theorem radialArg_cont (a y : ℝ) : Continuous (radialArg a y) :=
  continuous_const.add (continuous_const.mul (continuous_id.pow 2))

private theorem radialArg_maps {a y : ℝ}
    (ha : a ∈ Set.Ioc (0 : ℝ) (3/2)) (hy : y ∈ Set.Ioc (0 : ℝ) (3/2)) :
    Set.MapsTo (radialArg a y) (Set.Icc (0 : ℝ) 1) (Set.Ioc (0 : ℝ) (3/2)) := by
  intro t ht
  have ht' : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  unfold radialArg
  rcases le_total a y with h | h
  · have hlo := mul_nonneg (sub_nonneg.mpr h) (sq_nonneg t)
    have hhi := mul_nonneg (sub_nonneg.mpr h) ht'
    exact ⟨by linarith [ha.1], by linarith [hy.2]⟩
  · have hlo := mul_nonneg (sub_nonneg.mpr h) ht'
    have hhi := mul_nonneg (sub_nonneg.mpr h) (sq_nonneg t)
    exact ⟨by linarith [hy.1], by linarith [ha.2]⟩

private theorem radial_primitive_deriv {h dh dp : ℝ → ℝ}
    (hd : ∀ z ∈ Set.Ioc (0 : ℝ) (3/2), HasDerivAt h (dh z) z)
    (he : ∀ z ∈ Set.Ioc (0 : ℝ) (3/2), h z + (z - 1) * dh z = dp z)
    {y t : ℝ} (hz : radialArg 1 y t ∈ Set.Ioc (0 : ℝ) (3/2)) :
    HasDerivAt (fun u => u ^ 3 * h (radialArg 1 y u))
      ((2 * dp (radialArg 1 y t) + h (radialArg 1 y t)) * t ^ 2) t := by
  have harg : HasDerivAt (radialArg 1 y) ((y - 1) * (2 * t)) t := by
    simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one] using!
      ((((hasDerivAt_id' t).pow 2).const_mul (y - 1)).const_add 1)
  have hc := ((hasDerivAt_id' t).pow 3).mul ((hd _ hz).comp t harg)
  rw [← he _ hz]
  convert hc using 1 <;> try rfl
  norm_num only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, mul_one, Function.comp_apply,
    radialArg]
  ring

/-- The stronger comparison H₁(y) ≤ 2 P₂′(y) on the lower interval. -/
theorem two_integral_ge_h {h dh dp : ℝ → ℝ}
    (hd : ∀ z ∈ Set.Ioc (0 : ℝ) (3/2), HasDerivAt h (dh z) z)
    (he : ∀ z ∈ Set.Ioc (0 : ℝ) (3/2), h z + (z - 1) * dh z = dp z)
    (hc : ContinuousOn dp (Set.Ioc (0 : ℝ) (3/2)))
    (hm : MonotoneOn dp (Set.Ioc (0 : ℝ) (3/2)))
    (hs : ∀ z ∈ Set.Ioc (0 : ℝ) (3/2), h z ≤ 0)
    {y : ℝ} (hy : 0 < y) (hu : y ≤ 3/2) :
    h y ≤ 2 * (∫ t in (0 : ℝ)..1, dp (4/3 + (y - 4/3) * t^2) * t^2) := by
  have hm₁ := radialArg_maps (a := 1) (by norm_num) (y := y) ⟨hy, hu⟩
  have hm₂ := radialArg_maps (a := 4/3) (by norm_num) (y := y) ⟨hy, hu⟩
  have hh : ContinuousOn h (Set.Ioc (0 : ℝ) (3/2)) :=
    fun z hz => (hd z hz).continuousAt.continuousWithinAt
  have hc₁ := hc.comp (radialArg_cont _ _).continuousOn hm₁
  have hc₂ := hc.comp (radialArg_cont _ _).continuousOn hm₂
  have hh₁ := hh.comp (radialArg_cont _ _).continuousOn hm₁
  let f (t : ℝ) := (2 * dp (radialArg 1 y t) + h (radialArg 1 y t)) * t ^ 2
  let g (t : ℝ) := dp (radialArg (4/3) y t) * t ^ 2
  have hf : ContinuousOn f (Set.Icc (0 : ℝ) 1) :=
    ((continuousOn_const.mul hc₁).add hh₁).mul (continuous_id.pow 2).continuousOn
  have hg : ContinuousOn (fun t => 2 * g t) (Set.Icc (0 : ℝ) 1) :=
    continuousOn_const.mul (hc₂.mul (continuous_id.pow 2).continuousOn)
  have hi := hf.intervalIntegrable_of_Icc (μ := MeasureTheory.volume) zero_le_one
  have hft : (∫ t in (0 : ℝ)..1, f t) = h y := by
    have hh' := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t => t ^ 3 * h (radialArg 1 y t))
      (fun t ht => radial_primitive_deriv hd he
        (hm₁ (by rw [Set.uIcc_of_le zero_le_one] at ht; exact ht))) hi
    simpa [f, radialArg] using hh'
  change h y ≤ 2 * (∫ t in (0 : ℝ)..1, g t)
  rw [← hft, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on zero_le_one hi
    (hg.intervalIntegrable_of_Icc zero_le_one)
  intro t ht
  have hz : radialArg 1 y t ≤ radialArg (4/3) y t := by
    unfold radialArg
    nlinarith [ht.1, ht.2]
  have hdp := hm (hm₁ ht) (hm₂ ht) hz
  have hh' := hs _ (hm₁ ht)
  unfold f g
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith only [hdp, hh']) (sq_nonneg t)

/-- Nonnegativity of A₂ from the integral formula for P₂′, without a
differentiation of A₂ or a strict monotonicity hypothesis. -/
theorem a_two_nonneg {h dh dp : ℝ → ℝ}
    (hd : ∀ z ∈ Set.Ioc (0 : ℝ) (3/2), HasDerivAt h (dh z) z)
    (he : ∀ z ∈ Set.Ioc (0 : ℝ) (3/2), h z + (z - 1) * dh z = dp z)
    (hc : ContinuousOn dp (Set.Ioc (0 : ℝ) (3/2)))
    (hm : MonotoneOn dp (Set.Ioc (0 : ℝ) (3/2)))
    (hs : ∀ z ∈ Set.Ioc (0 : ℝ) (3/2), h z ≤ 0)
    {y : ℝ} (hy : 0 < y) (hu : y ≤ 3/2) :
    0 ≤ 2 * (∫ t in (0 : ℝ)..1, dp (4/3 + (y - 4/3) * t^2) * t^2) - 3 * h y / 2 := by
  linarith only [two_integral_ge_h hd he hc hm hs hy hu, hs y ⟨hy, hu⟩]

end ConwaySloane.Three
end
end
