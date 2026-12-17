module

public import DimensionThree
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Triangle-level radial equations in dimension three

These are the two equations (8) at i = 2 for the integral expressions
obtained by conditioning on the last independent variable. The proof
integrates a derivative in the conditioning variable t.
-/

@[expose] public section
noncomputable section

open MeasureTheory

namespace ConwaySloane.Three

private def zArg (y t : ℝ) : ℝ := 4/3 + (y - 4/3) * t^2

private theorem zArg_cont (y : ℝ) : Continuous (zArg y) :=
  continuous_const.add (continuous_const.mul (continuous_id.pow 2))

private theorem zArg_deriv (y t : ℝ) :
    HasDerivAt (zArg y) ((y - 4/3) * (2 * t)) t := by
  simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one] using!
    ((((hasDerivAt_id' t).pow 2).const_mul (y - 4/3)).const_add (4/3))

private theorem zArg_maps {y : ℝ} (hy : 0 < y) :
    Set.MapsTo (zArg y) (Set.Icc (0 : ℝ) 1) (Set.Ioi 0) := by
  intro t ht
  change 0 < 4/3 + (y - 4/3) * t^2
  rcases le_total (4/3) y with h | h
  · exact add_pos_of_pos_of_nonneg (by norm_num) (mul_nonneg (sub_nonneg.mpr h) (sq_nonneg t))
  · have h₁ : 0 ≤ 1 - t^2 := by nlinarith [ht.1, ht.2]
    linarith [mul_nonneg (sub_nonneg.mpr h) h₁]

private theorem zArg_one (y : ℝ) : zArg y 1 = y := by simp [zArg]

/-- Integrating the derivative of t P₁(z) yields the equation for P₂. -/
theorem low_p2_ode {p dp : ℝ → ℝ}
    (hp : ∀ z, 0 < z → HasDerivAt p (dp z) z)
    (hc : ContinuousOn dp (Set.Ioi 0)) {y : ℝ} (hy : 0 < y) :
    (∫ t in (0 : ℝ)..1, p (4/3 + (y - 4/3) * t^2)) +
      2 * (y - 4/3) * (∫ t in (0 : ℝ)..1, dp (4/3 + (y - 4/3) * t^2) * t^2) =
      p y := by
  let f (t : ℝ) := p (zArg y t)
  let g (t : ℝ) := dp (zArg y t) * t^2
  have hp' : ContinuousOn p (Set.Ioi 0) :=
    fun z hz => (hp z hz).continuousAt.continuousWithinAt
  have hf : ContinuousOn f (Set.Icc 0 1) :=
    hp'.comp (zArg_cont y).continuousOn (zArg_maps hy)
  have hg : ContinuousOn g (Set.Icc 0 1) :=
    (hc.comp (zArg_cont y).continuousOn (zArg_maps hy)).mul (continuous_id.pow 2).continuousOn
  have hif := hf.intervalIntegrable_of_Icc (μ := volume) zero_le_one
  have hig := (hg.intervalIntegrable_of_Icc (μ := volume) zero_le_one).const_mul (2 * (y - 4/3))
  have hd (t : ℝ) (ht : t ∈ Set.uIcc (0 : ℝ) 1) :
      HasDerivAt (fun u => u * f u) (f t + 2 * (y - 4/3) * g t) t := by
    rw [Set.uIcc_of_le zero_le_one] at ht
    have hc' := (hp _ (zArg_maps hy ht)).comp t (zArg_deriv y t)
    convert (hasDerivAt_id' t).mul hc' using 1 <;> try rfl
    simp only [f, g, Function.comp_apply]
    ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hif.add hig)
  rw [intervalIntegral.integral_add hif hig, intervalIntegral.integral_const_mul,
    zero_mul, sub_zero, one_mul, show f 1 = p y by simp [f, zArg_one]] at h
  exact h

/-- Integrating the derivative of t (H₁(z) + (4/3)(1 − t²) P₁′(z))
introduces the additional term (8/3) P₂′ on the right. -/
theorem low_h2_ode {h dh dp ddp : ℝ → ℝ}
    (hh : ∀ z, 0 < z → HasDerivAt h (dh z) z)
    (hdp : ∀ z, 0 < z → HasDerivAt dp (ddp z) z)
    (hc : ContinuousOn dh (Set.Ioi 0)) (hc' : ContinuousOn ddp (Set.Ioi 0))
    {y : ℝ} (hy : 0 < y) :
    (∫ t in (0 : ℝ)..1, h (4/3 + (y - 4/3) * t^2) +
      4/3 * (1 - t^2) * dp (4/3 + (y - 4/3) * t^2)) +
      2 * (y - 4/3) * (∫ t in (0 : ℝ)..1, (dh (4/3 + (y - 4/3) * t^2) +
        4/3 * (1 - t^2) * ddp (4/3 + (y - 4/3) * t^2)) * t^2) =
      h y + 2 * (4/3) * (∫ t in (0 : ℝ)..1, dp (4/3 + (y - 4/3) * t^2) * t^2) := by
  let w (t : ℝ) := 4/3 * (1 - t^2)
  let f (t : ℝ) := h (zArg y t) + w t * dp (zArg y t)
  let g (t : ℝ) := (dh (zArg y t) + w t * ddp (zArg y t)) * t^2
  let j (t : ℝ) := dp (zArg y t) * t^2
  have hw : Continuous w :=
    continuous_const.mul (continuous_const.sub (continuous_id.pow 2))
  have hh' : ContinuousOn h (Set.Ioi 0) :=
    fun z hz => (hh z hz).continuousAt.continuousWithinAt
  have hp : ContinuousOn dp (Set.Ioi 0) :=
    fun z hz => (hdp z hz).continuousAt.continuousWithinAt
  have hp' := hp.comp (zArg_cont y).continuousOn (zArg_maps hy)
  have hf : ContinuousOn f (Set.Icc 0 1) :=
    (hh'.comp (zArg_cont y).continuousOn (zArg_maps hy)).add (hw.continuousOn.mul hp')
  have hg : ContinuousOn g (Set.Icc 0 1) :=
    ((hc.comp (zArg_cont y).continuousOn (zArg_maps hy)).add
      (hw.continuousOn.mul (hc'.comp (zArg_cont y).continuousOn (zArg_maps hy)))).mul
      (continuous_id.pow 2).continuousOn
  have hj : ContinuousOn j (Set.Icc 0 1) := hp'.mul (continuous_id.pow 2).continuousOn
  have hif := hf.intervalIntegrable_of_Icc (μ := volume) zero_le_one
  have hig := (hg.intervalIntegrable_of_Icc (μ := volume) zero_le_one).const_mul (2 * (y - 4/3))
  have hij := (hj.intervalIntegrable_of_Icc (μ := volume) zero_le_one).const_mul (2 * (4/3))
  have hd (t : ℝ) (ht : t ∈ Set.uIcc (0 : ℝ) 1) :
      HasDerivAt (fun u => u * f u)
        (f t + 2 * (y - 4/3) * g t - 2 * (4/3) * j t) t := by
    rw [Set.uIcc_of_le zero_le_one] at ht
    have h₁ := (hh _ (zArg_maps hy ht)).comp t (zArg_deriv y t)
    have h₂ := (hdp _ (zArg_maps hy ht)).comp t (zArg_deriv y t)
    have h₃ : HasDerivAt w (4/3 * (-(2 * t))) t := by
      simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one] using!
        ((((hasDerivAt_id' t).pow 2).const_sub 1).const_mul (4/3))
    convert (hasDerivAt_id' t).mul (h₁.add (h₃.mul h₂)) using 1 <;> try rfl
    simp only [f, g, j, Function.comp_apply, Pi.add_apply, Pi.mul_apply]
    ring
  have hft := intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((hif.add hig).sub hij)
  rw [intervalIntegral.integral_sub (hif.add hig) hij, intervalIntegral.integral_add hif hig,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    zero_mul, sub_zero, one_mul, show f 1 = h y by simp [f, w, zArg_one]] at hft
  exact sub_eq_iff_eq_add.mp hft

end ConwaySloane.Three
end
end
