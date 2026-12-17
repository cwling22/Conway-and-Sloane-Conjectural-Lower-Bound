module

public import P285Gaussian
public import P285Transform
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# The polynomial Gaussian on three-dimensional Euclidean space

Differentiate the Gaussian integral in its positive rate parameter.
A Gaussian at half the original rate dominates every differentiated
integrand locally. This gives the Fourier formula for the complete
coefficient list, with the normalization used for Poisson summation.
-/

@[expose] public section
noncomputable section

open MeasureTheory Real Filter Set Function
open scoped FourierTransform RealInnerProductSpace Real Topology
namespace ConwaySloane.Paper285

private def moment (k : ℕ) (r : ℝ) (x : E) : ℝ :=
  Real.exp (-r * ‖x‖^2) * (‖x‖^2)^k

private lemma moment_int (k : ℕ) {r : ℝ} (hr : 0 < r) : Integrable (moment k r) := by
  have hh : HasTemperateGrowth (fun x : E => (‖x‖^2)^k) := by
    induction k with
    | zero => simp only [pow_zero]; exact HasTemperateGrowth.const _
    | succ k ih =>
      simp only [pow_succ _ k]
      exact ih.mul (hasTemperateGrowth_norm_sq E)
  obtain ⟨g, hg⟩ := gaussian_schwartz hr hh
  have he : moment k r = g := funext fun x => (hg x).symm
  rw [he]
  exact g.integrable

private def integrand (k : ℕ) (w : E) (r : ℝ) (x : E) : ℂ :=
  𝐞 (-⟪x,w⟫) • (moment k r x : ℂ)

private lemma integrand_int (k : ℕ) (w : E) {r : ℝ} (hr : 0 < r) :
    Integrable (integrand k w r) :=
  (Real.fourierIntegral_convergent_iff w).2 (moment_int k hr).ofReal

private lemma integrand_deriv (k : ℕ) (w x : E) (r : ℝ) :
    HasDerivAt (fun a => integrand k w a x) (-integrand (k+1) w r x) r := by
  have hm : HasDerivAt (fun a => moment k a x) (-moment (k+1) r x) r := by
    unfold moment
    convert! (((hasDerivAt_id' r).neg.mul_const (‖x‖^2)).exp.mul_const ((‖x‖^2)^k)) using 1
    simp only [Pi.neg_apply]
    ring
  have H := hm.ofReal_comp.const_smul (𝐞 (-⟪x,w⟫))
  rw [Complex.ofReal_neg, smul_neg] at H
  exact H

private lemma diff_under (k : ℕ) (w : E) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun a => ∫ x, integrand k w a x) (-(∫ x, integrand (k+1) w r x)) r := by
  have hh := half_pos hr
  have hn : Ioi (r/2) ∈ 𝓝 r := Ioi_mem_nhds (half_lt_self hr)
  have D := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := integrand k w) (F' := fun a x => -integrand (k+1) w a x) hn
    (by filter_upwards [hn] with a ha using (integrand_int k w (hh.trans ha)).aestronglyMeasurable)
    (integrand_int k w hr) (integrand_int (k+1) w hr).neg.aestronglyMeasurable
    (by
      filter_upwards with x a ha
      simp only [norm_neg, integrand, Circle.smul_def, norm_smul, Circle.norm_coe, one_mul,
        Complex.norm_real, Real.norm_eq_abs, moment]
      rw [abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (neg_le_neg (le_of_lt ha)) (sq_nonneg _))) (by positivity))
    (moment_int (k+1) hh) (by filter_upwards with x a _ using integrand_deriv k w x a)
  simpa only [integral_neg] using D.2

private lemma transform_moment (k : ℕ) (w : E) {r : ℝ} (hr : 0 < r) :
    ∫ x, integrand k w r x = (transform k (π^2 * ‖w‖^2) r : ℂ) := by
  induction k generalizing r with
  | zero =>
    change 𝓕 (fun x => (moment 0 r x : ℂ)) w = _
    have hb : 0 < (r : ℂ).re := hr
    simp only [moment, pow_zero, mul_one, Complex.ofReal_exp, Complex.ofReal_mul,
      Complex.ofReal_neg, Complex.ofReal_pow]
    rw [fourier_gaussian_innerProductSpace hb, transform, Qk_zero, pow_zero, div_one, mul_one,
      Complex.ofReal_mul, Complex.ofReal_cpow (by positivity)]
    simp [E, Complex.ofReal_exp, neg_div, neg_mul]
  | succ k ih =>
    have H := (diff_under k w hr).congr_of_eventuallyEq
      (f₁ := fun a => (transform k (π^2 * ‖w‖^2) a : ℂ))
      (by filter_upwards [Ioi_mem_nhds hr] with a ha using (ih ha).symm)
    have h := H.unique (transform_deriv k (π^2 * ‖w‖^2) hr).ofReal_comp
    simpa only [Complex.ofReal_neg, neg_inj] using h

private def sumTerm (l : List ℤ) (k : ℕ) (w : E) (x : E) : ℂ :=
  (↑(t^k * eval l (t * ‖x‖^2)) : ℂ) * integrand k w t x

private lemma sumTerm_cons (a : ℤ) (l : List ℤ) (k : ℕ) (w : E) :
    sumTerm (a::l) k w = fun x =>
      ((↑((a:ℝ) * t^k)) : ℂ) * integrand k w t x + sumTerm l (k+1) w x := by
  ext1 x
  simp only [sumTerm, integrand, moment, Circle.smul_def, smul_eq_mul, eval_cons,
    Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_pow]
  ring

private lemma ht_pos : 0 < t := by norm_num [t]

private lemma fourier_list (l : List ℤ) (k : ℕ) (w : E) :
    Integrable (sumTerm l k w) ∧
    ∫ x, sumTerm l k w x = (↑((π/t)^(3/2:ℝ) * Real.exp (-(π^2*‖w‖^2/t)) *
      qLinear k (π^2*‖w‖^2/t) l) : ℂ) := by
  induction l generalizing k with
  | nil =>
    have hz : sumTerm [] k w = fun _ => 0 := by ext1; simp [sumTerm]
    rw [hz]
    simp [qLinear]
  | cons a l ih =>
    rw [sumTerm_cons]
    have hi := (integrand_int k w ht_pos).const_mul ((↑((a:ℝ) * t^k)) : ℂ)
    obtain ⟨hl, he⟩ := ih (k+1)
    refine ⟨hi.add hl, ?_⟩
    rw [integral_add hi hl, integral_const_mul, he, transform_moment k w ht_pos,
      ← Complex.ofReal_mul, ← Complex.ofReal_add, qLinear, transform]
    apply congrArg Complex.ofReal
    have := ht_pos
    field_simp

def fhat (w : E) : ℝ :=
  (π / t) ^ (3/2:ℝ) * Real.exp (-(π^2 * ‖w‖^2 / t)) * Q (π^2 * ‖w‖^2 / t)

/-- Fourier transform for the exact degree-21 test function. -/
theorem fourier_f (w : E) : 𝓕 (fun x => (f x : ℂ)) w = (fhat w : ℂ) := by
  have he : (fun x => 𝐞 (-⟪x,w⟫) • (f x : ℂ)) = fun x =>
      sumTerm nums 0 w x / (↑(denom:ℝ) : ℂ) := by
    funext x
    change 𝐞 (-⟪x,w⟫) • (↑(Real.exp (-t * ‖x‖^2) *
      (eval nums (t * ‖x‖^2) / denom)) : ℂ) = _
    simp only [sumTerm, integrand, moment, pow_zero, mul_one, one_mul, Circle.smul_def,
      smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_div]
    ring
  rw [Real.fourier_eq, he, integral_div, (fourier_list nums 0 w).2, ← Complex.ofReal_div,
      fhat, Q, mul_div_assoc]

end ConwaySloane.Paper285
end
end
