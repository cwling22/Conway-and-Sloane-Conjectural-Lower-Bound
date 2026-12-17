module

public import AsymptoticComparison
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# A direct uniform estimate for the Schläfli function
-/

/-!
## Leading coefficient in the Schläfli recursion

The two-step recurrence uses the Gamma functional equation. Its initial
values come from Γ(1/2) = √π and Γ(2) = 1.
-/

@[expose] public section

noncomputable section

open scoped Real

namespace ConwaySloane

/-- Leading coefficient of fₙ(n−1+t) at the left endpoint. -/
def coeff (n : ℕ) : ℝ :=
  Real.sqrt n * (2 : ℝ)^n * Real.Gamma ((n : ℝ) / 2 + 1) /
    (Real.pi ^ ((n : ℝ) / 2) * (n.factorial : ℝ)^2)

theorem coeff_pos {n : ℕ} (hn : 0 < n) : 0 < coeff n := by
  have hg := Real.Gamma_pos_of_pos (show (0 : ℝ) < n / 2 + 1 by positivity)
  have hf := Nat.factorial_pos n
  unfold coeff
  positivity

theorem coeff_one : coeff 1 = 1 := by
  rw [coeff, Nat.cast_one, Real.Gamma_add_one (by norm_num : (1 : ℝ) / 2 ≠ 0),
    Real.Gamma_one_half_eq, ← Real.sqrt_eq_rpow, Real.sqrt_one, Nat.factorial_one,
    Nat.cast_one, pow_one]
  field_simp

theorem coeff_two : coeff 2 = Real.sqrt 2 / Real.pi := by
  rw [coeff, Nat.cast_ofNat, div_self (by norm_num : (2 : ℝ) ≠ 0), Real.rpow_one,
    Real.Gamma_add_one one_ne_zero, Real.Gamma_one]
  norm_num [Nat.factorial]
  ring

/-- The factor on the left is the power, the denominator at the endpoint
and the factor π from the integral in the Schläfli recursion. -/
theorem coeff_step (k : ℕ) :
    coeff (k + 3) * (((k : ℝ) + 2) / 2) * ((k : ℝ) + 2) *
      Real.sqrt (((k : ℝ) + 2)^2 - 1) * Real.pi = coeff (k + 1) := by
  have hs : Real.sqrt (((k : ℝ) + 2)^2 - 1) =
      Real.sqrt ((k : ℝ) + 3) * Real.sqrt ((k : ℝ) + 1) := by
    rw [← Real.sqrt_mul (by positivity)]
    congr 1
    ring
  have hu : ((k : ℝ) + 3) / 2 = ((k : ℝ) + 1) / 2 + 1 := by ring
  have hf := Nat.factorial_pos (k + 1)
  unfold coeff
  rw [Nat.factorial_succ (k + 2), Nat.factorial_succ (k + 1),
    show (2 : ℝ) ^ (k + 3) = 2 ^ (k + 1) * 4 by rw [pow_succ, pow_succ _ (k + 1)]; ring]
  push_cast
  rw [hs, Real.Gamma_add_one (by positivity : ((k : ℝ) + 3) / 2 ≠ 0),
    hu, Real.rpow_add_one Real.pi_ne_zero]
  field_simp
  ring_nf
  rw [Real.sq_sqrt (by positivity)]
  ring

end ConwaySloane

end

end

/-!
## Schläfli's recurrence on a fixed interval

Translating the integration variable gives all dimensions the same lower
endpoint. This also keeps the singularity at the first nonconstant base
case out of the integrands in the recursion.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped Real Topology

namespace ConwaySloane

/-- The function fₘ₊₁ on its last unit interval, in local coordinates. -/
def shifted (m : ℕ) (x : ℝ) : ℝ := schlafli (m + 1) ((m : ℝ) + x)

private def stepIntegrand (k : ℕ) (t : ℝ) : ℝ :=
  shifted k t / (((k : ℝ) + 2 + t) * Real.sqrt (((k : ℝ) + 2 + t) ^ 2 - 1))

private theorem shifted_step (k : ℕ) :
    shifted (k + 2) = fun x => (∫ t in (0 : ℝ)..x, stepIntegrand k t) / π := by
  funext x
  let F (t : ℝ) := schlafli (k + 1) (t - 2) / (t * Real.sqrt (t ^ 2 - 1))
  have he : stepIntegrand k = fun t => F ((k : ℝ) + 2 + t) := by
    funext t
    unfold F stepIntegrand shifted
    rw [show (k : ℝ) + 2 + t - 2 = (k : ℝ) + t by ring]
  rw [he, intervalIntegral.integral_comp_add_left F, add_zero]
  unfold shifted
  rw [Nat.cast_add, Nat.cast_ofNat]
  rfl

private theorem continuous_stepIntegrand (k : ℕ)
    (ih : ContinuousOn (shifted k) (Set.Icc 0 1)) :
    ContinuousOn (stepIntegrand k) (Set.Icc 0 1) := by
  have hc : Continuous (fun t : ℝ => (k : ℝ) + 2 + t) := continuous_const.add continuous_id
  exact ih.div (hc.mul ((hc.pow 2).sub continuous_const).sqrt).continuousOn (by
    intro t ht
    have ha : 2 ≤ (k : ℝ) + 2 + t := by linarith [ht.1, Nat.cast_nonneg (α := ℝ) k]
    exact (mul_pos (by linarith) (Real.sqrt_pos.mpr (by nlinarith))).ne')

/-- Continuity up to both endpoints, including the base case f₂. -/
theorem shifted_continuous : ∀ m : ℕ, ContinuousOn (shifted m) (Set.Icc 0 1)
  | 0 => by
      unfold shifted
      simp only [schlafli]
      exact continuousOn_const
  | 1 => by
      unfold shifted
      simp only [schlafli, Nat.cast_one]
      have hd : ContinuousOn (fun t : ℝ => 1 / (1 + t)) (Set.Icc 0 1) := by
        refine continuousOn_const.div (continuous_const.add continuous_id).continuousOn ?_
        intro t ht
        exact (add_pos_of_pos_of_nonneg zero_lt_one ht.1).ne'
      exact (Real.continuous_arccos.comp_continuousOn hd).div_const _
  | k + 2 => by
      rw [shifted_step]
      have hi : IntegrableOn (stepIntegrand k) (Set.uIcc 0 1) volume := by
        rw [Set.uIcc_of_le zero_le_one]
        exact (continuous_stepIntegrand k (shifted_continuous k)).integrableOn_Icc
      have hc := intervalIntegral.continuousOn_primitive_interval hi
      rw [Set.uIcc_of_le zero_le_one] at hc
      exact hc.div_const _

theorem shifted_zero (k : ℕ) : shifted (k + 2) 0 = 0 := by
  simp [shifted_step]

/-- On the open interval the fundamental theorem of calculus evaluates
the derivative using the function two dimensions lower. -/
theorem shifted_deriv (k : ℕ) {x : ℝ} (hx : x ∈ Set.Ioo 0 1) :
    HasDerivAt (shifted (k + 2))
      (shifted k x / (((k : ℝ) + 2 + x) * Real.sqrt (((k : ℝ) + 2 + x) ^ 2 - 1)) / π)
      x := by
  rw [shifted_step]
  have hc := continuous_stepIntegrand k (shifted_continuous k)
  have hn : Set.Icc (0 : ℝ) 1 ∈ 𝓝 x := Icc_mem_nhds hx.1 hx.2
  have hi : IntervalIntegrable (stepIntegrand k) volume 0 x :=
    (hc.mono (Set.Icc_subset_Icc le_rfl hx.2.le)).intervalIntegrable_of_Icc hx.1.le
  exact (intervalIntegral.integral_hasDerivAt_right hi
    ⟨_, hn, hc.aestronglyMeasurable measurableSet_Icc⟩ (hc.continuousAt hn)).div_const π

end ConwaySloane

end

end

/-!
## The kernel in Schläfli's recurrence

The estimates below are algebraic. They hold for m ≥ 2 without an asymptotic
hypothesis on the Schläfli function.
-/

@[expose] public section

noncomputable section

namespace ConwaySloane

/-- Ratio of the weight at m + x to the weight at m. -/
def kernel (m x : ℝ) : ℝ :=
  m * Real.sqrt (m ^ 2 - 1) / ((m + x) * Real.sqrt ((m + x) ^ 2 - 1))

theorem kernel_nonneg {m x : ℝ} (hm : 2 ≤ m) (hx : 0 ≤ x) : 0 ≤ kernel m x := by
  have hm' : 0 < m := by linarith
  unfold kernel
  positivity

theorem kernel_le_one {m x : ℝ} (hm : 2 ≤ m) (hx : 0 ≤ x) : kernel m x ≤ 1 := by
  have hm' : 0 < m := by linarith
  have hs : 0 < Real.sqrt ((m + x) ^ 2 - 1) := Real.sqrt_pos.mpr (by nlinarith)
  rw [kernel, div_le_one (by positivity)]
  exact mul_le_mul (by linarith) (Real.sqrt_le_sqrt (by nlinarith))
    (Real.sqrt_nonneg _) (by positivity)

/-- The tangent estimate for the reciprocal square root. -/
private theorem sqrt_ratio_lower {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    1 - (b - a) / (2 * a) ≤ Real.sqrt a / Real.sqrt b := by
  have hu := Real.sqrt_pos.mpr ha
  have hv := Real.sqrt_pos.mpr hb
  have h : 0 ≤ (Real.sqrt b - Real.sqrt a) ^ 2 * (Real.sqrt b + 2 * Real.sqrt a) :=
    by positivity
  have he : (Real.sqrt b - Real.sqrt a) ^ 2 * (Real.sqrt b + 2 * Real.sqrt a) =
      b * Real.sqrt b - 3 * a * Real.sqrt b + 2 * a * Real.sqrt a := by
    calc
      _ = Real.sqrt b ^ 2 * Real.sqrt b - 3 * Real.sqrt a ^ 2 * Real.sqrt b +
          2 * Real.sqrt a ^ 2 * Real.sqrt a := by ring
      _ = _ := by rw [Real.sq_sqrt ha.le, Real.sq_sqrt hb.le]
  rw [he] at h
  field_simp
  linarith

private theorem kernel_lower {m x : ℝ} (hm : 2 ≤ m) (hx : 0 ≤ x) :
    1 - 2 * x / m - (2 * x / m ^ 3 + 3 * x ^ 2 / m ^ 2) ≤ kernel m x := by
  have hm' : 0 < m := by linarith
  have ha : 0 < m ^ 2 - 1 := by nlinarith
  have hb : 0 < (m + x) ^ 2 - 1 := by nlinarith
  have hu : m / (m + x) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have hv : Real.sqrt (m ^ 2 - 1) / Real.sqrt ((m + x) ^ 2 - 1) ≤ 1 :=
    (div_le_one (Real.sqrt_pos.mpr hb)).mpr (Real.sqrt_le_sqrt (by nlinarith))
  have hprod := mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hv)
  have hu' : 1 - x / m ≤ m / (m + x) := by
    field_simp
    nlinarith [sq_nonneg x]
  have hv' := sqrt_ratio_lower ha hb
  have hd : ((m + x) ^ 2 - 1 - (m ^ 2 - 1)) / (2 * (m ^ 2 - 1)) =
      x / m + x / (m * (m ^ 2 - 1)) + x ^ 2 / (2 * (m ^ 2 - 1)) := by
    field_simp
    ring
  rw [hd] at hv'
  have he₁ : x / (m * (m ^ 2 - 1)) ≤ 2 * x / m ^ 3 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg (mul_nonneg hx hm'.le) (show 0 ≤ m ^ 2 - 2 by nlinarith)]
  have he₂ : x ^ 2 / (2 * (m ^ 2 - 1)) ≤ 3 * x ^ 2 / m ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg (sq_nonneg x) (show 0 ≤ 5 * m ^ 2 - 6 by nlinarith)]
  rw [kernel, ← div_mul_div_comm, mul_div_assoc 2 x m]
  linarith only [hprod, hu', hv', he₁, he₂]

private theorem kernel_upper {m x : ℝ} (hm : 2 ≤ m) (hx : 0 ≤ x) :
    kernel m x ≤ 1 - 2 * x / m + 3 * x ^ 2 / m ^ 2 := by
  have hm' : 0 < m := by linarith
  have ha : 0 < m ^ 2 - 1 := by nlinarith
  have hb : 0 < (m + x) ^ 2 - 1 := by nlinarith
  have hs := Real.sqrt_pos.mpr hb
  have hv : Real.sqrt (m ^ 2 - 1) / Real.sqrt ((m + x) ^ 2 - 1) ≤ m / (m + x) := by
    rw [div_le_div_iff₀ hs (by positivity), ← sq_le_sq₀ (by positivity) (by positivity),
      mul_pow, mul_pow, Real.sq_sqrt ha.le, Real.sq_sqrt hb.le]
    nlinarith
  rw [kernel, ← div_mul_div_comm]
  refine (mul_le_mul_of_nonneg_left hv (show 0 ≤ m / (m + x) by positivity)).trans ?_
  field_simp
  nlinarith [show 0 ≤ x ^ 3 * (4 * m + 3 * x) by positivity]

/-- First-order expansion with explicit errors, uniformly for 0 ≤ x ≤ 1. -/
theorem kernel_bounds {m x : ℝ} (hm : 2 ≤ m) (hx : 0 ≤ x) (_hx' : x ≤ 1) :
    1 - 2 * x / m - (2 * x / m ^ 3 + 3 * x ^ 2 / m ^ 2) ≤ kernel m x ∧
    kernel m x ≤ 1 - 2 * x / m + 3 * x ^ 2 / m ^ 2 :=
  ⟨kernel_lower hm hx, kernel_upper hm hx⟩

end ConwaySloane

end

end

/-!
## An error barrier for the Schläfli recurrence

The estimates below control both signs of the pointwise kernel error
uniformly on the interval from zero to one.
-/

@[expose] public section

noncomputable section

namespace ConwaySloane

def width (m x : ℝ) : ℝ := 64 * (x + x ^ 2) / (m + 16)

def slope (m x : ℝ) : ℝ := 64 * (1 + 2 * x) / (m + 16)

/-- The change of scale leaves a positive margin, including at m = 2. -/
private theorem barrier_margin {m x K : ℝ} (hm : 2 ≤ m)
    (hx : 0 ≤ x) (hx' : x ≤ 1) (hk : K ≤ 1)
    (hu : K ≤ 1 - 2 * x / m + 3 * x ^ 2 / m ^ 2) :
    1 / (2 * m ^ 2) ≤ 1 - 2 * x / m + 2 / m - K * (1 + 2 / (m + 14)) := by
  have hm0 : 0 < m := by linarith
  have h₁ : 1 / (2 * m ^ 2) + 3 / m ^ 2 ≤ 2 / m - 2 / (m + 14) := by
    field_simp
    linarith
  have h₂ : 3 * x ^ 2 / m ^ 2 ≤ 3 / m ^ 2 := by
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    nlinarith
  have h₃ : K * (2 / (m + 14)) ≤ 2 / (m + 14) :=
    mul_le_of_le_one_left (by positivity) hk
  linarith only [hu, h₁, h₂, h₃]

/-- Comparison with the derivative of the proposed error barrier. -/
theorem barrier_step {m x K : ℝ} (hm : 2 ≤ m) (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hk : K ≤ 1)
    (hl : 1 - 2 * x / m - (2 * x / m ^ 3 + 3 * x ^ 2 / m ^ 2) ≤ K)
    (hu : K ≤ 1 - 2 * x / m + 3 * x ^ 2 / m ^ 2) :
    |K - (1 - 2 * x / m)| + K * width (m - 2) x ≤
      (1 - 2 * x / m) * width m x + 2 * x / m * slope m x := by
  have hm0 : 0 < m := by linarith
  have he : |K - (1 - 2 * x / m)| ≤ 2 * x / m ^ 3 + 3 * x ^ 2 / m ^ 2 := by
    refine abs_le.mpr ⟨by linarith only [hl], ?_⟩
    linarith only [hu, show 0 ≤ 2 * x / m ^ 3 by positivity]
  have hlin : 2 * x / m ^ 3 ≤ 1 / (2 * m ^ 2) * width m x := by
    unfold width
    field_simp
    nlinarith only [mul_nonneg (sub_nonneg.mpr hm) hx, hx,
      mul_nonneg (sq_nonneg x) hm0.le]
  have hquad : 3 * x ^ 2 / m ^ 2 ≤ 128 * x ^ 2 / (m * (m + 16)) := by
    field_simp
    nlinarith only [mul_nonneg (sub_nonneg.mpr hm) (sq_nonneg x), sq_nonneg x]
  have hw : 0 ≤ width m x := by unfold width; positivity
  have hmargin := mul_le_mul_of_nonneg_right (barrier_margin hm hx hx' hk hu) hw
  refine (add_le_add_left (he.trans (add_le_add (hlin.trans hmargin) hquad)) _).trans_eq ?_
  unfold width slope
  rw [show m - 2 + 16 = m + 14 by ring]
  field_simp
  ring

end ConwaySloane

end

end

/-!
## An elementary estimate for the base case of the Schläfli recursion
-/

@[expose] public section

noncomputable section

open scoped Real

namespace ConwaySloane

/-- Bounding the half angle by its sine and tangent gives uniform
upper and lower estimates on the whole interval 0 ≤ x ≤ 1. -/
theorem arcsec_bound {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    (1 - x) * Real.sqrt (2 * x) ≤ Real.arccos (1 / (1 + x)) ∧
      Real.arccos (1 / (1 + x)) ≤ Real.sqrt (2 * x) := by
  let t := Real.arccos (1 / (1 + x)) / 2
  have ht : 0 ≤ t := div_nonneg (Real.arccos_nonneg _) (by norm_num)
  have ht' : t < π / 2 :=
    div_lt_div_of_pos_right (Real.arccos_lt_pi.mpr (by
      linarith [show 0 < 1 / (1 + x) by positivity])) (by norm_num)
  have hdouble : 2 * t = Real.arccos (1 / (1 + x)) := by unfold t; ring
  have hc : Real.cos (2 * t) = 1 / (1 + x) := by
    rw [hdouble]
    exact Real.cos_arccos (by linarith [show 0 < 1 / (1 + x) by positivity])
      ((div_le_iff₀ (by positivity)).mpr (by linarith))
  have hs : Real.sin t ^ 2 = x / (2 * (1 + x)) := by
    rw [Real.cos_two_mul_eq_one_sub] at hc
    field_simp at hc ⊢
    linarith
  have hcs : Real.cos t ^ 2 = (2 + x) / (2 * (1 + x)) := by
    rw [Real.cos_two_mul] at hc
    field_simp at hc ⊢
    linarith
  rw [← hdouble]
  constructor
  · have hlo : (1 - x) ^ 2 ≤ 1 / (1 + x) := by
      calc
        _ ≤ 1 - x := by nlinarith
        _ ≤ _ := (le_div_iff₀ (by positivity)).mpr (by nlinarith)
    have hsin := Real.sin_nonneg_of_nonneg_of_le_pi ht (by linarith [Real.pi_pos])
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.sin_le ht) (by norm_num : (0 : ℝ) ≤ 2))
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt (by positivity), mul_pow, hs]
    convert mul_le_mul_of_nonneg_right hlo (by positivity : 0 ≤ 2 * x) using 1
    field_simp
  · refine (mul_le_mul_of_nonneg_left (Real.le_tan ht ht') (by norm_num : (0 : ℝ) ≤ 2)).trans ?_
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow, Real.tan_eq_sin_div_cos, div_pow, hs, hcs]
    field_simp
    nlinarith

end ConwaySloane

end

end

/-!
## The comparison functions for Schläfli's recurrence

The sign parameter s is +1 or -1 in applications. Factoring the derivative
puts the upper and lower bounds on the same scale as the integral kernel.
-/

@[expose] public section

noncomputable section

namespace ConwaySloane

def envelope (m c s x : ℝ) : ℝ :=
  c * x ^ (m / 2) * Real.exp (-x) * (1 + s * width m x)

theorem envelope_continuous {m : ℝ} (hm : 0 ≤ m) (c s : ℝ) :
    Continuous (envelope m c s) := by
  have hp : Continuous (fun x : ℝ => x ^ (m / 2)) :=
    Real.continuous_rpow_const (by positivity)
  unfold envelope width
  fun_prop

theorem envelope_deriv {m x : ℝ} (hm : 0 < m) (hx : 0 < x) (c s : ℝ) :
    HasDerivAt (envelope m c s)
      (c * (m / 2) * x ^ ((m - 2) / 2) * Real.exp (-x) *
        ((1 - 2 * x / m) * (1 + s * width m x) + s * (2 * x / m) * slope m x)) x := by
  have hw : HasDerivAt (width m) (slope m x) x := by
    have hi := hasDerivAt_id' x
    convert! ((hi.add (hi.pow 2)).const_mul 64).div_const (m + 16) using 1
    simp [slope]
  have hp := Real.hasDerivAt_rpow_const (x := x) (p := m / 2) (.inl hx.ne')
  have he := (hasDerivAt_id' x).neg.exp
  have hs := (hw.const_mul s).const_add 1
  have h := ((hp.const_mul c).mul he).mul hs
  have hpow : x ^ (m / 2) = x ^ ((m - 2) / 2) * x := by
    rw [← Real.rpow_add_one hx.ne', show (m - 2) / 2 + 1 = m / 2 by ring]
  convert! h using 1
  simp only [Pi.mul_apply, Pi.neg_apply, hpow, show m / 2 - 1 = (m - 2) / 2 by ring]
  field_simp
  ring

end ConwaySloane

end

end

/-!
## Base cases of the Schläfli comparison

The first two widths absorb the exponential factor. For the second
case, the half-angle inequalities bound the remaining arccosine.
-/

@[expose] public section

noncomputable section

open scoped Real

namespace ConwaySloane

private theorem exp_width_base {m x : ℝ} (hm : m ∈ Set.Icc (0 : ℝ) 1)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    Real.exp (-x) * (1 + (-1) * width m x) ≤ 1 - x ∧
      1 ≤ Real.exp (-x) * (1 + 1 * width m x) := by
  have hw : x + x ^ 2 ≤ width m x := by
    unfold width
    rw [le_div_iff₀ (by linarith [hm.1])]
    exact mul_le_mul_of_nonneg_left (by linarith [hm.2] : m + 16 ≤ 64)
      (add_nonneg hx.1 (sq_nonneg x)) |>.trans_eq (mul_comm _ _)
  have h := Real.abs_exp_sub_one_sub_id_le (show |x| ≤ 1 by rw [abs_of_nonneg hx.1]; exact hx.2)
  rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _), le_inv_mul_iff₀ (Real.exp_pos _)]
  constructor
  · have hlo := mul_le_mul_of_nonneg_right (Real.one_le_exp hx.1) (sub_nonneg.mpr hx.2)
    linarith [sq_nonneg x]
  · linarith [le_trans (le_abs_self _) h]

theorem envelope_zero_case {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    envelope 0 (coeff 1) (-1) x ≤ schlafli 1 (0 + x) ∧
      schlafli 1 (0 + x) ≤ envelope 0 (coeff 1) 1 x := by
  have h := exp_width_base (m := 0) ⟨le_rfl, zero_le_one⟩ hx
  simp only [envelope, coeff_one, zero_div, Real.rpow_zero, one_mul, schlafli]
  exact ⟨h.1.trans (sub_le_self _ hx.1), by simpa only [one_mul] using h.2⟩

theorem envelope_one_case {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    envelope 1 (coeff 2) (-1) x ≤ schlafli 2 (1 + x) ∧
      schlafli 2 (1 + x) ≤ envelope 1 (coeff 2) 1 x := by
  have h := exp_width_base (m := 1) ⟨zero_le_one, le_rfl⟩ hx
  have ha := arcsec_bound hx.1 hx.2
  have he (s : ℝ) : envelope 1 (coeff 2) s x =
      Real.sqrt (2 * x) * (Real.exp (-x) * (1 + s * width 1 x)) / π := by
    rw [envelope, coeff_two, ← Real.sqrt_eq_rpow, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  simp only [he, schlafli]
  constructor
  · apply div_le_div_of_nonneg_right _ Real.pi_pos.le
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right h.1 (Real.sqrt_nonneg _)).trans ha.1
  · apply div_le_div_of_nonneg_right _ Real.pi_pos.le
    exact ha.2.trans (le_mul_of_one_le_right (Real.sqrt_nonneg _) h.2)

end ConwaySloane

end

end

/-!
## Comparison along the two-step Schläfli recurrence

Take m = n - 1 and 0 ≤ x ≤ 1. We bound fₙ(m + x) above and below by
coeff n times x^(m/2) exp(-x) times (1 ± width m x). The two comparisons
are propagated by differentiating, using the recurrence and matching the
functions at zero. This argument does not use a Schläfli asymptotic formula.
-/

@[expose] public section
noncomputable section

open scoped Real

namespace ConwaySloane

private theorem cmp_of_derivatives {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 1)) (hg : ContinuousOn g (Set.Icc 0 1))
    (h0 : f 0 ≤ g 0)
    (hd : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∃ a b : ℝ, HasDerivAt f a t ∧ HasDerivAt g b t ∧ a ≤ b)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : f x ≤ g x := by
  have hm : MonotoneOn (g - f) (Set.Icc (0 : ℝ) 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) (hg.sub hf) ?_ ?_
    · rw [interior_Icc]
      intro t ht
      obtain ⟨a, b, h₁, h₂, _⟩ := hd t ht
      exact (h₂.sub h₁).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      obtain ⟨a, b, h₁, h₂, hab⟩ := hd t ht
      rw [(h₂.sub h₁).deriv]
      exact sub_nonneg.mpr hab
  exact sub_nonneg.mp ((sub_nonneg.mpr h0).trans (hm ⟨le_rfl, zero_le_one⟩ hx hx.1))

/-- Multiplication by the kernel preserves the two derivative inequalities. -/
private theorem derivative_factors {m t : ℝ} (hm : 2 ≤ m) (ht : t ∈ Set.Ioo 0 1) :
    (1 - 2*t/m) * (1 + (-1) * width m t) + (-1)*(2*t/m)*slope m t ≤
      kernel m t * (1 + (-1) * width (m-2) t) ∧
    kernel m t * (1 + 1 * width (m-2) t) ≤
      (1 - 2*t/m) * (1 + 1 * width m t) + 1*(2*t/m)*slope m t := by
  obtain ⟨hl, hu⟩ := kernel_bounds hm ht.1.le ht.2.le
  have h := barrier_step hm ht.1.le ht.2.le (kernel_le_one hm ht.1.le) hl hu
  have hab := abs_le.mp (le_sub_iff_add_le.mpr h)
  constructor <;> linarith only [hab.1, hab.2]

private def weight (m t : ℝ) : ℝ :=
  (m + t) * Real.sqrt ((m + t)^2 - 1)

/-- Matching the coefficients converts the derivative of the integral
into the same positive factor used for the derivative of each envelope. -/
private theorem match_factors (k : ℕ) (s t : ℝ) :
    envelope k (coeff (k+1)) s t / weight ((k:ℝ)+2) t / π =
    coeff (k+3) * (((k:ℝ)+2) / 2) * t ^ ((((k:ℝ)+2)-2)/2) * Real.exp (-t) *
      (kernel ((k:ℝ)+2) t * (1 + s * width (((k:ℝ)+2)-2) t)) := by
  rw [envelope, ← coeff_step k, add_sub_cancel_right]
  unfold kernel weight
  field_simp

/-- Uniform two-sided estimate in dimension m+1. -/
def Enclosed (m : ℕ) : Prop :=
  ∀ x ∈ Set.Icc (0:ℝ) 1, envelope m (coeff (m+1)) (-1) x ≤ shifted m x ∧
    shifted m x ≤ envelope m (coeff (m+1)) 1 x

private theorem derivative_order (k : ℕ) (ih : Enclosed k) (t : ℝ) (ht : t ∈ Set.Ioo 0 1) :
    ∃ a b d : ℝ,
      HasDerivAt (envelope ((k:ℝ)+2) (coeff (k+3)) (-1)) a t ∧
      HasDerivAt (shifted (k+2)) b t ∧
      HasDerivAt (envelope ((k:ℝ)+2) (coeff (k+3)) 1) d t ∧
      a ≤ b ∧ b ≤ d := by
  have hm : 2 ≤ (k:ℝ) + 2 := by simp
  have hmp : 0 < (k:ℝ) + 2 := by positivity
  have ht' := ht.1
  have hw : 0 ≤ weight ((k:ℝ)+2) t := by unfold weight; positivity
  have hfac : 0 ≤ coeff (k+3) * (((k:ℝ)+2) / 2) *
      t ^ ((((k:ℝ)+2)-2)/2) * Real.exp (-t) := by
    have := coeff_pos (show 0 < k+3 by omega)
    positivity
  obtain ⟨hlo, hhi⟩ := ih t ⟨ht.1.le, ht.2.le⟩
  obtain ⟨h₁, h₂⟩ := derivative_factors hm ht
  refine ⟨_, _, _, envelope_deriv hmp ht.1 _ _, shifted_deriv k ht,
    envelope_deriv hmp ht.1 _ _, ?_, ?_⟩
  · refine (mul_le_mul_of_nonneg_left h₁ hfac).trans ?_
    rw [← match_factors]
    exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hlo hw) Real.pi_pos.le
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left h₂ hfac)
    rw [← match_factors]
    exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hhi hw) Real.pi_pos.le

theorem enclosed_step (k : ℕ) (ih : Enclosed k) : Enclosed (k+2) := by
  intro x hx
  rw [Nat.cast_add, Nat.cast_ofNat]
  have h0 (s : ℝ) : envelope ((k:ℝ)+2) (coeff (k+3)) s 0 = 0 := by
    simp [envelope, Real.zero_rpow (by positivity : ((k:ℝ)+2)/2 ≠ 0)]
  have he (s : ℝ) := (envelope_continuous (by positivity : 0 ≤ (k:ℝ)+2)
    (coeff (k+3)) s).continuousOn (s := Set.Icc 0 1)
  constructor
  · refine cmp_of_derivatives (he _) (shifted_continuous (k+2))
      (by rw [h0, shifted_zero]) ?_ hx
    intro t ht
    obtain ⟨a, b, _, ha, hb, _, hab, _⟩ := derivative_order k ih t ht
    exact ⟨a, b, ha, hb, hab⟩
  · refine cmp_of_derivatives (shifted_continuous (k+2)) (he _)
      (by rw [h0, shifted_zero]) ?_ hx
    intro t ht
    obtain ⟨_, b, d, _, hb, hd, _, hbd⟩ := derivative_order k ih t ht
    exact ⟨b, d, hb, hd, hbd⟩

/-- The comparison holds in all dimensions, with no external asymptotic input. -/
theorem schlafli_enclosed : ∀ m : ℕ, Enclosed m
  | 0 => by
    intro x hx
    simpa only [shifted, Nat.cast_zero] using envelope_zero_case hx
  | 1 => by
    intro x hx
    simpa only [shifted, Nat.cast_one] using envelope_one_case hx
  | k + 2 => enclosed_step k (schlafli_enclosed k)

/-- Explicit relative error at the endpoint in every positive dimension.
Here the denominator of the error bound is n + 15. -/
theorem schlafli_endpoint_bound {n : ℕ} (hn : 0 < n) :
    |schlafli n n / (coeff n * Real.exp (-1)) - 1| ≤ 128 / ((n : ℝ) + 15) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hp := mul_pos (coeff_pos hn) (Real.exp_pos (-1))
  obtain ⟨hl, hu⟩ := schlafli_enclosed m 1 ⟨zero_le_one, le_rfl⟩
  simp only [shifted, envelope, Real.one_rpow, mul_one, one_mul, neg_one_mul] at hl hu
  rw [Nat.cast_succ, show 128 / ((m : ℝ) + 1 + 15) = width m 1 by unfold width; ring]
  have hlo := (le_div_iff₀' hp).mpr hl
  have hhi := (div_le_iff₀' hp).mpr hu
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end ConwaySloane
end
end
