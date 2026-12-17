module

public import SchlafliEstimate
public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Estimates for the factors of the normalized Conway–Sloane expression
-/

/-!
## The shifted harmonic-number estimate

Equation (165) in Appendix C of O. Ordentlich, arXiv:2506.19791v4.
We use the two bounds for Euler's constant from Mathlib.
-/

@[expose] public section

noncomputable section

open Asymptotics Filter

namespace ConwaySloane

theorem H_eq_harmonic (n : ℕ) : H n = (harmonic n : ℝ) := by
  simp [H, harmonic, Rat.cast_sum, one_div]

/-- Bracketing Euler's constant gives a uniform error estimate for every n ≥ 1. -/
theorem harmonic_error_bounds {n : ℕ} (hn : 0 < n) :
    0 < H (n + 2) - (Real.log n + Real.eulerMascheroniConstant) ∧
    H (n + 2) - (Real.log n + Real.eulerMascheroniConstant) < 3 / (n : ℝ) := by
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hl := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' (n + 2)
  have hu := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant (n + 2)
  simp only [Real.eulerMascheroniSeq', Real.eulerMascheroniSeq, Nat.add_eq_zero_iff,
    OfNat.ofNat_ne_zero, and_false, ite_false, Nat.cast_add, Nat.cast_ofNat] at hl hu
  rw [H_eq_harmonic]
  constructor
  · have hlog := Real.log_lt_log hn' (show (n : ℝ) < n + 2 by linarith)
    linarith
  · have hlog := Real.log_le_sub_one_of_pos
      (show 0 < ((n : ℝ) + 2 + 1) / n by positivity)
    rw [Real.log_div (by positivity) hn'.ne'] at hlog
    have hr : ((n : ℝ) + 2 + 1) / n - 1 = 3 / (n : ℝ) := by
      field_simp
      ring
    linarith

/-- Ordentlich, Appendix C, equation (165). -/
theorem harmonic_estimate :
    (fun n : ℕ => H (n + 2) - (Real.log n + Real.eulerMascheroniConstant))
      =O[atTop] (fun n : ℕ => 1 / (n : ℝ)) := by
  refine (IsBigOWith.of_bound (c := 3) ?_).isBigO
  filter_upwards [eventually_gt_atTop 0] with n hn
  obtain ⟨hl, hu⟩ := harmonic_error_bounds hn
  rw [Real.norm_of_nonneg hl.le, Real.norm_of_nonneg (by positivity : 0 ≤ 1 / (n : ℝ)),
    ← mul_div_assoc, mul_one]
  exact hu.le

end ConwaySloane

end

end

/-!
## A quantitative Stirling estimate for the factorial and Gamma ratio

For even dimensions the ratio reduces directly to factorials. In odd dimensions
the Gamma duplication formula reduces it to a single factorial. The error
estimate follows by telescoping the stepwise Robbins bound in Mathlib.
-/

@[expose] public section

noncomputable section

open Asymptotics Filter Real Stirling

namespace ConwaySloane

/-- The error in the logarithmic Stirling formula lies between 0 and 1/(12k). -/
private theorem log_stirling_bounds {k : ℕ} (hk : 0 < k) :
    0 ≤ log (stirlingSeq k) - log (√π) ∧
    log (stirlingSeq k) - log (√π) ≤ 1 / (12 * (k : ℝ)) := by
  refine ⟨sub_nonneg.mpr (log_le_log (by positivity) (sqrt_pi_le_stirlingSeq hk.ne')), ?_⟩
  let f (m : ℕ) := log (stirlingSeq m) - 1 / (12 * (m : ℝ))
  have hmono (m : ℕ) (hm : k ≤ m) : f k ≤ f m := by
    induction m, hm using Nat.le_induction with
    | base => exact le_rfl
    | succ m hm ih =>
      apply ih.trans
      have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr (hk.trans_le hm)
      have hd : 1 / (12 * (m : ℝ) * (m + 1)) =
          1 / (12 * (m : ℝ)) - 1 / (12 * ((m + 1 : ℕ) : ℝ)) := by
        rw [Nat.cast_succ]
        field_simp
        ring
      have hs := log_stirlingSeq_sdiff_le m
      rw [hd] at hs
      unfold f
      linarith
  have ht := tendsto_stirlingSeq_sqrt_pi.log (by positivity)
  have he : f k ≤ log (√π) := by
    apply ge_of_tendsto ht
    filter_upwards [eventually_ge_atTop k] with m hm
    exact (hmono m hm).trans (sub_le_self _ (by positivity))
  unfold f at he
  linarith

private theorem log_stirling_rewrite {m : ℕ} (hm : 0 < m) :
    log (m.factorial : ℝ) =
      log (stirlingSeq m) + (log 2 + log m) / 2 + (m : ℝ) * (log m - 1) := by
  rw [log_stirlingSeq_formula, log_mul (by positivity) (by positivity),
    log_div (by positivity) (by positivity), log_exp]
  ring

private theorem log_ratio_odd (k : ℕ) :
    log ((2 * k + 1).factorial : ℝ) - log (Gamma (((2*k+1 : ℕ) : ℝ) / 2 + 1)) =
    log (k.factorial : ℝ) + (2 * (k : ℝ) + 1) * log 2 - log (√π) := by
  have h := Gamma_mul_Gamma_add_half_of_pos (show (0 : ℝ) < k + 1 by positivity)
  rw [Gamma_nat_eq_factorial, show 2 * ((k : ℝ) + 1) = ((2*k+1 : ℕ) : ℝ) + 1 by push_cast; ring,
    Gamma_nat_eq_factorial, show (k : ℝ) + 1 + 1 / 2 = ((2*k+1 : ℕ) : ℝ) / 2 + 1 by
      push_cast; ring] at h
  have hg := Gamma_pos_of_pos (show (0 : ℝ) < ((2*k+1 : ℕ) : ℝ) / 2 + 1 by positivity)
  have hp := congrArg log h
  rw [log_mul (by positivity) hg.ne', log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_rpow (by positivity)] at hp
  push_cast at hp ⊢
  linarith

private theorem half_step_error {x : ℝ} (hx : 0 < x) :
    -(1 / (4 * x)) ≤ (x + 1 / 2) * log (2 * x / (2 * x + 1)) + 1 / 2 ∧
    (x + 1 / 2) * log (2 * x / (2 * x + 1)) + 1 / 2 ≤ 0 := by
  have hp : 0 < 2 * x / (2 * x + 1) := by positivity
  have he : 0 < x + 1 / 2 := by positivity
  constructor
  · calc
      _ = (x + 1 / 2) * (1 - (2 * x / (2 * x + 1))⁻¹) + 1 / 2 := by
        rw [inv_div]
        field_simp
        ring
      _ ≤ _ := add_le_add_left (mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos hp) he.le) _
  · calc
      _ ≤ (x + 1 / 2) * (2 * x / (2 * x + 1) - 1) + 1 / 2 :=
        add_le_add_left (mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos hp) he.le) _
      _ = 0 := by
        field_simp
        ring

/-- Explicit uniform bound for the logarithmic factorial and Gamma ratio. -/
theorem stirling_bound {n : ℕ} (hn : 2 ≤ n) :
    |log (n.factorial : ℝ) - log (Gamma ((n : ℝ) / 2 + 1)) -
      ((n : ℝ) / 2 * (log n + log 2 - 1) + log 2 / 2)| ≤ 1 / (n : ℝ) := by
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
  · have hk : 0 < k := by omega
    have h2k : 0 < 2 * k := by omega
    obtain ⟨ha, hb⟩ := log_stirling_bounds hk
    obtain ⟨hc, hd⟩ := log_stirling_bounds h2k
    rw [show ((2 * k : ℕ) : ℝ) / 2 = k by push_cast; ring, Gamma_nat_eq_factorial,
      log_stirling_rewrite h2k, log_stirling_rewrite hk]
    push_cast at hd ⊢
    rw [log_mul (by positivity) (by positivity)]
    have he : 1 / (12 * (2 * (k : ℝ))) ≤ 1 / (2 * (k : ℝ)) :=
      one_div_le_one_div_of_le (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) k])
    have hf : 1 / (12 * (k : ℝ)) ≤ 1 / (2 * (k : ℝ)) :=
      one_div_le_one_div_of_le (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) k])
    rw [abs_le]
    constructor <;> linarith
  · have hk : 0 < k := by omega
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    obtain ⟨ha, hb⟩ := log_stirling_bounds hk
    obtain ⟨hc, hd⟩ := half_step_error (Nat.cast_pos.mpr hk)
    rw [log_div (by positivity) (by positivity), log_mul (by positivity) (by positivity)] at hc hd
    rw [log_ratio_odd, log_stirling_rewrite hk]
    push_cast
    have he : 1 / (12 * (k : ℝ)) ≤ 1 / (2 * (k : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    have hf : 1 / (4 * (k : ℝ)) ≤ 1 / (2 * (k : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    rw [abs_le]
    constructor <;> linarith

/-- Combined Stirling estimate for n! and Γ(1+n/2). -/
theorem stirling_estimate :
    (fun n : ℕ => Real.log (n.factorial : ℝ) - Real.log (Real.Gamma ((n : ℝ) / 2 + 1)) -
      ((n : ℝ) / 2 * (Real.log n + Real.log 2 - 1) + Real.log 2 / 2))
      =O[atTop] (fun n : ℕ => 1 / (n : ℝ)) := by
  apply IsBigO.of_bound'
  filter_upwards [eventually_ge_atTop 2] with n hn
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ 1 / (n : ℝ))]
  exact stirling_bound hn

end ConwaySloane

end

end

/-!
## An exact identity for the logarithmic ratio

The two errors isolate the Schläfli and Stirling estimates used in
O. Ordentlich, *The Voronoi Spherical CDF for Lattices and Linear Codes*,
arXiv 2506.19791v4, equation (54) and Appendix C. The identity itself
does not require either asymptotic estimate.
-/

@[expose] public section

noncomputable section

namespace ConwaySloane

/-- Error after taking the logarithm of the leading factor in (54). -/
def schlafliError (n : ℕ) : ℝ :=
  Real.log (schlafli n n) -
    (Real.log ((n : ℝ) + 1) / 2 - Real.log 2 / 2 - 1 - Real.log (n.factorial : ℝ) +
      (n : ℝ) / 2 * (Real.log 2 + 1 - Real.log Real.pi - Real.log n))

/-- Difference of the Stirling remainders for n! and Γ(n/2 + 1). -/
def stirlingError (n : ℕ) : ℝ :=
  Real.log (n.factorial : ℝ) - Real.log (Real.Gamma ((n : ℝ) / 2 + 1)) -
    ((n : ℝ) / 2 * (Real.log n + Real.log 2 - 1) + Real.log 2 / 2)

/-- The only logarithm with an input of order (log n)/n added to one
is the first one. Its quadratic term yields the desired correction. -/
theorem log_ratio_eq {n : ℕ} (hn : 0 < n) :
    Real.log (lowerBound n / sphereBound n) =
      Real.log (1 + (3 - 2 * H (n+2)) / (n:ℝ)) +
      Real.log (1 + 2 / (n:ℝ)) - Real.log (1 + 1 / (n:ℝ)) +
      2 / (n:ℝ) * Real.log ((n:ℝ) + 1) - 2 / (n:ℝ) +
      2 / (n:ℝ) * (stirlingError n + schlafliError n) := by
  have hn' := Nat.cast_pos (α := ℝ) |>.mpr hn
  have hs := schlafli_diag_pos hn
  have hf := Nat.factorial_pos n
  have hg : 0 < Real.Gamma ((n : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hnum : (n : ℝ) + 3 - 2 * H (n+2) ≠ 0 := by
    intro h
    exact (lowerBound_pos hn).ne' (by simp [lowerBound, h])
  have shift (x : ℝ) : 1 + x / (n:ℝ) = ((n:ℝ) + x) / n := by
    rw [add_div, div_self hn'.ne']
  rw [Real.log_div (lowerBound_pos hn).ne' (sphereBound_pos n).ne',
    shift (3 - 2 * H (n+2)), ← add_sub_assoc, shift 2, shift 1]
  have log4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num), two_mul]
  simp (disch := positivity) only [lowerBound, sphereBound, Real.log_mul, Real.log_div,
    Real.log_rpow, log4, schlafliError, stirlingError]
  field_simp
  ring

end ConwaySloane

end

end

/-!
## The Schläfli asymptotic used by Ordentlich

We use the leading factor in equation (54) of Or Ordentlich,
arXiv:2506.19791v4. The estimate needed here is proved directly.
-/

@[expose] public section

noncomputable section

open Asymptotics Filter
open scoped Real Topology

namespace ConwaySloane

/-- Leading factor in the Rogers–Daniels approximation of fₙ(n). -/
def schlafliMain (n : ℕ) : ℝ :=
  Real.sqrt ((n : ℝ) + 1) / (Real.sqrt 2 * Real.exp 1 * (n.factorial : ℝ)) *
    ((2 * Real.exp 1) / (π * (n : ℝ))) ^ ((n : ℝ) / 2)

theorem schlafliMain_pos {n : ℕ} (hn : 0 < n) : 0 < schlafliMain n := by
  have hf := Nat.factorial_pos n
  unfold schlafliMain
  positivity

theorem log_schlafliMain {n : ℕ} (hn : 0 < n) :
    Real.log (schlafliMain n) =
      Real.log ((n : ℝ) + 1) / 2 - Real.log 2 / 2 - 1 - Real.log (n.factorial : ℝ) +
        (n : ℝ) / 2 * (Real.log 2 + 1 - Real.log π - Real.log n) := by
  have hf := Nat.factorial_pos n
  unfold schlafliMain
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_div (by positivity) (by positivity),
    Real.log_sqrt (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_sqrt (by norm_num),
    Real.log_rpow (by positivity),
    Real.log_div (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_exp]
  ring

end ConwaySloane
end
end

/-!
## Comparing the endpoint coefficient to the Schläfli asymptotic

The logarithmic difference between coeff n divided by e and the leading
factor from (54) reduces to the Stirling error and a small log correction.
No asymptotic estimate for the Schläfli function is assumed here.
-/

@[expose] public section

noncomputable section

open Asymptotics Filter

namespace ConwaySloane

theorem coeff_log_eq {n : ℕ} (hn : 0 < n) :
    Real.log (coeff n) - 1 - Real.log (schlafliMain n) =
    -stirlingError n - Real.log (1 + 1 / (n : ℝ)) / 2 := by
  have hn' := Nat.cast_pos (α := ℝ) |>.mpr hn
  have hf := Nat.factorial_pos n
  have hg := Real.Gamma_pos_of_pos (show (0 : ℝ) < n / 2 + 1 by positivity)
  have he : 1 + 1 / (n : ℝ) = ((n : ℝ) + 1) / n := by
    rw [add_div, div_self hn'.ne']
  rw [log_schlafliMain hn, he]
  simp (disch := positivity) only [coeff, stirlingError, Real.log_div, Real.log_mul,
    Real.log_sqrt, Real.log_pow, Real.log_rpow, Nat.cast_ofNat]
  ring

theorem coeff_log_bound :
    (fun n : ℕ => Real.log (coeff n) - 1 - Real.log (schlafliMain n))
      =O[atTop] (fun n : ℕ => 1 / (n : ℝ)) := by
  apply IsBigO.of_bound 2
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hs : |stirlingError n| ≤ 1 / (n : ℝ) := stirling_bound hn
  have hp : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
  have hlo := Real.log_nonneg (show (1 : ℝ) ≤ 1 + 1 / (n : ℝ) by linarith)
  have hhi := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 1 / (n : ℝ) by positivity)
  rw [coeff_log_eq (by omega : 0 < n), Real.norm_eq_abs, Real.norm_of_nonneg hp, abs_le]
  constructor <;> linarith [abs_le.mp hs]

end ConwaySloane

end

end

/-!
## From endpoint envelopes to the logarithmic Schläfli estimate

At x = 1 the envelope has relative width 128/(m + 16). In dimension
n = m + 1 this gives a relative error O(1/n) around coeff n divided by e.
Taking logarithms preserves the order of the error.
-/

@[expose] public section

noncomputable section

open Asymptotics Filter
open scoped Topology

namespace ConwaySloane

/-- The explicit endpoint bound gives the relative estimate O(1/n). -/
theorem schlafli_relative :
    (fun n : ℕ => schlafli n n / (coeff n * Real.exp (-1)) - 1)
      =O[atTop] (fun n : ℕ => 1 / (n : ℝ)) := by
  apply IsBigO.of_bound 128
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity : 0 ≤ 1 / (n : ℝ))]
  refine (schlafli_endpoint_bound hn).trans ?_
  field_simp
  linarith

/-- The logarithmic remainder used in the refinement of Appendix C. -/
theorem schlafli_log_estimate :
    schlafliError =O[atTop] (fun n : ℕ => 1 / (n : ℝ)) := by
  have hrel := schlafli_relative
  have ht : Tendsto (fun n : ℕ => schlafli n n / (coeff n * Real.exp (-1)))
      atTop (𝓝 1) := by
    simpa using (hrel.trans_tendsto tendsto_one_div_atTop_nhds_zero_nat).add_const 1
  have hlog := (Real.hasDerivAt_log one_ne_zero).isBigO_sub.comp_tendsto ht
  refine ((hlog.trans hrel).add coeff_log_bound).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hc := coeff_pos hn
  simp only [schlafliError, Function.comp_apply, Real.log_one, sub_zero,
    Real.log_div (schlafli_diag_pos hn).ne' (by positivity : coeff n * Real.exp (-1) ≠ 0),
    Real.log_mul hc.ne' (Real.exp_ne_zero _), Real.log_exp, log_schlafliMain hn]
  ring

end ConwaySloane

end

end
