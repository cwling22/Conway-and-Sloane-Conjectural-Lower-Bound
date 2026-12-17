module

public import P285Q
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Differentiating the Gaussian transform in the rate parameter

Here u is π² times the squared frequency norm. Differentiating with u
fixed gives the recurrence in Section 4.2, including the factor r⁻ᵏ.
-/

@[expose] public section
noncomputable section

namespace ConwaySloane.Paper285

def transform (k : ℕ) (u r : ℝ) : ℝ :=
  (Real.pi / r) ^ (3/2:ℝ) * Real.exp (-(u / r)) * Qk k (u / r) / r^k

private theorem rate_pow_deriv (k : ℕ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun x : ℝ => x^k) ((k:ℝ)*r^k/r) r := by
  convert (hasDerivAt_id' r).fun_pow k using 1
  cases k with
  | zero => simp
  | succ k =>
    rw [pow_succ, Nat.succ_sub_one]
    field_simp

theorem transform_deriv (k : ℕ) (u : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (transform k u) (-transform (k+1) u r) r := by
  have hd (a : ℝ) : HasDerivAt (fun x : ℝ => a/x) (-(a/r^2)) r := by
    simpa only [div_eq_mul_inv, mul_neg] using (hasDerivAt_inv hr.ne').const_mul a
  have hp := (hd Real.pi).rpow_const (p := (3/2:ℝ)) (.inl (by positivity))
  have hg := (hd u).neg.exp
  have hq := (hasDerivAt_Qk k (u/r)).comp r (hd u)
  have hk := rate_pow_deriv k hr
  convert ((hp.mul hg).mul hq).fun_div hk (pow_ne_zero _ hr.ne') using 1
  · rfl
  simp only [transform, Function.comp_apply, Pi.neg_apply, Pi.mul_apply,
    Real.rpow_sub_one (by positivity : Real.pi / r ≠ 0), Qk_succ, pow_succ r k]
  field_simp
  ring

end ConwaySloane.Paper285
end
end
