module

public import DimensionThree
public import ThreeIntegral
public import P285Data
public import P285Q
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Scalar lower bounds for the two-weight comparison

Sections 4.2 and 4.3 of Paper 28.5. We evaluate the polynomial factor
of the Fourier transform at zero, certify the downward roundings in
both columns of the comparison table, and derive the uniform bound
from (9) for arbitrary nonnegative fractions with sum one.
-/

@[expose] public section
noncomputable section

namespace ConwaySloane.Paper285

/-- The antiderivative for twice the short-lens contribution divided by v. -/
def Lh (r : ℝ) : ℝ := m*r^3 - 3*r^5/5 - 3*h*m*r^2/4 + 3*h*r^4/8

/-- Equation (4) after evaluating the antiderivative at h/2 and √m. -/
def g : ℝ := v * (-(2*m^2 * Real.sqrt m)/5 - 3*h*m^2/8 - Lh (h/2) - 2*b - C)

def M1 : ℝ := gamma1 - 12 * fee1 + 13 * alpha
def M2 : ℝ := gamma2 - 12 * fee2 - 14 * nu

def B0 : ℝ := m + v*b + g
def B1 : ℝ := m + v*b + v*C - M1 - P 0
def B2 : ℝ := m + v*b + v*C - M2 - rho^2 * P 0

def H0 : ℝ := 0.0000163248074

/-- The polynomial factor of the Fourier transform at zero, evaluated
using the rising factorial (3/2)(5/2)⋯(3/2+k−1). -/
def zeroQ : ℝ :=
  ∑ k ∈ Finset.range nums.length, (((nums[k]?).getD 0 : ℤ) : ℝ) / (denom : ℝ) *
    ∏ j ∈ Finset.range k, (3/2 + (j:ℝ))

def fhat0 : ℝ := (Real.pi / t) ^ (3/2:ℝ) * zeroQ

theorem zeroQ_eq : zeroQ =
    4442935341961710017057808727363/109951162777600000000000000000000000 := by
  norm_num [zeroQ, nums, denom, Finset.sum_range_succ, Finset.prod_range_succ]

/-- At zero the derivative term in the polynomial recurrence vanishes. -/
theorem Qk_at_zero (k : ℕ) :
    Qk k 0 = ∏ j ∈ Finset.range k, (3/2 + (j:ℝ)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Qk_succ, ih, Finset.prod_range_succ]
    ring

theorem Q_zero_eq : Q 0 = zeroQ := by
  rw [zeroQ_eq]
  norm_num [Q, qLinear, nums, denom, Qk_at_zero, Finset.prod_range_succ]

theorem fhat0_eq : fhat0 = (Real.pi / t) ^ (3/2:ℝ) * Q 0 := by
  rw [fhat0, Q_zero_eq]

/-- A rational lower bound on π suffices after squaring. -/
theorem fhat0_gt : H0 < fhat0 := by
  rw [H0, fhat0, zeroQ_eq, t]
  have hp : (3.14159265358979323846 : ℝ) / 5.7486332943 < Real.pi / 5.7486332943 :=
    div_lt_div_of_pos_right Real.pi_gt_d20 (by norm_num)
  have ht := pow_lt_pow_left₀ hp (by norm_num) (by decide : (3:ℕ) ≠ 0)
  apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
  rw [mul_pow, ← Real.rpow_mul_natCast (by positivity),
    show (3/2:ℝ) * (2:ℕ) = (3:ℕ) by norm_num, Real.rpow_natCast]
  exact lt_trans (by norm_num) (mul_lt_mul_of_pos_right ht
    (by norm_num :
      (0:ℝ)<(4442935341961710017057808727363/109951162777600000000000000000000000)^2))

private def vLow : ℝ := 4 * 3.14159265358979 / 3
private def vHigh : ℝ := 4 * 3.14159265358980 / 3

private theorem v_le_high : v ≤ vHigh := by
  unfold v vHigh
  linarith only [Real.pi_lt_d20]

private theorem low_le_v : vLow ≤ v := by
  unfold v vLow
  linarith only [Real.pi_gt_d20]

private theorem vb_lower : vHigh*b ≤ v*b :=
  mul_le_mul_of_nonpos_right v_le_high (by norm_num [b, m, A, B])

private theorem vC_lower : vLow*C ≤ v*C :=
  mul_le_mul_of_nonneg_right low_le_v (by norm_num [C, F, b, m, A, B, T])

private def gLow : ℝ :=
  -(2*m^2 * 0.624076537462972571)/5 - 3*h*m^2/8 - Lh (h/2) - 2*b - C

private theorem g_lower : vHigh*gLow ≤ g := by
  have hs : Real.sqrt m ≤ 0.624076537462972571 :=
    (Real.sqrt_le_iff).mpr ⟨by norm_num, by norm_num [m, A, B]⟩
  have hg : gLow ≤ 0 := by norm_num [gLow, Lh, C, F, b, m, A, B, T, h]
  refine (mul_le_mul_of_nonpos_right v_le_high hg).trans ?_
  unfold g
  apply mul_le_mul_of_nonneg_left _ (by unfold v; positivity)
  unfold gLow
  linarith only [mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 2*m^2)]

theorem B0_lower : 0.234043241645792432 ≤ B0 := by
  refine le_trans ?_ (add_le_add (add_le_add le_rfl vb_lower) g_lower)
  norm_num [gLow, Lh, C, F, b, m, A, B, T, h, vHigh]

theorem B1_lower : 0.233625105239890206 ≤ B1 := by
  have he : m + vHigh*b + vLow*C - M1 - P 0 ≤ B1 :=
    sub_le_sub (sub_le_sub (add_le_add (add_le_add le_rfl vb_lower) vC_lower) le_rfl) le_rfl
  refine le_trans ?_ he
  norm_num [M1, gamma1, fee1, alpha, P, nums, denom, C, F, b, m, A, B, T, vHigh, vLow]

theorem B2_lower : 0.233637544920273342 ≤ B2 := by
  have he : m + vHigh*b + vLow*C - M2 - rho^2 * P 0 ≤ B2 :=
    sub_le_sub (sub_le_sub (add_le_add (add_le_add le_rfl vb_lower) vC_lower) le_rfl) le_rfl
  refine le_trans ?_ he
  norm_num [M2, gamma2, fee2, nu, rho, P, nums, denom, C, F, b, m, A, B, T, vHigh, vLow]

theorem B0_tangent : 0.234026916838392432 ≤ B0 - H0 := by
  unfold H0
  linarith only [B0_lower]

theorem B1_tangent : 0.233641430047290206 ≤ B1 + H0 := by
  unfold H0
  linarith only [B1_lower]

theorem B2_tangent : 0.233653869727673342 ≤ B2 + H0 := by
  unfold H0
  linarith only [B2_lower]

/-- Scalar step from (8) to (9), after inserting the weighted Poisson
bound with the coincident copies removed from the pair sum. -/
theorem nine_of_eight {J y0 y1 y2 pairs : ℝ} (hy : y0 + y1 + y2 = 1)
    (h8 : m + v*b + y0*g + (y1*(v*C-M1) + y2*(v*C-M2)) + pairs ≤ J)
    (hp : fhat0 * (y1 + rho*y2)^2 - P 0 * (y1 + rho^2*y2) ≤ pairs) :
    y0 * B0 + y1 * B1 + y2 * B2 + fhat0 * (y1 + rho*y2)^2 ≤ J := by
  refine le_trans ?_ ((add_le_add le_rfl hp).trans h8)
  unfold B0 B1 B2
  exact le_of_eq (by linear_combination (m + v*b) * hy)

private theorem weighted_lower {y0 y1 y2 a b0 b1 b2 : ℝ}
    (hy0 : 0 ≤ y0) (hy1 : 0 ≤ y1) (hy2 : 0 ≤ y2) (hy : y0 + y1 + y2 = 1)
    (h0 : a ≤ b0) (h1 : a ≤ b1) (h2 : a ≤ b2) :
    a ≤ y0*b0 + y1*b1 + y2*b2 := by
  calc
    a = (y0 + y1 + y2) * a := by rw [hy, one_mul]
    _ ≤ _ := by
      rw [add_mul, add_mul]
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left h0 hy0)
        (mul_le_mul_of_nonneg_left h1 hy1)) (mul_le_mul_of_nonneg_left h2 hy2)

/-- The first comparison needs only the sign of the zero-frequency value. -/
theorem first_stage (J y0 y1 y2 : ℝ) (hy0 : 0 ≤ y0) (hy1 : 0 ≤ y1) (hy2 : 0 ≤ y2)
    (hy : y0 + y1 + y2 = 1) (hf : 0 ≤ fhat0)
    (hJ : y0 * B0 + y1 * B1 + y2 * B2 + fhat0 * (y1 + rho*y2)^2 ≤ J) :
    0.233625105239890206 ≤ J := by
  refine le_trans ?_ ((le_add_of_nonneg_right (mul_nonneg hf (sq_nonneg _))).trans hJ)
  exact weighted_lower hy0 hy1 hy2 hy (le_trans (by norm_num) B0_lower) B1_lower
    (le_trans (by norm_num) B2_lower)

/-- The tangent estimate remains valid even when 2(y₁+y₂)−1 is negative. -/
theorem weighted_tangent {y1 y2 : ℝ} (hy1 : 0 ≤ y1) (hy2 : 0 ≤ y2) :
    H0 * (2*(y1+y2)-1) ≤ fhat0 * (y1 + rho*y2)^2 := by
  have hh : 0 ≤ H0 := by norm_num [H0]
  have hr : y1+y2 ≤ y1 + rho*y2 := by unfold rho; linarith only [hy2]
  calc
    _ ≤ H0 * (y1+y2)^2 :=
      mul_le_mul_of_nonneg_left (by nlinarith only [sq_nonneg (y1+y2-1)]) hh
    _ ≤ H0 * (y1+rho*y2)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (add_nonneg hy1 hy2) hr 2) hh
    _ ≤ _ := mul_le_mul_of_nonneg_right fhat0_gt.le (sq_nonneg _)

/-- The second comparison in Section 4.3, starting from equation (9). -/
theorem uniform_bound (J y0 y1 y2 : ℝ) (hy0 : 0 ≤ y0) (hy1 : 0 ≤ y1) (hy2 : 0 ≤ y2)
    (hy : y0 + y1 + y2 = 1)
    (hJ : y0 * B0 + y1 * B1 + y2 * B2 + fhat0 * (y1 + rho*y2)^2 ≤ J) :
    0.233641430047290206 ≤ J := by
  calc
    _ ≤ y0*(B0-H0) + y1*(B1+H0) + y2*(B2+H0) :=
      weighted_lower hy0 hy1 hy2 hy (le_trans (by norm_num) B0_tangent) B1_tangent
        (le_trans (by norm_num) B2_tangent)
    _ = y0*B0 + y1*B1 + y2*B2 + H0 * (2*(y1+y2)-1) := by
      rw [← hy]
      ring
    _ ≤ _ := (add_le_add le_rfl (weighted_tangent hy1 hy2)).trans hJ

end ConwaySloane.Paper285
end
end
