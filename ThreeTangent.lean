module

public import ThreeBase
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Tangency at the tetrahedral radius

At y = 3/2, the integrals of the inverse-power and linear terms are F and
3F/2, respectively. Their cancellation in the two identities below gives
the endpoint conditions of Section 5 without numerical estimates.
-/

@[expose] public section

noncomputable section

namespace ConwaySloane.Three

private def costAtB (t : ℝ) : ℝ :=
  2 / (Real.sqrt (lowZ (3/2) t) * (1 + Real.sqrt (lowZ (3/2) t)))

private def linearAtB (t : ℝ) : ℝ :=
  (3 * F0 / (2 * (43 / 36))) * (1 + lowZ (3/2) t) / 2

private theorem lowZ_b_pos (t : ℝ) : 0 < lowZ (3/2) t := by
  unfold lowZ
  exact add_pos_of_pos_of_nonneg (by norm_num) (mul_nonneg (by norm_num) (sq_nonneg t))

private theorem costAtB_cont : Continuous costAtB := by
  have hc := (continuous_lowZ (3/2)).sqrt
  exact continuous_const.div (hc.mul (continuous_const.add hc)) fun t =>
    let hp := Real.sqrt_pos.mpr (lowZ_b_pos t)
    (mul_pos hp (add_pos zero_lt_one hp)).ne'

private theorem linearAtB_cont : Continuous linearAtB :=
  (continuous_const.mul (continuous_const.add (continuous_lowZ (3/2)))).div_const _

private theorem costAtB_integral : (∫ t in (0 : ℝ)..1, costAtB t) = F0 :=
  integral_F

private theorem linearAtB_integral : (∫ t in (0 : ℝ)..1, linearAtB t) = 3 * F0 / 2 := by
  let c := (3 * F0 / (2 * (43 / 36))) / 2
  have he (t : ℝ) : linearAtB t = c * (1 + 4/3) + c * (3/2 - 4/3) * t ^ 2 := by
    unfold c linearAtB lowZ
    ring
  have hc : Continuous (fun t : ℝ => c * (3/2 - 4/3) * t ^ 2) :=
    continuous_const.mul (continuous_id.pow 2)
  simp_rw [he]
  rw [intervalIntegral.integral_add intervalIntegrable_const (hc.intervalIntegrable _ _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_pow]
  simp only [c, smul_eq_mul, Nat.cast_ofNat]
  ring

/-- The order-zero endpoint identity. -/
theorem p2_zero : p2 (3/2) = 0 := by
  have he (t : ℝ) : p1 F0 (lowZ (3/2) t) = costAtB t + linearAtB t - 5 * F0 / 2 :=
    rfl
  have hcl : Continuous (fun t => costAtB t + linearAtB t) := costAtB_cont.add linearAtB_cont
  unfold p2
  simp_rw [he]
  rw [intervalIntegral.integral_sub
      (hcl.intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_add (costAtB_cont.intervalIntegrable _ _)
      (linearAtB_cont.intervalIntegrable _ _),
    costAtB_integral, linearAtB_integral, intervalIntegral.integral_const, smul_eq_mul]
  ring

private theorem tangent_integrand (t : ℝ) :
    h1 F0 (lowZ (3/2) t) + 4/3 * (1 - t ^ 2) * dp1 F0 (lowZ (3/2) t) =
      (linearAtB t - 3/2 * costAtB t) - 3/2 * (dp1 F0 (lowZ (3/2) t) * t ^ 2) := by
  have he : h1 F0 (lowZ (3/2) t) + lowZ (3/2) t * dp1 F0 (lowZ (3/2) t) =
      linearAtB t - 3/2 * costAtB t := by
    have hz := lowZ_b_pos t
    have hr := Real.sqrt_pos.mpr hz
    simp only [linearAtB, costAtB, dp1, h1]
    generalize hs : Real.sqrt (lowZ (3/2) t) = r at *
    have hu : r ^ 2 = lowZ (3/2) t := hs ▸ Real.sq_sqrt hz.le
    rw [← hu]
    field_simp
    ring
  rw [← he]
  unfold lowZ
  ring

/-- The scale derivative cancels at the endpoint. -/
theorem h2_tangent : h2 (3/2) = -(3/2) * dp2 (3/2) := by
  have hc : Continuous (fun t => dp1 F0 (lowZ (3/2) t)) :=
    continuous_iff_continuousAt.mpr fun t =>
      (dp1_deriv F0 (lowZ_b_pos t)).continuousAt.comp (continuous_lowZ (3/2)).continuousAt
  have hd : Continuous (fun t => 3/2 * (dp1 F0 (lowZ (3/2) t) * t ^ 2)) :=
    continuous_const.mul (hc.mul (continuous_id.pow 2))
  have hi : Continuous (fun t => 3/2 * costAtB t) := continuous_const.mul costAtB_cont
  have hcl : Continuous (fun t => linearAtB t - 3/2 * costAtB t) := linearAtB_cont.sub hi
  unfold h2 dp2 lowDP₂
  simp_rw [tangent_integrand]
  rw [intervalIntegral.integral_sub (hcl.intervalIntegrable _ _)
      (hd.intervalIntegrable _ _),
    intervalIntegral.integral_sub (linearAtB_cont.intervalIntegrable _ _)
      (hi.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    linearAtB_integral, costAtB_integral]
  ring

end ConwaySloane.Three

end

end
