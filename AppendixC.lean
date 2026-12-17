module

public import AnalyticEstimates
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The expansion of Cₙ/Bₙ
-/

/-!
## A second-order refinement of Ordentlich's Appendix C

The proof of Lemma II.9 in arXiv:2506.19791v4 bounds the error in
equation (172) by O((log n)²/n²). Here we retain the quadratic term
of the logarithm in that equation. We compare directly to the sphere
bound and obtain a remainder of order (log n)/n².
-/

@[expose] public section

noncomputable section

open Asymptotics Filter
open scoped Real Topology

namespace ConwaySloane

namespace AppendixC

private def u (n : ℕ) : ℝ := 1 / (n : ℝ)
private def v (n : ℕ) : ℝ := Real.log n / (n : ℝ)
private def x (n : ℕ) : ℝ := (3 - 2 * H (n + 2)) / (n : ℝ)

private theorem u_zero : Tendsto u atTop (𝓝 0) :=
  tendsto_one_div_atTop_nhds_zero_nat

private theorem v_zero : Tendsto v atTop (𝓝 0) :=
  (Real.isLittleO_log_id_atTop.comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))).tendsto_div_nhds_zero

private theorem u_le_v : u =O[atTop] v := by
  have h : (fun _ : ℕ => (1 : ℝ)) =o[atTop] (fun n : ℕ => Real.log n) :=
    Real.isLittleO_const_log_atTop.comp_tendsto tendsto_natCast_atTop_atTop
  exact (h.isBigO.mul (isBigO_refl u atTop)).congr
    (fun _ => one_mul _) (fun n => by unfold u v; ring)

private theorem uv_rate : (fun n => u n * v n) =O[atTop] cRate :=
  (isBigO_refl cRate atTop).congr_left (fun n => by unfold u v cRate; ring)

private theorem uu_rate : (fun n => u n * u n) =O[atTop] cRate :=
  ((isBigO_refl u atTop).mul u_le_v).trans uv_rate

private theorem sq_rate : (fun n => u n ^ 2) =O[atTop] cRate :=
  uu_rate.congr_left (fun _ => (sq _).symm)

private theorem scale_le_u : gapScale =O[atTop] u := by
  have h : (fun n : ℕ => Real.log n ^ 2) =o[atTop] (fun n => (n : ℝ)) :=
    Real.isLittleO_pow_log_id_atTop.comp_tendsto tendsto_natCast_atTop_atTop
  refine (h.isBigO.mul (isBigO_refl (fun n => u n ^ 2) atTop)).congr' ?_ ?_
  · exact Eventually.of_forall fun n => by simp [gapScale, u, div_eq_mul_inv]
  · filter_upwards [eventually_gt_atTop 0] with n hn
    simp only [u]
    field_simp

private theorem rate_le_u : cRate =O[atTop] u :=
  (cRate_isLittleO_gRate.trans gRate_isLittleO_gapScale).isBigO.trans scale_le_u

private theorem cube_rate : (fun n => v n ^ 3) =O[atTop] cRate := by
  refine ((scale_le_u.mul (isBigO_refl v atTop)).trans uv_rate).congr_left ?_
  intro n
  unfold gapScale v
  ring

/-! The two Taylor estimates have absolute constants, so they also apply
to the negative arguments occurring in the first factor of the ratio. -/

private theorem log_second {z : ℕ → ℝ} (hz : Tendsto z atTop (𝓝 0)) :
    (fun n => Real.log (1 + z n) - (z n - z n ^ 2 / 2)) =O[atTop] (fun n => z n ^ 3) := by
  refine (IsBigOWith.of_bound (c := 2) ?_).isBigO
  filter_upwards [hz.abs.eventually (gt_mem_nhds
    (show |(0 : ℝ)| < 1 / 2 by norm_num))] with n hn
  change |z n| < 1 / 2 at hn
  have h := Real.abs_log_sub_add_sum_range_le
    (show |-(z n)| < 1 by rw [abs_neg]; linarith) 2
  norm_num [Finset.sum_range_succ, sub_neg_eq_add] at h
  rw [Real.norm_eq_abs, norm_pow, Real.norm_eq_abs]
  rw [show Real.log (1 + z n) - (z n - z n ^ 2 / 2) =
      (-z n + z n ^ 2 / 2) + Real.log (1 + z n) by ring]
  refine h.trans ((div_le_iff₀ (by linarith : 0 < 1 - |z n|)).mpr ?_)
  nlinarith [mul_nonneg (show 0 ≤ |z n| ^ 3 by positivity)
    (show 0 ≤ 1 - 2 * |z n| by linarith)]

private theorem log_first (a : ℝ) :
    (fun n : ℕ => Real.log (1 + a / (n : ℝ)) - a / n) =O[atTop] cRate := by
  let z (n : ℕ) := a / (n : ℝ)
  have he : z =O[atTop] u :=
    ((isBigO_refl u atTop).const_mul_left a).congr_left (fun n => by unfold z u; ring)
  refine IsBigO.trans (g := fun n => z n ^ 2) ?_ ((he.pow 2).trans sq_rate)
  refine (IsBigOWith.of_bound (c := 2) ?_).isBigO
  have hz := he.trans_tendsto u_zero
  filter_upwards [hz.abs.eventually (gt_mem_nhds
    (show |(0 : ℝ)| < 1 / 2 by norm_num))] with n hn
  change |z n| < 1 / 2 at hn
  have h := Real.abs_log_sub_add_sum_range_le
    (show |-(z n)| < 1 by rw [abs_neg]; linarith) 1
  norm_num [Finset.sum_range_succ, sub_neg_eq_add] at h
  change ‖Real.log (1 + z n) - z n‖ ≤ 2 * ‖z n ^ 2‖
  rw [Real.norm_eq_abs, norm_pow, Real.norm_eq_abs, sub_eq_neg_add]
  refine h.trans ((div_le_iff₀ (by linarith : 0 < 1 - |z n|)).mpr ?_)
  rw [sq_abs]
  nlinarith [mul_nonneg (sq_nonneg (z n)) (show 0 ≤ 1 - 2 * |z n| by linarith)]

/-- The order-(log n)/n part of x is exactly -2 log n/n. -/
private theorem x_linear :
    (fun n => x n - ((3 - 2 * Real.eulerMascheroniConstant) * u n - 2 * v n))
      =O[atTop] cRate := by
  refine (((harmonic_estimate.mul (isBigO_refl u atTop)).trans uu_rate).const_mul_left
    (-2 : ℝ)).congr_left ?_
  intro n
  unfold x v u
  ring

private theorem x_shifted : (fun n => x n + 2 * v n) =O[atTop] u := by
  refine ((x_linear.trans rate_le_u).add
    ((isBigO_refl u atTop).const_mul_left (3 - 2 * Real.eulerMascheroniConstant))).congr_left ?_
  intro n
  ring

private theorem x_bound : x =O[atTop] v := by
  refine ((x_shifted.trans u_le_v).sub
    ((isBigO_refl v atTop).const_mul_left 2)).congr_left ?_
  intro n
  ring

private theorem x_quadratic :
    (fun n => x n ^ 2 - 4 * gapScale n) =O[atTop] cRate := by
  have hm := x_bound.sub ((isBigO_refl v atTop).const_mul_left 2)
  refine ((x_shifted.mul hm).trans uv_rate).congr_left ?_
  intro n
  unfold gapScale v
  ring

/-- Refinement of the logarithm in equation (172). The square of the
leading part of x, multiplied by -1/2, gives the coefficient -2. -/
theorem harmonic_log :
    (fun n : ℕ => Real.log (1 + (3 - 2 * H (n + 2)) / (n : ℝ)) -
      ((3 - 2 * Real.eulerMascheroniConstant) / n -
       2 * Real.log n / n - 2 * gapScale n)) =O[atTop] cRate := by
  have ht := (log_second (x_bound.trans_tendsto v_zero)).trans
    ((x_bound.pow 3).trans cube_rate)
  refine ((ht.add x_linear).sub (x_quadratic.const_mul_left (1 / 2 : ℝ))).congr_left ?_
  intro n
  unfold x v u
  ring

private theorem log_shift :
    (fun n : ℕ => 2 / (n : ℝ) * Real.log ((n : ℝ) + 1) - 2 * Real.log n / n)
      =O[atTop] cRate := by
  have ha : (fun n : ℕ => Real.log (1 + 1 / (n : ℝ))) =O[atTop] u := by
    refine (((log_first 1).trans rate_le_u).add (isBigO_refl u atTop)).congr_left ?_
    intro n
    unfold u
    ring
  refine (((ha.mul (isBigO_refl u atTop)).trans uu_rate).const_mul_left
    (2 : ℝ)).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' := Nat.cast_pos (α := ℝ) |>.mpr hn
  have he : 1 + 1 / (n : ℝ) = ((n : ℝ) + 1) / n := by
    rw [add_div, div_self hn'.ne']
  simp only [u, he, Real.log_div (by positivity : (n : ℝ) + 1 ≠ 0) hn'.ne']
  ring

/-- The argument only uses a logarithmic error O(1/n) in the Schläfli
estimate. No knowledge of the coefficient 31/12 is required. -/
theorem log_ratio_expansion
    (hf : schlafliError =O[atTop] (fun n : ℕ => 1 / (n : ℝ))) :
    (fun n : ℕ => Real.log (lowerBound n / sphereBound n) -
      (2 * (1 - Real.eulerMascheroniConstant) / n - 2 * gapScale n)) =O[atTop] cRate := by
  have hs : stirlingError =O[atTop] u := stirling_estimate
  have hr := (((hs.add hf).mul (isBigO_refl u atTop)).trans uu_rate).const_mul_left 2
  have h := ((((harmonic_log.add (log_first 2)).sub (log_first 1)).add log_shift).add hr)
  refine h.congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [log_ratio_eq hn, u]
  ring

/-- Exponentiating costs only O(1/n²) because the order-(log n)/n terms
have already canceled in the logarithmic ratio. -/
theorem ratio_expansion
    (hf : schlafliError =O[atTop] (fun n : ℕ => 1 / (n : ℝ))) : CExpansion := by
  let z (n : ℕ) := Real.log (lowerBound n / sphereBound n)
  have he := log_ratio_expansion hf
  have hz : z =O[atTop] u := by
    refine (((he.trans rate_le_u).add ((isBigO_refl u atTop).const_mul_left
      (2 * (1 - Real.eulerMascheroniConstant)))).sub (scale_le_u.const_mul_left 2)).congr_left ?_
    intro n
    unfold z u
    ring
  have ht : (fun n => Real.exp (z n) - 1 - z n) =O[atTop] (fun n => z n ^ 2) := by
    refine IsBigO.of_bound' ?_
    filter_upwards [(hz.trans_tendsto u_zero).norm.eventually
      (gt_mem_nhds (show ‖(0 : ℝ)‖ < 1 by norm_num))] with n hn
    rw [norm_pow]
    exact Real.norm_exp_sub_one_sub_id_le (le_of_lt hn)
  unfold CExpansion
  refine ((ht.trans ((hz.pow 2).trans sq_rate)).add he).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [z, Real.exp_log (div_pos (lowerBound_pos hn) (sphereBound_pos n)), mainTerm]
  ring

end AppendixC

/-- The refined expansion of equation (4) relative to equation (2).
No asymptotic assumption about G or the Schläfli function occurs here. -/
theorem cExpansion : CExpansion :=
  AppendixC.ratio_expansion schlafli_log_estimate

end ConwaySloane
end
end
