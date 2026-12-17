module

public import P285Scalar
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Radial identities for the omission term

Sections 2.1, 2.2 and 2.4 of Paper 28.5. We locate the positive part of F,
integrate the spherical cap factor, and identify equation (4) with the
closed expression used in the scalar comparison.
-/

@[expose] public section
noncomputable section

open MeasureTheory
namespace ConwaySloane.Paper285

theorem F_A : F A = 0 := by unfold F b; ring

theorem F_B : F B = 0 := by norm_num [F, b, m, A, B]

theorem m_pos : 0 < m := by norm_num [m, A, B]

theorem A_lt_sqrt_m : A < Real.sqrt m :=
  (Real.lt_sqrt (by norm_num [A])).mpr (by norm_num [m, A, B])

theorem sqrt_m_lt_B : Real.sqrt m < B :=
  (Real.sqrt_lt' (by norm_num [B])).mpr (by norm_num [m, A, B])

theorem F_deriv (r : ℝ) : HasDerivAt F (3*r^2*(m-r^2)) r := by
  have hd := hasDerivAt_id' r
  convert (((hd.fun_pow 3).const_mul m).const_add b).sub
    (((hd.fun_pow 5).const_mul 3).div_const 5) using 1
  · rfl
  · norm_num
    ring

theorem F_increasing : StrictMonoOn F (Set.Icc 0 (Real.sqrt m)) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun x _ => (F_deriv x).continuousAt.continuousWithinAt)
  rw [interior_Icc]
  intro x hx
  rw [(F_deriv x).deriv]
  exact mul_pos (mul_pos (by norm_num) (pow_pos hx.1 _))
    (sub_pos.mpr ((Real.lt_sqrt hx.1.le).mp hx.2))

theorem F_decreasing : StrictAntiOn F (Set.Ici (Real.sqrt m)) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici _)
    (fun x _ => (F_deriv x).continuousAt.continuousWithinAt)
  rw [interior_Ici]
  intro x hx
  have hx' : 0 < x := (Real.sqrt_nonneg m).trans_lt hx
  rw [(F_deriv x).deriv]
  exact mul_neg_of_pos_of_neg (mul_pos (by norm_num) (pow_pos hx' _))
    (sub_neg.mpr ((Real.sqrt_lt' hx').mp hx))

theorem F_pos_iff {r : ℝ} (hr : 0 ≤ r) : 0 < F r ↔ r ∈ Set.Ioo A B := by
  rcases le_total r (Real.sqrt m) with h1 | h1
  · have hA : A ∈ Set.Icc (0:ℝ) (Real.sqrt m) := ⟨by norm_num [A], A_lt_sqrt_m.le⟩
    rw [Set.mem_Ioo, and_iff_left (h1.trans_lt sqrt_m_lt_B), ← F_A]
    exact F_increasing.lt_iff_lt hA ⟨hr, h1⟩
  · rw [Set.mem_Ioo, and_iff_right (A_lt_sqrt_m.trans_le h1), ← F_B]
    exact F_decreasing.lt_iff_gt sqrt_m_lt_B.le h1

theorem C_pos : 0 < C := by
  have hT : B < T := by norm_num [B, T]
  have he := F_decreasing sqrt_m_lt_B.le (sqrt_m_lt_B.trans hT).le hT
  rw [F_B] at he
  exact neg_pos.mpr he

/-- The area fraction cut by a competitor at distance d at radius r. -/
def capFraction (d r : ℝ) : ℝ := max (1 - d/(2*r)) 0 / 2

def I (l u d : ℝ) : ℝ := v * ∫ r in l..u, 3*r^2*(m-r^2)*capFraction d r

private theorem cap_weight (p d : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    2 * (3*r^2*p*capFraction d r) = 3*r*p*max (r-d/2) 0 := by
  rcases hr.eq_or_lt with he | hp
  · rw [← he]
    ring
  unfold capFraction
  have hmax : max (r-d/2) 0 = r * max (1-d/(2*r)) 0 := by
    rw [mul_max_of_nonneg _ _ hp.le, mul_zero, mul_sub, mul_one]
    rw [show r * (d/(2*r)) = d/2 by field_simp]
  rw [hmax]
  ring

/-- The cap is inactive below d/2. Above d/2 the integrand is polynomial
whenever the radial weight p is polynomial. -/
private theorem integrate_cap {d x : ℝ} (hd : 0 ≤ d) (hx : d/2 ≤ x)
    (p P : ℝ → ℝ) (hc : Continuous p)
    (hP : ∀ r, HasDerivAt P (3*r*p r*(r-d/2)) r) :
    2 * (∫ r in (0:ℝ)..x, 3*r^2*p r*capFraction d r) = P x - P (d/2) := by
  let w (r : ℝ) := 3*r*p r*max (r-d/2) 0
  have h0 : 0 ≤ d/2 := by positivity
  have hw : Continuous w := by unfold w; fun_prop
  have he : 2 * (∫ r in (0:ℝ)..x, 3*r^2*p r*capFraction d r) =
      ∫ r in (0:ℝ)..x, w r := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro r hr
    rw [Set.uIcc_of_le (h0.trans hx)] at hr
    exact cap_weight _ _ hr.1
  have hl : (∫ r in (0:ℝ)..d/2, w r) = 0 := by
    refine Eq.trans ?_ (intervalIntegral.integral_zero (a := 0) (b := d/2) (μ := volume))
    apply intervalIntegral.integral_congr
    intro r hr
    rw [Set.uIcc_of_le h0] at hr
    simp [w, max_eq_right (sub_nonpos.mpr hr.2)]
  rw [he, ← intervalIntegral.integral_add_adjacent_intervals
    (hw.intervalIntegrable 0 (d/2)) (hw.intervalIntegrable (d/2) x), hl, zero_add]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt ?_ (hw.intervalIntegrable _ _)
  intro r hr
  rw [Set.uIcc_of_le hx] at hr
  simpa only [w, max_eq_left (sub_nonneg.mpr hr.1)] using hP r

/-- Lens identity of Section 2.2, including the disjoint case. -/
theorem lens_cap_integral {d x : ℝ} (hd : 0 ≤ d) (hx : 0 ≤ x) :
    2*v*(∫ r in (0:ℝ)..x, 3*r^2*capFraction d r) =
      v * (max (x-d/2) 0)^2 * (x+d/4) := by
  rcases le_total (d/2) x with hdx | hdx
  · have hdP (r : ℝ) :
        HasDerivAt (fun z : ℝ => z^3 - 3*d*z^2/4) (3*r*1*(r-d/2)) r := by
      have h1 := hasDerivAt_id' r
      convert (h1.fun_pow 3).sub (((h1.fun_pow 2).const_mul (3*d)).div_const 4) using 1
      norm_num
      ring
    have hc := integrate_cap hd hdx (fun _ => 1) _ continuous_const hdP
    simp only [mul_one] at hc
    rw [mul_comm 2 v, mul_assoc, hc, max_eq_left (sub_nonneg.mpr hdx)]
    ring
  · have hz : 2 * (∫ r in (0:ℝ)..x, 3*r^2*capFraction d r) = 0 := by
      rw [← intervalIntegral.integral_const_mul]
      refine Eq.trans ?_ (intervalIntegral.integral_zero (a := 0) (b := x) (μ := volume))
      apply intervalIntegral.integral_congr
      intro r hr
      rw [Set.uIcc_of_le hx] at hr
      simpa only [mul_one, max_eq_right (sub_nonpos.mpr (hr.2.trans hdx)), mul_zero]
        using cap_weight 1 d hr.1
    rw [mul_comm 2 v, mul_assoc, hz, max_eq_right (sub_nonpos.mpr hdx)]
    ring

theorem Lh_deriv (r : ℝ) : HasDerivAt Lh (3*r*(m-r^2)*(r-h/2)) r := by
  have hd := hasDerivAt_id' r
  have h1 := ((hd.fun_pow 3).const_mul m).sub (((hd.fun_pow 5).const_mul 3).div_const 5)
  have h2 := ((hd.fun_pow 2).const_mul (3*h*m)).div_const 4
  have h3 := ((hd.fun_pow 4).const_mul (3*h)).div_const 8
  convert (h1.sub h2).add h3 using 1
  · rfl
  · norm_num
    ring

theorem I_h {x : ℝ} (hx : h/2 ≤ x) : 2 * I 0 x h = v * (Lh x - Lh (h/2)) := by
  rw [I, mul_left_comm, integrate_cap (by norm_num [h] : 0 ≤ h) hx
    (fun r => m-r^2) Lh (by fun_prop) Lh_deriv]

/-- Equation (4) in terms of the cap integral of Section 2.2. -/
theorem g_eq : g = 2 * I 0 (Real.sqrt m) h - 2*v*F (Real.sqrt m) - v*C := by
  have hh : h/2 ≤ Real.sqrt m := (by norm_num [h, A] : h/2 ≤ A).trans A_lt_sqrt_m.le
  rw [I_h hh, g, F]
  unfold Lh
  have hs := Real.sq_sqrt m_pos.le
  rw [show Real.sqrt m ^ 5 = (Real.sqrt m ^ 2)^2 * Real.sqrt m by ring,
    show Real.sqrt m ^ 4 = (Real.sqrt m ^ 2)^2 by ring,
    show Real.sqrt m ^ 3 = Real.sqrt m ^ 2 * Real.sqrt m by ring, hs]
  ring

/-- Above the cap threshold, both endpoints can be evaluated directly. -/
theorem I_h_band {l u : ℝ} (hl : h/2 ≤ l) (hu : l ≤ u) :
    2 * I l u h = v * (Lh u - Lh l) := by
  have he : 2 * (∫ r in l..u, 3*r^2*(m-r^2)*capFraction h r) =
      ∫ r in l..u, 3*r*(m-r^2)*(r-h/2) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro r hr
    rw [Set.uIcc_of_le hu] at hr
    have h1 := hl.trans hr.1
    have h0 : 0 ≤ r := (by norm_num [h] : 0 ≤ h/2).trans h1
    simpa only [max_eq_left (sub_nonneg.mpr h1)] using cap_weight (m-r^2) h h0
  rw [I, mul_left_comm, he]
  exact congrArg (v * ·) (intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r _ => Lh_deriv r) ((by fun_prop :
      Continuous (fun r : ℝ => 3*r*(m-r^2)*(r-h/2))).intervalIntegrable _ _))

/-- The witness allowance and lens contribution join at radius A. -/
theorem g_split :
    g = 2*I 0 A h - 2*(v*F (Real.sqrt m) - I A (Real.sqrt m) h) - v*C := by
  have hh : h/2 ≤ A := by norm_num [h, A]
  rw [g_eq, I_h (hh.trans A_lt_sqrt_m.le), I_h hh]
  linear_combination -(I_h_band hh A_lt_sqrt_m.le)

end ConwaySloane.Paper285
end
end
