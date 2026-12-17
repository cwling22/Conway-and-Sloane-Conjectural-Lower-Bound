module

public import P285Radial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The angular integral of the truncated reward

For one competitor the cosine variable gives an initial zero interval,
a varying branch and possibly a constant branch. Integrating the three
pieces yields exactly the expression used for H(d)/v in Section 5.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace ConwaySloane.Paper285.Radial

/-- Truncated radial reward of Section 2.4, including the volume factor. -/
def psi (r : ℝ) : ℝ :=
  v * (if r ≤ A then C else if r < T then C + F r else 0)

/-- Reward from a site at distance d in a direction of cosine c. -/
def psiDir (d c : ℝ) : ℝ := if 0 < c then psi (d/(2*c)) else 0

private theorem posA : 0 < A := by norm_num [A]
private theorem posT : 0 < T := by norm_num [T]
private theorem alt : A < T := by norm_num [A, T]

theorem psi_middle {r : ℝ} (hr : r ∈ Icc A T) : psi r = v*(C + F r) := by
  rcases hr.1.eq_or_lt with he | ha
  · have hA : F A = 0 := by unfold F b; ring
    simp [psi, ← he, hA]
  · rcases hr.2.eq_or_lt with he | ht
    · simp [psi, he, not_le.mpr alt, C]
    · simp [psi, not_le.mpr ha, ht]

theorem psiDir_zero {d c : ℝ} (hc : c ≤ d/(2*T)) : psiDir d c = 0 := by
  by_cases hp : 0 < c
  · have ht : T ≤ d/(2*c) := by
      rw [le_div_iff₀ (by positivity)]
      rw [le_div_iff₀ (mul_pos (by norm_num) posT)] at hc
      linarith only [hc]
    simp [psiDir, hp, psi, not_le.mpr (alt.trans_le ht), not_lt.mpr ht]
  · simp [psiDir, hp]

theorem psiDir_middle {d c : ℝ} (hd : 0 < d)
    (hc : c ∈ Icc (d/(2*T)) (d/(2*A))) :
    psiDir d c = v * (C + F (d/(2*c))) := by
  have hp := lt_of_lt_of_le (div_pos hd (mul_pos (by norm_num) posT)) hc.1
  rw [psiDir, ite_eq_left hp]
  apply psi_middle
  obtain ⟨hl, hr⟩ := hc
  rw [div_le_iff₀ (mul_pos (by norm_num) posT)] at hl
  rw [le_div_iff₀ (mul_pos (by norm_num) posA)] at hr
  rw [mem_Icc, le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
  constructor <;> linarith only [hl, hr]

theorem psiDir_upper {d c : ℝ} (hd : 0 < d) (hc : d/(2*A) ≤ c) :
    psiDir d c = v*C := by
  have hp := lt_of_lt_of_le (div_pos hd (mul_pos (by norm_num) posA)) hc
  have ht : d/(2*c) ≤ A := by
    rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ (mul_pos (by norm_num) posA)] at hc
    linarith only [hc]
  simp [psiDir, hp, psi, ht]

/-- Derivative of the primitive in Section 5. -/
theorem Rstar_deriv {r : ℝ} (hr : 0 < r) :
    HasDerivAt Rstar ((C + F r)/r^2) r := by
  have h₀ := (hasDerivAt_const r (-(C+b))).div (hasDerivAt_id' r) hr.ne'
  have h₂ := ((hasDerivAt_pow 2 r).const_mul m).div_const 2
  have h₄ := ((hasDerivAt_pow 4 r).const_mul 3).div_const 20
  convert (h₀.fun_add h₂).fun_sub h₄ using 1
  · rfl
  unfold F
  norm_num
  field_simp
  ring

/-- In cosine coordinates the antiderivative is a rescaled Rstar. -/
theorem psiDir_primitive {d c : ℝ} (hd : 0 < d)
    (hc : c ∈ Icc (d/(2*T)) (d/(2*A))) :
    HasDerivAt (fun z => -(v*d/2) * Rstar (d/(2*z))) (psiDir d c) c := by
  have hp := lt_of_lt_of_le (div_pos hd (mul_pos (by norm_num) posT)) hc.1
  have hu := (hasDerivAt_const c d).div ((hasDerivAt_id' c).const_mul 2) (by positivity)
  have he := (Rstar_deriv (show 0 < d/(2*c) by positivity)).comp c hu
  rw [psiDir_middle hd hc]
  convert he.const_mul (-(v*d/2)) using 1
  · rfl
  field_simp
  ring

private theorem cut_cancel {d r : ℝ} (hd : 0 < d) (hr : 0 < r) :
    d / (2 * (d / (2*r))) = r := by
  field_simp

private theorem constant_integral {f : ℝ → ℝ} {a b k : ℝ} (hab : a ≤ b)
    (he : ∀ c ∈ Icc a b, f c = k) :
    IntervalIntegrable f volume a b ∧ (∫ c in a..b, f c) = (b-a)*k := by
  have he' : EqOn f (fun _ => k) (Icc a b) := fun c h => he c h
  refine ⟨ContinuousOn.intervalIntegrable_of_Icc hab (continuousOn_const.congr he'), ?_⟩
  rw [← uIcc_of_le hab] at he'
  rw [intervalIntegral.integral_congr he', intervalIntegral.integral_const, smul_eq_mul]

/-- Integrate up to any cosine on the varying branch. -/
theorem psiDir_integral_middle {d u : ℝ} (hd : 0 < d)
    (hu : u ∈ Icc (d/(2*T)) (d/(2*A))) :
    IntervalIntegrable (psiDir d) volume 0 u ∧
      (∫ c in (0:ℝ)..u, psiDir d c) = v*d/2 * (Rstar T - Rstar (d/(2*u))) := by
  have ht := div_pos hd (mul_pos (by norm_num : (0:ℝ) < 2) posT)
  have he := constant_integral (f := psiDir d) (k := 0) ht.le
    (fun _ hc => psiDir_zero hc.2)
  have hm (c : ℝ) (hc : c ∈ Icc (d/(2*T)) u) :=
    psiDir_primitive hd (show c ∈ Icc (d/(2*T)) (d/(2*A)) from ⟨hc.1, hc.2.trans hu.2⟩)
  have hi : IntervalIntegrable (psiDir d) volume (d/(2*T)) u := by
    refine ContinuousOn.intervalIntegrable_of_Icc hu.1 ?_
    have hc : ContinuousOn (fun c => v * (C + F (d/(2*c)))) (Icc (d/(2*T)) u) := by
      unfold F
      fun_prop (disch := intro c h; have := ht.trans_le h.1; positivity)
    exact hc.congr fun c h => psiDir_middle hd ⟨h.1, h.2.trans hu.2⟩
  have hmid := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun z => -(v*d/2) * Rstar (d/(2*z)))
    (fun c h => hm c (by rwa [uIcc_of_le hu.1] at h)) hi
  refine ⟨he.1.trans hi, ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals he.1 hi, he.2, hmid,
    cut_cancel hd posT]
  ring

/-- The factor 1/2 is the density of a projected unit direction. -/
theorem reward_eq {d : ℝ} (hd : h ≤ d) :
    (∫ c in (0:ℝ)..1, psiDir d c) / 2 = v * reward d := by
  have hp := lt_of_lt_of_le (by norm_num [h] : 0 < h) hd
  have ha := mul_pos (by norm_num : (0:ℝ) < 2) posA
  have ht := mul_pos (by norm_num : (0:ℝ) < 2) posT
  by_cases hT : d < 2*T
  · rw [reward, ite_eq_left hT]
    have hx := (div_le_one ht).mpr hT.le
    rcases le_total d (2*A) with hy | hy
    · have hxy := div_le_div_of_nonneg_left hp.le ha
        (mul_le_mul_of_nonneg_left alt.le (by norm_num : (0:ℝ) ≤ 2))
      have hy' := (div_le_one ha).mpr hy
      have he := psiDir_integral_middle hp (u := d/(2*A)) ⟨hxy, le_rfl⟩
      have hc := constant_integral (f := psiDir d) (k := v*C) hy'
        (fun _ hu => psiDir_upper hp hu.1)
      rw [← intervalIntegral.integral_add_adjacent_intervals he.1 hc.1, he.2, hc.2,
        cut_cancel hp posA, max_eq_left (sub_nonneg.mpr hy'),
        max_eq_left (by linarith only [hy] : d/2 ≤ A)]
      ring
    · have hy' := (one_le_div ha).mpr hy
      have he := psiDir_integral_middle hp (u := 1) ⟨hx, hy'⟩
      rw [he.2, mul_one, max_eq_right (sub_nonpos.mpr hy'),
        max_eq_right (by linarith only [hy] : A ≤ d/2)]
      ring
  · have hx := (one_le_div ht).mpr (le_of_not_gt hT)
    have he := constant_integral (f := psiDir d) (k := 0) zero_le_one
      (fun _ hc => psiDir_zero (hc.2.trans hx))
    rw [he.2, reward, ite_eq_right hT]
    ring

end ConwaySloane.Paper285.Radial
end
end
