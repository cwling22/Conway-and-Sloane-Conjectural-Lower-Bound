module

public import DimensionThree
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Convex.Deriv

/-!
# Low-range residuals in dimension three

Sections 4.2, 4.3 and 5 of the manuscript. Each field at a fixed y is
represented by its value p + (s − 1) h and derivative dp + (s − 1) dh.
The radial equations (8) and scalar estimates are explicit hypotheses.
Here a = 4/3 and b = 3/2.
-/

@[expose] public section

noncomputable section

namespace ConwaySloane.Three

/-- At the edge level, the two radial equations give the square in (9). -/
theorem low_R1_eq {y s phi p₁ h₁ dp₁ dh₁ : ℝ}
    (hp : p₁ + (y - 1) * dp₁ = phi) (hh : h₁ + (y - 1) * dh₁ = dp₁) :
    phi - (p₁ + (s - 1) * h₁) - (y - s) * (dp₁ + (s - 1) * dh₁) =
      dh₁ * (s - 1) ^ 2 := by
  rw [← hp, ← hh]
  ring

theorem low_R1_nonneg {y s phi p₁ h₁ dp₁ dh₁ : ℝ}
    (hp : p₁ + (y - 1) * dp₁ = phi) (hh : h₁ + (y - 1) * dh₁ = dp₁)
    (hd : 0 ≤ dh₁) :
    0 ≤ phi - (p₁ + (s - 1) * h₁) - (y - s) * (dp₁ + (s - 1) * dh₁) := by
  rw [low_R1_eq hp hh]
  exact mul_nonneg hd (sq_nonneg _)

/-- The triangle residual in (9), with b₂ = 2/3 and c₂ = 2. -/
theorem low_R2_eq {y s e p₁ h₁ p₂ h₂ dp₂ dh₂ : ℝ}
    (hp : p₂ + 2 * (y - 4/3) * dp₂ = p₁)
    (hh : h₂ + 2 * (y - 4/3) * dh₂ = h₁ + 2 * (4/3) * dp₂) :
    (p₁ + (s - e / (2/3) - 1) * h₁) - (p₂ + (s - 1) * h₂) -
      2 * (y - 4/3 * s - e) * (dp₂ + (s - 1) * dh₂) =
      2 * (4/3) * dh₂ * (s - 1) ^ 2 + e * (2 * dp₂ - 3 * h₁ / 2 + 2 * (s - 1) * dh₂) := by
  rw [← hp, show h₂ = h₁ + 2 * (4/3) * dp₂ - 2 * (y - 4/3) * dh₂ by linarith only [hh]]
  ring

/-- Multiplication by y gives a direct decomposition into e times the
endpoint test (10) plus nonnegative terms. The slack y − a s − e may vanish. -/
theorem low_triangle_nonneg {y s e A d : ℝ}
    (hy : 0 < y) (hs : 0 ≤ s) (he : 0 ≤ e) (hse : 4/3 * s + e ≤ y)
    (hd : 0 ≤ d) (hE : 0 ≤ y * A - 2 * (y - 4/3) * d) :
    0 ≤ 2 * (4/3) * d * (s - 1) ^ 2 + e * (A + 2 * (s - 1) * d) := by
  let t := y - (4/3 * s + e)
  have ht : 0 ≤ t := sub_nonneg.mpr hse
  apply nonneg_of_mul_nonneg_right _ hy
  rw [show y * (2 * (4/3) * d * (s - 1) ^ 2 + e * (A + 2 * (s - 1) * d)) =
      e * (y * A - 2 * (y - 4/3) * d) +
      2 * d * (4/3 * t * (s - 1) ^ 2 + s * ((4/3 * (s - 1) + e) ^ 2 + e * t)) by
    unfold t
    ring]
  exact add_nonneg (mul_nonneg he hE) (by positivity)

theorem low_R2_nonneg {y s e p₁ h₁ p₂ h₂ dp₂ dh₂ : ℝ}
    (hy : 0 < y) (hs : 0 ≤ s) (he : 0 ≤ e) (hse : 4/3 * s + e ≤ y)
    (hp : p₂ + 2 * (y - 4/3) * dp₂ = p₁)
    (hh : h₂ + 2 * (y - 4/3) * dh₂ = h₁ + 2 * (4/3) * dp₂)
    (hd : 0 ≤ dh₂) (hE : 0 ≤ y * (2 * dp₂ - 3 * h₁ / 2) - 2 * (y - 4/3) * dh₂) :
    0 ≤ (p₁ + (s - e / (2/3) - 1) * h₁) - (p₂ + (s - 1) * h₂) -
      2 * (y - 4/3 * s - e) * (dp₂ + (s - 1) * dh₂) := by
  rw [low_R2_eq hp hh]
  exact low_triangle_nonneg hy hs he hse hd hE

/-- In dimension three a₃ = b₃ = 3/2. When H₂ ≤ 0 the smallest value of
the terminal affine field is attained at e = 0. -/
theorem low_R3_nonneg {y s e p₂ h₂ : ℝ}
    (he : 0 ≤ e) (hse : 3/2 * s + e = y) (hh : h₂ ≤ 0)
    (ht : 0 ≤ p₂ + (y / (3/2) - 1) * h₂) :
    0 ≤ p₂ + (s - e / (3/2) - 1) * h₂ := by
  refine ht.trans (add_le_add_right (mul_le_mul_of_nonpos_right ?_ hh) _)
  linarith only [he, hse]

/-! ## Section 5, scalar tests -/

theorem low_A₂_ge {dp₂ h₁ : ℝ} (hp : 0.008 ≤ dp₂) (hh : h₁ ≤ -0.040) :
    0.076 ≤ 2 * dp₂ - 3 * h₁ / 2 := by
  linarith

theorem low_E₂_pos {y A d : ℝ} (ha : 4/3 ≤ y) (hb : y ≤ 3/2)
    (hA : 0.076 ≤ A) (hd : d ≤ 0.24) : 0 < y * A - 2 * (y - 4/3) * d := by
  have h₁ := mul_le_mul ha hA (by norm_num) (by linarith)
  have h₂ := mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr ha)
  linarith

/-- An alternative estimate at b using only (8) and P₂(b) = 0. -/
theorem lowDP₂_endpoint {p₁b p₂b dp₂b : ℝ}
    (hp : p₂b + 2 * (3/2 - 4/3) * dp₂b = p₁b) (hz : p₂b = 0)
    (hl : 0.007 < p₁b) (hu : p₁b < 0.011) : 0.021 < dp₂b ∧ dp₂b < 0.033 := by
  constructor <;> linarith

def lowZ (y t : ℝ) : ℝ := 4/3 + (y - 4/3) * t ^ 2

/-- The averaged derivative of P₁ after the substitution z = a + (y-a)t². -/
def lowDP₂ (dp₁ : ℝ → ℝ) (y : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, dp₁ (lowZ y t) * t ^ 2

/-- The derivative integral obtained from the two terms in H₂. -/
def lowDH₂ (dh₁ ddp₁ : ℝ → ℝ) (y : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1,
    (dh₁ (lowZ y t) + 4/3 * (1 - t ^ 2) * ddp₁ (lowZ y t)) * t ^ 2

theorem continuous_lowZ (y : ℝ) : Continuous (lowZ y) := by
  unfold lowZ
  exact continuous_const.add (continuous_const.mul (continuous_id.pow 2))

theorem lowZ_mem {y : ℝ} (ha : 4/3 ≤ y) (hb : y ≤ 3/2) :
    Set.MapsTo (lowZ y) (Set.Icc 0 1) (Set.Icc (4/3) (3/2)) := by
  intro t ht
  have h := mul_le_of_le_one_right (sub_nonneg.mpr ha)
    (show t ^ 2 ≤ 1 by nlinarith [ht.1, ht.2])
  exact ⟨le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr ha) (sq_nonneg t)),
    by unfold lowZ; linarith⟩

theorem lowZ_mem_pos {y : ℝ} (hy : 0 < y) (hb : y ≤ 3/2) :
    Set.MapsTo (lowZ y) (Set.Icc 0 1) (Set.Ioc 0 (3/2)) := by
  intro t ht
  by_cases ha : 4/3 ≤ y
  · have hm := lowZ_mem ha hb ht
    exact ⟨lt_of_lt_of_le (by norm_num) hm.1, hm.2⟩
  have h := mul_nonneg (sub_nonneg.mpr (le_of_not_ge ha))
    (show 0 ≤ 1 - t ^ 2 by nlinarith [ht.1, ht.2])
  have h' := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_not_ge ha)) (sq_nonneg t)
  unfold lowZ
  constructor <;> linarith

theorem lowDP₂_ge {dp₁ : ℝ → ℝ} {y : ℝ} (ha : 4/3 ≤ y) (hb : y ≤ 3/2)
    (hc : ContinuousOn dp₁ (Set.Icc (4/3) (3/2)))
    (hm : MonotoneOn dp₁ (Set.Icc (4/3) (3/2))) (h : 0.024 ≤ dp₁ (4/3)) :
    0.008 ≤ lowDP₂ dp₁ y := by
  have hh : ContinuousOn (fun t => dp₁ (lowZ y t) * t ^ 2) (Set.Icc 0 1) :=
    (hc.comp (continuous_lowZ y).continuousOn (lowZ_mem ha hb)).mul
      (continuous_id.pow 2).continuousOn
  have hc' : Continuous (fun t : ℝ => 0.024 * t ^ 2) :=
    continuous_const.mul (continuous_id.pow 2)
  calc
    (0.008 : ℝ) = ∫ t in (0 : ℝ)..1, 0.024 * t ^ 2 := by
      rw [intervalIntegral.integral_const_mul, integral_pow]
      norm_num
    _ ≤ lowDP₂ dp₁ y := by
      refine intervalIntegral.integral_mono_on zero_le_one (hc'.intervalIntegrable _ _)
        (hh.intervalIntegrable_of_Icc zero_le_one) ?_
      intro t ht
      have hz := lowZ_mem ha hb ht
      exact mul_le_mul_of_nonneg_right
        (h.trans (hm (by constructor <;> norm_num) hz hz.1)) (sq_nonneg _)

theorem lowDH₂_nonneg {dh₁ ddp₁ : ℝ → ℝ} {y : ℝ} (hy : 0 < y) (hb : y ≤ 3/2)
    (hd : ∀ z ∈ Set.Ioc (0:ℝ) (3/2), 0 ≤ dh₁ z)
    (hp : ∀ z ∈ Set.Ioc (0:ℝ) (3/2), 0 ≤ ddp₁ z) :
    0 ≤ lowDH₂ dh₁ ddp₁ y := by
  apply intervalIntegral.integral_nonneg zero_le_one
  intro t ht
  have hz := lowZ_mem_pos hy hb ht
  have h₁ : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  have h₂ := hd _ hz
  have h₃ := hp _ hz
  positivity

/-- Integrating the two weights gives 1/3 and 2a/15, respectively. -/
private theorem low_weight_integral (u v : ℝ) :
    (∫ t in (0 : ℝ)..1, (u + 4/3 * (1 - t ^ 2) * v) * t ^ 2) =
      u / 3 + 2 * (4/3) * v / 15 := by
  have h₂ : Continuous (fun t : ℝ => (u + 4/3 * v) * t ^ 2) :=
    continuous_const.mul (continuous_id.pow 2)
  have h₄ : Continuous (fun t : ℝ => 4/3 * v * t ^ 4) :=
    continuous_const.mul (continuous_id.pow 4)
  simp_rw [show ∀ t : ℝ, (u + 4/3 * (1 - t ^ 2) * v) * t ^ 2 =
    (u + 4/3 * v) * t ^ 2 - 4/3 * v * t ^ 4 by intro t; ring]
  rw [intervalIntegral.integral_sub (h₂.intervalIntegrable _ _) (h₄.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_pow, integral_pow]
  norm_num
  ring

theorem lowDH₂_le {dh₁ ddp₁ : ℝ → ℝ} {y : ℝ} (ha : 4/3 ≤ y) (hb : y ≤ 3/2)
    (hc : ContinuousOn dh₁ (Set.Icc (4/3) (3/2)))
    (hc' : ContinuousOn ddp₁ (Set.Icc (4/3) (3/2)))
    (hd : ∀ z ∈ Set.Icc (4/3:ℝ) (3/2), dh₁ z ≤ 0.38)
    (hp : ∀ z ∈ Set.Icc (4/3:ℝ) (3/2), ddp₁ z ≤ 0.59) :
    lowDH₂ dh₁ ddp₁ y ≤ 0.24 := by
  have hw : Continuous (fun t : ℝ => 4/3 * (1 - t ^ 2)) :=
    continuous_const.mul (continuous_const.sub (continuous_id.pow 2))
  have hf : ContinuousOn (fun t : ℝ =>
      (dh₁ (lowZ y t) + 4/3 * (1 - t ^ 2) * ddp₁ (lowZ y t)) * t ^ 2) (Set.Icc 0 1) :=
    ((hc.comp (continuous_lowZ y).continuousOn (lowZ_mem ha hb)).add
      (hw.continuousOn.mul (hc'.comp (continuous_lowZ y).continuousOn (lowZ_mem ha hb)))).mul
      (continuous_id.pow 2).continuousOn
  have hg : Continuous (fun t : ℝ => (0.38 + 4/3 * (1 - t ^ 2) * 0.59) * t ^ 2) :=
    (continuous_const.add (hw.mul continuous_const)).mul (continuous_id.pow 2)
  calc
    lowDH₂ dh₁ ddp₁ y ≤ ∫ t in (0 : ℝ)..1, (0.38 + 4/3 * (1 - t ^ 2) * 0.59) * t ^ 2 := by
      refine intervalIntegral.integral_mono_on zero_le_one
        (hf.intervalIntegrable_of_Icc zero_le_one) (hg.intervalIntegrable _ _) ?_
      intro t ht
      have hz := lowZ_mem ha hb ht
      have h₁ : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
      exact mul_le_mul_of_nonneg_right
        (add_le_add (hd _ hz) (mul_le_mul_of_nonneg_left (hp _ hz) (by positivity)))
        (sq_nonneg t)
    _ ≤ 0.24 := by rw [low_weight_integral]; norm_num

/-- Monotonicity and tangency transfer the sign of the endpoint to H₂. -/
theorem low_H₂_nonpos {H₂ : ℝ → ℝ} {y dp₂b : ℝ}
    (hy : 0 < y) (hb : y ≤ 3/2)
    (hm : MonotoneOn H₂ (Set.Ioc 0 (3/2))) (hp : 0 ≤ dp₂b)
    (ht : H₂ (3/2) = -(3/2) * dp₂b) : H₂ y ≤ 0 := by
  have hh := hm ⟨hy, hb⟩ (by constructor <;> norm_num) hb
  linarith

/-- The tangent line to the convex P₂ at b is a lower bound everywhere.
As y/b − 1 ≤ 0, replacing H₂(y) by H₂(b) only decreases the test. -/
theorem low_terminal_nonneg {P₂ H₂ : ℝ → ℝ} {y dp₂b : ℝ}
    (hy : 0 < y) (hb : y ≤ 3/2)
    (hc : ConvexOn ℝ (Set.Ioc 0 (3/2)) P₂)
    (hm : MonotoneOn H₂ (Set.Ioc 0 (3/2)))
    (hd : HasDerivAt P₂ dp₂b (3/2))
    (hz : P₂ (3/2) = 0) (ht : H₂ (3/2) = -(3/2) * dp₂b) :
    0 ≤ P₂ y + (y / (3/2) - 1) * H₂ y := by
  rcases hb.eq_or_lt with he | hl
  · rw [he, hz]; norm_num
  have h₁ : (3/2 : ℝ) ∈ Set.Ioc 0 (3/2) := by constructor <;> norm_num
  have h₂ := hc.slope_le_deriv ⟨hy, hb⟩ h₁ hl hd.differentiableAt
  rw [hd.deriv, slope_def_field, hz, div_le_iff₀ (sub_pos.mpr hl)] at h₂
  have h₃ := mul_le_mul_of_nonpos_left (hm ⟨hy, hb⟩ h₁ hb)
    (show y / (3/2) - 1 ≤ 0 by linarith)
  rw [ht] at h₃
  linarith only [h₂, h₃]

/-- The extension exponent is positive and less than 30 already from
the two cutoff equations and the trace bounds on P₁ and H₁. -/
theorem low_exponent_bounds {p h r t : ℝ} (hp : 0.007 < p) (hP : p < 0.011)
    (hv : 0.040 < -h) (hV : -h < 0.045)
    (hr : 0 + 2 * (3/2 - 4/3) * r = p)
    (ht : -(3/2) * r + 2 * (3/2 - 4/3) * t = h + 2 * (4/3) * r) :
    0 < t / r - 1 ∧ t / r - 1 < 30 := by
  obtain ⟨hl, hu⟩ := lowDP₂_endpoint hr rfl hp hP
  have hr0 : 0 < r := by linarith
  constructor
  · rw [sub_pos, lt_div_iff₀ hr0]
    linarith
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ hr0]
    linarith

end ConwaySloane.Three

end

end
