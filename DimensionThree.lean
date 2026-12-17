module

public import ConwaySloane
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Conway–Sloane in dimension three

The target `ConjectureThree` is proved in `ThreeDimensions`. It concerns every finite nonempty
codebook in three dimensions. The high-rate limit varies the output budget M
with dimension fixed at 3. No expansion as n tends to infinity is used.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter
open scoped Real Topology

namespace ConwaySloane

/-- The third target. Equation (4) is a lower bound at the fixed dimension 3. -/
def ConjectureThree : Prop := lowerBound 3 ≤ G 3

/-- The full conjecture includes this instance by specialization. -/
theorem Conjecture.three (h : Conjecture) : ConjectureThree :=
  h 3 (by decide)

/-- Equivalent proof goal for an arbitrary finite nonempty codebook. -/
theorem conjectureThree_iff_codebooks :
    ConjectureThree ↔ ∀ C : Codebook 3, lowerBound 3 ≤ nsm C :=
  le_G_iff (lowerBound 3)

/-- All measurable assignments to the output set are allowed. -/
theorem conjectureThree_iff_assignments :
    ConjectureThree ↔ ∀ (C : Codebook 3) (q : Point 3 → Point 3),
      Measurable q → (∀ᵐ x ∂volume.restrict (cube 3), q x ∈ C.sites) →
      lowerBound 3 ≤ (C.sites.card : ℝ) ^ (2 / (3 : ℝ)) *
        ((∫ x in cube 3, sqDist x (q x)) / 3) := by
  rw [conjectureThree_iff_codebooks]
  constructor
  · intro h C q hq hC
    have hu := (h C).trans (mul_le_mul_of_nonneg_left (mse_le_assignment C q hq hC)
      (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    simpa only [Nat.cast_ofNat] using hu
  · intro h C
    obtain ⟨q, hq, hC, he⟩ := exists_measurable_nearest C
    specialize h C q hq (Eventually.of_forall hC)
    simp_rw [he] at h
    simpa only [nsm, mse, Nat.cast_ofNat] using h

/-- The high-rate formulation for a uniform source in the unit cube. -/
theorem conjectureThree_iff_limit :
    ConjectureThree ↔ ∃ g : ℝ,
      Tendsto (fun M : ℕ => (M : ℝ) ^ (2 / (3 : ℝ)) * optimalMSE 3 M) atTop (𝓝 g) ∧
      lowerBound 3 ≤ g := by
  have he (g : ℝ) : IsQuantizationConstant 3 g ↔
      Tendsto (fun M : ℕ => (M : ℝ) ^ (2 / (3 : ℝ)) * optimalMSE 3 M) atTop (𝓝 g) := by
    have f : scaledOptimal 3 = fun M : ℕ => (M : ℝ) ^ (2 / (3 : ℝ)) * optimalMSE 3 M := by
      funext M
      simp only [scaledOptimal, Nat.cast_ofNat]
    rw [IsQuantizationConstant, f]
  constructor
  · exact fun h => ⟨G 3, (he _).mp (tendsto_scaledOptimal (by decide)), h⟩
  · rintro ⟨g, hg, hb⟩
    exact hb.trans_eq ((isQuantizationConstant_iff (n := 3) (by decide) g).mp ((he g).mpr hg))

/-- The normalized optimum at every positive budget is bounded below
exactly when the limiting coefficient is. -/
theorem conjectureThree_iff_budgets :
    ConjectureThree ↔ ∀ M : ℕ, 0 < M → lowerBound 3 ≤ scaledOptimal 3 M := by
  constructor
  · intro h M hM
    exact le_trans (show lowerBound 3 ≤ G 3 from h) (G_le_scaledOptimal 3 hM)
  · intro h
    exact ge_of_tendsto (tendsto_scaledOptimal (n := 3) (by decide))
      ((eventually_gt_atTop 0).mono h)

/-! ## Exact evaluation of the right-hand side -/

/-- On [2,3], the antiderivative of the Schläfli integrand is arcsec. -/
private theorem arccos_inv_deriv {x : ℝ} (hx : 2 ≤ x) :
    HasDerivAt (fun t : ℝ => Real.arccos (1 / t)) (1 / (x * Real.sqrt (x ^ 2 - 1))) x := by
  have hx' : 0 < x := by linarith
  have hx₂ : 0 < x ^ 2 - 1 := by nlinarith
  have ha : x⁻¹ ≠ -1 := ne_of_gt (by linarith [inv_pos.mpr hx'])
  have hb : x⁻¹ ≠ 1 := ne_of_lt (by rw [← one_div, div_lt_one hx']; linarith)
  have he : 1 / (x * Real.sqrt (x ^ 2 - 1)) =
      -(1 / Real.sqrt (1 - (x⁻¹) ^ 2)) * (-(x ^ 2)⁻¹) := by
    rw [show 1 - (x⁻¹) ^ 2 = (x ^ 2 - 1) / x ^ 2 by field_simp,
      Real.sqrt_div hx₂.le, Real.sqrt_sq hx'.le]
    have hs := Real.sqrt_pos.mpr hx₂
    field_simp
  rw [he]
  simpa only [one_div, Function.comp_def] using! (Real.hasDerivAt_arccos ha hb).comp x (hasDerivAt_inv hx'.ne')

theorem schlafli_three : schlafli 3 3 = (Real.arccos (1 / 3) - π / 3) / π := by
  have hint : IntervalIntegrable (fun t : ℝ => 1 / (t * Real.sqrt (t ^ 2 - 1)))
      MeasureTheory.volume 2 3 := by
    refine ContinuousOn.intervalIntegrable_of_Icc (by norm_num) ?_
    refine continuousOn_const.div
      (continuous_id.mul ((continuous_id.pow 2).sub continuous_const).sqrt).continuousOn ?_
    intro t ht
    have ht' : 2 ≤ t := ht.1
    have hpos : 0 < t := by linarith
    have hs : 0 < Real.sqrt (t ^ 2 - 1) := Real.sqrt_pos.mpr (by nlinarith)
    exact (mul_pos hpos hs).ne'
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t : ℝ => Real.arccos (1 / t)) (fun t ht =>
      arccos_inv_deriv (by rw [Set.uIcc_of_le (by norm_num : (2 : ℝ) ≤ 3)] at ht; exact ht.1)) hint
  have hpi := Real.pi_pos
  have hcos : Real.arccos (1 / 2) = π / 3 := by
    rw [← Real.cos_pi_div_three, Real.arccos_cos (by positivity) (by linarith)]
  norm_num only [schlafli, Nat.cast_zero, zero_add]
  rw [he, hcos]

theorem lowerBound_three :
    lowerBound 3 = (43 / 1440) * (4 : ℝ) ^ (1 / (3 : ℝ)) * (6 : ℝ) ^ (4 / (3 : ℝ)) *
      ((Real.arccos (1 / 3) - π / 3) / π) ^ (2 / (3 : ℝ)) := by
  norm_num [lowerBound, H, Finset.sum_range_succ, Nat.factorial, schlafli_three]

/-- Equation (4) in dimension three, with a single real power. -/
theorem lowerBound_three_closed :
    lowerBound 3 = (43 / 1440) *
      (24 * (3 * Real.arccos (1 / 3) - π) / π) ^ (2 / (3 : ℝ)) := by
  let z := (Real.arccos (1 / 3) - π / 3) / π
  have hz : 0 ≤ z := by
    have h := schlafli_diag_pos (n := 3) (by decide)
    simpa only [Nat.cast_ofNat, schlafli_three, z] using h.le
  have h₄ : (4 : ℝ) ^ (1 / (3 : ℝ)) = (2 : ℝ) ^ (2 / (3 : ℝ)) := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num,
      ← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have h₆ : (6 : ℝ) ^ (4 / (3 : ℝ)) = (6 ^ (2 : ℕ) : ℝ) ^ (2 / (3 : ℝ)) := by
    rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 6)]
    norm_num
  have he : 24 * (3 * Real.arccos (1 / 3) - π) / π = 2 * 6 ^ (2 : ℕ) * z := by
    unfold z
    ring
  rw [lowerBound_three, h₄, h₆, he, Real.mul_rpow (by norm_num) hz,
    Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by norm_num)]
  simp only [z, mul_assoc]

/-- A proof of this explicit integral bound for every finite codebook is
exactly what the dimension-three conjecture requires. -/
theorem conjectureThree_iff_integral :
    ConjectureThree ↔ ∀ C : Codebook 3,
      (43 / 1440) * (24 * (3 * Real.arccos (1 / 3) - π) / π) ^ (2 / (3 : ℝ)) ≤
        (C.sites.card : ℝ) ^ (2 / (3 : ℝ)) *
          ((∫ x in cube 3, C.sites.inf' C.nonempty (fun y =>
            ∑ j : Fin 3, (x j - y j) ^ 2)) / 3) := by
  rw [conjectureThree_iff_codebooks, lowerBound_three_closed]
  simp only [nsm, mse, error, sqDist, Nat.cast_ofNat]

end ConwaySloane
end
end
