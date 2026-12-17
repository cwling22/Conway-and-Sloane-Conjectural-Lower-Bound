module

public import ConwaySloane
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# Comparison of the two normalized errors
-/

/-!
## Conway–Sloane in sufficiently large dimensions

The comparison below separates the two expansions. The module
AppendixC proves `CExpansion`. Only `GExpansion` remains as input
to the final theorem in LargeDimensions.
The constants `G` and `lowerBound` come from the original quantization problem.
All logarithms are natural. Limits are over the natural dimension n.
-/

@[expose] public section

noncomputable section

open Asymptotics Filter
open scoped Real Topology

namespace ConwaySloane

/-- Bₙ in equation (2), the sphere bound for distortion per coordinate. -/
def sphereBound (n : ℕ) : ℝ :=
  Real.Gamma ((n : ℝ) / 2 + 1) ^ (2 / (n : ℝ)) / (((n : ℝ) + 2) * π)

theorem sphereBound_pos (n : ℕ) : 0 < sphereBound n :=
  div_pos (Real.rpow_pos_of_pos (Real.Gamma_pos_of_pos (by positivity)) _) (by positivity)

/-- The common term of the two proposed expansions. -/
def mainTerm (n : ℕ) : ℝ :=
  1 + 2 * (1 - Real.eulerMascheroniConstant) / (n : ℝ)

/-- The scale of the first term that survives subtraction. -/
def gapScale (n : ℕ) : ℝ := Real.log n ^ 2 / (n : ℝ) ^ 2

def gRate (n : ℕ) : ℝ := Real.log n * Real.log (Real.log n) / (n : ℝ) ^ 2

def cRate (n : ℕ) : ℝ := Real.log n / (n : ℝ) ^ 2

/-- First input, the proposed expansion of the normalized optimal error. -/
def GExpansion : Prop :=
  (fun n : ℕ => G n / sphereBound n - mainTerm n) =O[atTop] gRate

/-- Second input, the proposed expansion of the normalized right side of (4). -/
def CExpansion : Prop :=
  (fun n : ℕ => lowerBound n / sphereBound n - (mainTerm n - 2 * gapScale n))
    =O[atTop] cRate

/-- Cₙ is the function `lowerBound` in the imported module. -/
def normalizedGap (n : ℕ) : ℝ := (G n - lowerBound n) / sphereBound n

theorem gapScale_pos {n : ℕ} (hn : 1 < n) : 0 < gapScale n := by
  have hl := Real.log_pos (show (1 : ℝ) < (n : ℝ) by exact_mod_cast hn)
  unfold gapScale
  positivity

private theorem log_dim_atTop :
    Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

/-- log n / n² is negligible compared with log n log log n / n². -/
theorem cRate_isLittleO_gRate : cRate =o[atTop] gRate := by
  have ht : Tendsto (fun n : ℕ => Real.log (Real.log n)) atTop atTop :=
    Real.tendsto_log_atTop.comp log_dim_atTop
  have ho : (fun _ : ℕ => (1 : ℝ)) =o[atTop] (fun n : ℕ => Real.log (Real.log n)) :=
    (isLittleO_const_id_atTop (1 : ℝ)).comp_tendsto ht
  refine ((isBigO_refl cRate atTop).mul_isLittleO ho).congr (fun _ => mul_one _) ?_
  intro n
  unfold cRate gRate
  ring

/-- The decisive comparison is log log n = o(log n). -/
theorem gRate_isLittleO_gapScale : gRate =o[atTop] gapScale := by
  have ho : (fun n : ℕ => Real.log (Real.log n)) =o[atTop] (fun n : ℕ => Real.log n) :=
    Real.isLittleO_log_id_atTop.comp_tendsto log_dim_atTop
  refine ((isBigO_refl cRate atTop).mul_isLittleO ho).congr ?_ ?_
  · intro n
    unfold cRate gRate
    ring
  · intro n
    unfold cRate gapScale
    ring

/-- Subtract the expansions, retaining the sharper big-O remainder. -/
theorem gap_remainder (hG : GExpansion) (hC : CExpansion) :
    (fun n => normalizedGap n - 2 * gapScale n) =O[atTop] gRate := by
  unfold GExpansion at hG
  unfold CExpansion at hC
  refine (hG.sub (hC.trans cRate_isLittleO_gRate.isBigO)).congr_left ?_
  intro n
  rw [normalizedGap, sub_div]
  ring

/-- The relative gap is asymptotic to twice the scale (log n)²/n². -/
theorem normalizedGap_limit (hG : GExpansion) (hC : CExpansion) :
    Tendsto (fun n => normalizedGap n / gapScale n) atTop (𝓝 2) := by
  have ho := (gap_remainder hG hC).trans_isLittleO gRate_isLittleO_gapScale
  have ht := ho.tendsto_div_nhds_zero.add_const 2
  rw [zero_add] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 1] with n hn
  rw [sub_div, mul_div_cancel_right₀ _ (gapScale_pos hn).ne', sub_add_cancel]

/-- Same limit written just in terms of n, Gₙ, Cₙ and Bₙ. -/
theorem gap_limit (hG : GExpansion) (hC : CExpansion) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * (G n - lowerBound n) /
      (sphereBound n * Real.log n ^ 2)) atTop (𝓝 2) := by
  apply (normalizedGap_limit hG hC).congr'
  refine Eventually.of_forall fun n => ?_
  simp only [normalizedGap, gapScale, div_eq_mul_inv, mul_inv, inv_inv]
  ring

/-- Every fixed positive factor below 2 gives an eventual lower margin. -/
theorem eventually_gap_gt (hG : GExpansion) (hC : CExpansion) {a : ℝ} (ha : a < 2) :
    ∀ᶠ n in atTop, a * gapScale n * sphereBound n < G n - lowerBound n := by
  filter_upwards [eventually_gt_atTop 1, (normalizedGap_limit hG hC).eventually
    (lt_mem_nhds ha)] with n hn h
  exact (lt_div_iff₀ (sphereBound_pos n)).mp ((lt_div_iff₀ (gapScale_pos hn)).mp h)

/-- The conjectural inequality is strict for all sufficiently large n,
conditional on the two displayed asymptotic estimates. -/
theorem eventually_strict (hG : GExpansion) (hC : CExpansion) :
    ∀ᶠ n in atTop, lowerBound n < G n := by
  simpa only [zero_mul, sub_pos] using eventually_gap_gt hG hC (a := 0) (by norm_num)

/-- A threshold formulation of the partial result. -/
theorem large_dimensions (hG : GExpansion) (hC : CExpansion) :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ n : ℕ, N ≤ n → lowerBound n < G n := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((eventually_strict hG hC).and (eventually_ge_atTop 2))
  exact ⟨N, (hN N le_rfl).2, fun n hn => (hN n hn).1⟩

end ConwaySloane

end

end
