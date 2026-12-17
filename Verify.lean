module

import LargeDimensions
import ThreeDimensions

open ConwaySloane

#print ConwaySloane.Conjecture
#print ConwaySloane.G
#print ConwaySloane.optimalMSE
#print ConwaySloane.scaledOptimal
#print ConwaySloane.lowerBound
#check ConwaySloane.conjecture_iff_limit
#check ConwaySloane.conjecture_iff_codebooks
#check ConwaySloane.conjecture_iff_assignments
#print axioms ConwaySloane.Conjecture
#print axioms ConwaySloane.conjecture_iff_codebooks
#print axioms ConwaySloane.conjecture_iff_assignments
#print axioms ConwaySloane.tendsto_scaledOptimal
#print axioms ConwaySloane.optimalMSE_eq_exact
#print axioms ConwaySloane.conjecture_iff_limit
#print axioms ConwaySloane.lowerBound_pos
#print axioms ConwaySloane.lowerBound_one
#print axioms ConwaySloane.lowerBound_two

#print ConwaySloane.ConjectureThree
#check ConwaySloane.Conjecture.three
#check ConwaySloane.lowerBound_three_closed
#check ConwaySloane.conjectureThree_iff_integral
#print axioms ConwaySloane.Conjecture.three
#print axioms ConwaySloane.schlafli_three
#print axioms ConwaySloane.lowerBound_three_closed
#print axioms ConwaySloane.conjectureThree_iff_codebooks
#print axioms ConwaySloane.conjectureThree_iff_assignments
#print axioms ConwaySloane.conjectureThree_iff_limit
#print axioms ConwaySloane.conjectureThree_iff_budgets
#print axioms ConwaySloane.conjectureThree_iff_integral

example : ConjectureThree ↔ lowerBound 3 ≤ G 3 := Iff.rfl

example (h : ∀ C : Codebook 3, lowerBound 3 ≤ nsm C) : ConjectureThree :=
  conjectureThree_iff_codebooks.mpr h

section CheckingThree
open ConwaySloane.Three
open scoped Real

-- The geometric input and the comparison are both proved.
#print ConwaySloane.Three.PeriodicConeDecomposition
#check periodicConeDecomposition
#check signed_cone_formula
#check VF.sum_avg_cones
#check conjectureThree
#check three_dimensional_bound
#check three_dimensional_assignment
#check three_dimensional_limit
#print axioms periodicConeDecomposition
#print axioms signed_cone_formula
#print axioms VF.sum_avg_cones
#print axioms conjectureThree
#print axioms three_dimensional_bound
#print axioms three_dimensional_assignment
#print axioms three_dimensional_limit
#print axioms lowerBound_three_le_nsm
#print axioms lowerBound_three_le_G
#print axioms lowerBound_three_le_scaledOptimal
#check conjectureThree_of_geometry
#check periodic_below
#check edge_comparison
#check triangle_comparison
#check tetrahedron_comparison
#check Transfer.comparison
#print axioms edge_comparison
#print axioms triangle_comparison
#print axioms tetrahedron_comparison
#print axioms periodic_below
#print axioms unfold_cells
#print axioms cell_eq_halfspaces
#print axioms spatial_moments
#print axioms conjectureThree_of_geometry

-- Recheck the end-to-end conclusion with equation (4) evaluated.
example :
    43 / 1440 * (24 * (3 * Real.arccos (1 / 3) - π) / π) ^ (2 / (3 : ℝ)) ≤ G 3 := by
  rw [← lowerBound_three_closed]
  exact conjectureThree

-- Check the unnormalized distortion per vector for every output budget.
example (M : ℕ) (hM : 0 < M) :
    3 * lowerBound 3 ≤ (M : ℝ) ^ (2 / (3 : ℝ)) * (3 * optimalMSE 3 M) := by
  have h := lowerBound_three_le_scaledOptimal M hM
  simp only [scaledOptimal, Nat.cast_ofNat] at h
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left h (by norm_num)
-- Expand the source, reproduction alphabet, metric and normalization.
open MeasureTheory Filter
open scoped Topology

example (C : Codebook 3) (q : (Fin 3 → ℝ) → Fin 3 → ℝ) (hq : Measurable q)
    (hC : ∀ᵐ x ∂volume.restrict (Set.Icc (0 : Fin 3 → ℝ) (fun _ => 1)), q x ∈ C.sites) :
    43 / 1440 * (24 * (3 * Real.arccos (1 / 3) - π) / π) ^ (2 / (3 : ℝ)) ≤
      (C.sites.card : ℝ) ^ (2 / (3 : ℝ)) *
        ((∫ x in Set.Icc (0 : Fin 3 → ℝ) (fun _ => 1), ∑ j, (x j - q x j)^2) / 3) := by
  rw [← lowerBound_three_closed]
  exact three_dimensional_assignment C q hq hC

-- Take the infimum over exactly m points before passing to the limit.
example :
    Tendsto (fun m : ℕ => (m : ℝ) ^ (2 / (3 : ℝ)) *
        (⨅ C : {C : Codebook 3 // C.sites.card = m}, mse C.val)) atTop (𝓝 (G 3)) ∧
      lowerBound 3 ≤ G 3 := by
  refine ⟨three_dimensional_limit.1.congr' ?_, conjectureThree⟩
  filter_upwards [eventually_gt_atTop 0] with m hm
  rw [optimalMSE_eq_exact (by decide : 0 < 3) hm]

end CheckingThree

#print ConwaySloane.sphereBound
#print ConwaySloane.GExpansion
#print ConwaySloane.CExpansion
#check ConwaySloane.schlafli_endpoint_bound
#check ConwaySloane.cExpansion
#check ConwaySloane.normalized_gap_tendsto_two
#check ConwaySloane.large_dimensions_of_gExpansion
#check ConwaySloane.finite_reduction
#print axioms ConwaySloane.schlafli_endpoint_bound
#print axioms ConwaySloane.cExpansion
#print axioms ConwaySloane.normalized_gap_tendsto_two
#print axioms ConwaySloane.positive_margin
#print axioms ConwaySloane.large_dimensions_of_gExpansion
#print axioms ConwaySloane.eventual_of_lower_estimate
#print axioms ConwaySloane.finite_reduction

open Filter Asymptotics
open scoped Real

-- Check the expanded formula directly, without abbreviations for the rates.
example :
    (fun n : ℕ => lowerBound n / sphereBound n -
      (1 + 2 * (1 - Real.eulerMascheroniConstant) / (n : ℝ)
        - 2 * Real.log n ^ 2 / (n : ℝ) ^ 2))
      =O[atTop] (fun n : ℕ => Real.log n / (n : ℝ) ^ 2) := by
  have h := cExpansion
  unfold CExpansion at h
  refine h.congr_left fun n => ?_
  unfold mainTerm gapScale
  ring

-- Check the final implication against the proposed premise, written in full.
example (h :
    (fun n : ℕ => G n / sphereBound n -
      (1 + 2 * (1 - Real.eulerMascheroniConstant) / (n : ℝ)))
      =O[atTop] (fun n : ℕ => Real.log n * Real.log (Real.log n) / (n : ℝ) ^ 2)) :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ n : ℕ, N ≤ n → lowerBound n < G n :=
  large_dimensions_of_gExpansion h

