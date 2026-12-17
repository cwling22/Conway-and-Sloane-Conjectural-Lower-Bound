module

public import P285Benchmark
public import P285Geometry
public import P285Cubic

/-!
# The conditional strict improvement in dimension three

The profiles must work simultaneously for the radial certificates
and the geometric estimate. This file does not use the angle-sum
theorem or assume the Conway–Sloane conjecture.
-/

@[expose] public section
noncomputable section

open MeasureTheory
namespace ConwaySloane.Paper285

/-- After the retained-site selection and subtraction of full charges,
the local geometric estimate is needed for each periodic configuration.
The window contains every contributing translate, and may be enlarged. -/
def GeometricEstimate : Prop :=
  ∀ M : Three.UnitMotif, ∃ (N : ℕ) (x : Fin N → E) (L : ℝ),
    0 < L ∧ (N:ℝ) ≤ L^3 ∧
    (∀ i j n, (i ≠ j ∨ n ≠ 0) → h ≤ sepDist x L i j n) ∧
    ∀ U : Finset CubicIndex, (∀ n, n ∈ U ↔ -n ∈ U) →
      (∀ i j n, sepDist x L i j n < 2*T → n ∈ U) →
      ∃ D : ∀ i, RegionalData x L U paperProfile i,
        m + v*b + (1 - (N:ℝ)/L^3)*g +
          (1/L^3) * ∑ i, localTerm x L U paperProfile i (D i) ≤ Three.periodicQ M

/-- The complete remaining input consists of geometry and the radial
grids. No separate hypothesis about the Fourier transform is needed. -/
theorem periodic_of_estimates (geo : GeometricEstimate) (grid : RadialGrid paperProfile)
    (M : Three.UnitMotif) : 0.233641430047290206 ≤ Three.periodicQ M := by
  obtain ⟨N, x, L, hL, hN, hx, hr⟩ := geo M
  obtain ⟨U, hu, hc⟩ := exists_window x hL (2*T)
  obtain ⟨D, hl⟩ := hr U hu hc
  exact local_to_uniform x L U grid hL hN hx hu hc D _ hl

theorem coefficient_of_estimates (geo : GeometricEstimate) (grid : RadialGrid paperProfile) :
    0.233641430047290206 ≤ 3 * G 3 :=
  Three.G_bound_of_periodic (periodic_of_estimates geo grid)

theorem strict_of_estimates (geo : GeometricEstimate) (grid : RadialGrid paperProfile) :
    3 * lowerBound 3 < 0.23364143 ∧ 0.23364143 < 3 * G 3 :=
  ⟨strict_comparison, lt_of_lt_of_le (by norm_num) (coefficient_of_estimates geo grid)⟩

theorem conjectureThree_of_estimates (geo : GeometricEstimate) (grid : RadialGrid paperProfile) :
    ConjectureThree := by
  obtain ⟨h₁,h₂⟩ := strict_of_estimates geo grid
  unfold ConjectureThree
  linarith

theorem budget_of_estimates (geo : GeometricEstimate) (grid : RadialGrid paperProfile)
    (M : ℕ) (hM : 0 < M) :
    0.23364143 < 3 * scaledOptimal 3 M :=
  (strict_of_estimates geo grid).2.trans_le (mul_le_mul_of_nonneg_left
    (G_le_scaledOptimal 3 hM) (by norm_num))

/-- The input budget may exceed the number of outputs used by the assignment. -/
theorem assignment_of_estimates (geo : GeometricEstimate) (grid : RadialGrid paperProfile)
    (M : ℕ) (A : Codebook 3) (hA : A.sites.card ≤ M)
    (Q : Point 3 → Point 3) (hm : Measurable Q)
    (hr : ∀ᵐ x ∂volume.restrict (cube 3), Q x ∈ A.sites) :
    0.23364143 < (M : ℝ) ^ (2/3:ℝ) * ∫ x in cube 3, sqDist x (Q x) := by
  have hM : 0 < M := lt_of_lt_of_le (Finset.card_pos.mpr A.nonempty) hA
  have h := (optimalMSE_le A hA).trans (mse_le_assignment A Q hm hr)
  have he := budget_of_estimates geo grid M hM
  simp only [scaledOptimal, Nat.cast_ofNat] at he h
  have hx := mul_le_mul_of_nonneg_left h (show 0 ≤ (M:ℝ) ^ (2/3:ℝ) by positivity)
  linarith only [hx, he]

end ConwaySloane.Paper285
end
end
