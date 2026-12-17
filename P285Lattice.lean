module

public import P285Poisson
import Mathlib.Analysis.PSeries
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-!
# Absolute and locally uniform convergence on the cubic lattice

A Schwartz bound of order six controls the shifted lattice sum by a product
of three summable one-dimensional series, uniformly on each compact set.
-/

@[expose] public section
noncomputable section

open scoped SchwartzMap

namespace ConwaySloane.Paper285

private theorem summable_majorant :
    Summable fun n : CubicIndex => 1 / ∏ i, (1 + |(n i : ℝ)|)^2 := by
  let b (m : ℤ) := 1 / (1 + |(m : ℝ)|)^2
  have hb : Summable b := by
    have h := (summable_nat_add_iff (f := fun m : ℕ => 1 / (m : ℝ)^2) 1).mpr
      (Real.summable_one_div_nat_pow.mpr (by decide))
    rw [summable_int_iff_summable_nat_and_neg]
    simpa [b, add_comm] using h
  have h := summable_mul_of_summable_norm
    (summable_mul_of_summable_norm hb.norm hb.norm).norm hb.norm
  let e (n : CubicIndex) := ((n 0, n 1), n 2)
  have he : Function.Injective e := by
    intro x y hxy
    simp only [e, Prod.mk.injEq] at hxy
    funext i
    fin_cases i
    · exact hxy.1.1
    · exact hxy.1.2
    · exact hxy.2
  exact (h.comp_injective he).congr fun n => by
    simp only [Function.comp_apply, e, b, Fin.prod_univ_three, one_div, mul_inv]

private theorem uniform_lattice_bound (g : 𝓢(E, ℂ)) (R : ℝ) (hR : 0 ≤ R) :
    ∃ b : CubicIndex → ℝ, Summable b ∧ ∀ n x, ‖x‖ ≤ R → ‖g (x + lattice n)‖ ≤ b n := by
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ y, (1 + ‖y‖)^6 * ‖g y‖ ≤ C := by
    refine ⟨2 ^ 6 * (Finset.Iic ((6, 0) : ℕ × ℕ)).sup (fun m => SchwartzMap.seminorm ℝ m.1 m.2) g, fun y => ?_⟩
    simpa only [norm_iteratedFDeriv_zero] using
      SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (6, 0)) (k := 6)
        (n := 0) le_rfl le_rfl g y
  refine ⟨_, summable_majorant.mul_left ((1 + R)^6 * C), ?_⟩
  intro n x hx
  let y := x + lattice n
  have hi (i : Fin 3) : 1 + |(n i : ℝ)| ≤ (1 + R) * (1 + ‖y‖) := by
    have hu : |(n i : ℝ)| ≤ ‖lattice n‖ := PiLp.norm_apply_le (lattice n) i
    have hv : ‖lattice n‖ ≤ ‖y‖ + ‖x‖ := by simpa [y] using norm_sub_le y x
    nlinarith [mul_nonneg hR (norm_nonneg y)]
  have he : ∏ i, (1 + |(n i : ℝ)|)^2 ≤ (1 + R)^6 * (1 + ‖y‖)^6 := by
    calc
      _ ≤ ∏ _i : Fin 3, ((1 + R) * (1 + ‖y‖))^2 :=
        Finset.prod_le_prod₀ (fun i _ => sq_nonneg _) fun i _ =>
          pow_le_pow_left₀ (by positivity) (hi i) _
      _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]; ring
  rw [← mul_div_assoc, mul_one, le_div_iff₀ (by positivity), mul_comm]
  exact ((mul_le_mul_of_nonneg_right he (norm_nonneg _)).trans
    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hC y) (by positivity)))

theorem summable_lattice (g : 𝓢(E, ℂ)) (x : E) :
    Summable fun n => g (x + lattice n) := by
  obtain ⟨_, hb, h⟩ := uniform_lattice_bound g ‖x‖ (norm_nonneg _)
  exact Summable.of_norm_bounded hb fun n => h n x le_rfl

theorem continuous_periodization (g : 𝓢(E, ℂ)) :
    Continuous (fun x => ∑' n, g (x + lattice n)) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  obtain ⟨_, hb, h⟩ := uniform_lattice_bound g (‖x‖ + 1) (by positivity)
  have hc : ContinuousOn (fun y => ∑' n, g (y + lattice n))
      (Metric.closedBall (0:E) (‖x‖ + 1)) := by
    apply continuousOn_tsum (fun n =>
      (g.continuous.comp (continuous_id.add continuous_const)).continuousOn) hb
    intro n y hy
    exact h n y (by simpa using Metric.mem_closedBall.mp hy)
  exact hc.continuousAt (Metric.closedBall_mem_nhds_of_mem (by simp))

end ConwaySloane.Paper285
end
end
