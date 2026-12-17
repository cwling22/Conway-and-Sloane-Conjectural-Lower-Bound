module

public import ThreeBase

/-! # Convexity and monotonicity of the second-level fields on the low range -/

@[expose] public section
noncomputable section

namespace ConwaySloane.Three

/-- Each integrand for P₂′ is monotone in y as both t² and P₁″ are nonnegative. -/
theorem dp2_monotone : MonotoneOn dp2 (Set.Ioc 0 (3/2)) := by
  have hc (z : ℝ) (hz : z ∈ Set.Ioc (0 : ℝ) (3/2)) :
      ContinuousOn (fun t => dp1 F0 (lowZ z t) * t ^ 2) (Set.Icc 0 1) :=
    (dp1_cont.comp (continuous_lowZ z).continuousOn
      (fun _ ht => (lowZ_mem_pos hz.1 hz.2 ht).1)).mul (continuous_id.pow 2).continuousOn
  intro x hx y hy hxy
  refine intervalIntegral.integral_mono_on zero_le_one
    ((hc x hx).intervalIntegrable_of_Icc zero_le_one)
    ((hc y hy).intervalIntegrable_of_Icc zero_le_one) ?_
  intro t ht
  have hm : lowZ x t ≤ lowZ y t :=
    add_le_add_right (mul_le_mul_of_nonneg_right (sub_le_sub_right hxy _) (sq_nonneg t)) _
  exact mul_le_mul_of_nonneg_right (dp1_monotone F0
    (lowZ_mem_pos hx.1 hx.2 ht).1 (lowZ_mem_pos hy.1 hy.2 ht).1 hm) (sq_nonneg t)

theorem low_dh2_nonneg {y : ℝ} (hy : 0 < y) (hb : y ≤ 3/2) : 0 ≤ dh2 y :=
  lowDH₂_nonneg hy hb (fun _ hz => (dh1_pos hz.1).le) (fun _ hz => (ddp1_pos hz.1).le)

/-- Convexity of P₂ follows from monotonicity of the derivative integral. -/
theorem p2_convex (hp : ∀ y, 0 < y → HasDerivAt p2 (dp2 y) y) :
    ConvexOn ℝ (Set.Ioc 0 (3/2)) p2 := by
  refine MonotoneOn.convexOn_of_deriv (convex_Ioc _ _)
    (fun x hx => (hp x hx.1).continuousAt.continuousWithinAt)
    (fun x hx => (hp x (interior_subset hx).1).differentiableAt.differentiableWithinAt) ?_
  exact (dp2_monotone.mono interior_subset).congr
    (fun x hx => (hp x (interior_subset hx).1).deriv.symm)

/-- H₂ is increasing in the weak sense throughout the low range. -/
theorem h2_monotone (hh : ∀ y, 0 < y → HasDerivAt h2 (dh2 y) y) :
    MonotoneOn h2 (Set.Ioc 0 (3/2)) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := dh2) (convex_Ioc _ _)
    (fun x hx => (hh x hx.1).continuousAt.continuousWithinAt)
    (fun x hx => (hh x (interior_subset hx).1).hasDerivWithinAt) ?_
  exact fun _ hx => low_dh2_nonneg (interior_subset hx).1 (interior_subset hx).2

end ConwaySloane.Three

end
end
