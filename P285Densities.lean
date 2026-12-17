module

public import P285Radial
public import P285Scalar

/-!
# From marked-site sums to the density inequality

The two retained classes are counted by their indicator functions.
Their intensities and the unused intensity sum to one, so the scalar
comparison applies even when either class or the entire motif is empty.
-/

@[expose] public section
noncomputable section

namespace ConwaySloane.Paper285

theorem density_bound {N : ℕ} (a : Fin N → Bool) {L J pairs : ℝ} (hL : 0 < L)
    (hN : (N:ℝ) ≤ L^3)
    (hlower : m + v*b + (1 - (N:ℝ)/L^3)*g +
      (1/L^3) * (∑ i, (v*C - (if a i then M2 else M1))) + pairs ≤ J)
    (hp : fhat0 * ((∑ i, markWeight (a i)) / L^3)^2 -
      P 0 * ((∑ i, (markWeight (a i))^2) / L^3) ≤ pairs) :
    0.233641430047290206 ≤ J := by
  let n₁ := ∑ i, if a i then 0 else (1:ℝ)
  let n₂ := ∑ i, if a i then (1:ℝ) else 0
  have split_sum (u : Bool → ℝ) :
      ∑ i, u (a i) = n₁ * u false + n₂ * u true := by
    unfold n₁ n₂
    rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    cases a i <;> simp
  have hcard : (N:ℝ) = n₁ + n₂ := by simpa using split_sum (fun _ => 1)
  have hn₁ : 0 ≤ n₁ := Finset.sum_nonneg fun i _ => by split <;> norm_num
  have hn₂ : 0 ≤ n₂ := Finset.sum_nonneg fun i _ => by split <;> norm_num
  have h₀ : 0 ≤ 1 - (N:ℝ)/L^3 := sub_nonneg.mpr ((div_le_one (by positivity)).mpr hN)
  have hsum : 1 - (N:ℝ)/L^3 + n₁/L^3 + n₂/L^3 = 1 := by rw [hcard]; ring
  refine uniform_bound J _ _ _ h₀ (by positivity : 0 ≤ n₁/L^3)
    (by positivity : 0 ≤ n₂/L^3) hsum (nine_of_eight (pairs := pairs) hsum ?_ ?_)
  · have hc : (1/L^3) * (∑ i, (v*C - (if a i then M2 else M1))) =
        n₁/L^3 * (v*C-M1) + n₂/L^3 * (v*C-M2) := by
      rw [split_sum (fun b => v*C - (if b then M2 else M1))]
      simp only [Bool.false_eq_true, ite_false, ite_true]
      ring
    rwa [hc] at hlower
  · have hw : (∑ i, markWeight (a i)) / L^3 = n₁/L^3 + rho*(n₂/L^3) := by
      rw [split_sum markWeight]
      simp only [markWeight, Bool.false_eq_true, ite_false, ite_true]
      ring
    have hw₂ : (∑ i, (markWeight (a i))^2) / L^3 = n₁/L^3 + rho^2*(n₂/L^3) := by
      rw [split_sum (fun b => markWeight b ^ 2)]
      simp only [markWeight, Bool.false_eq_true, ite_false, ite_true]
      ring
    rwa [hw, hw₂] at hp

end ConwaySloane.Paper285
end
end
