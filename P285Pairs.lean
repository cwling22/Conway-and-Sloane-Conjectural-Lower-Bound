module

public import P285Poisson

/-!
# Weighted comparison for distinct periodic points

Only a point paired with its own untranslated copy is omitted. For equal
motif indices the comparison still covers every nonzero displacement.
-/

@[expose] public section
noncomputable section

namespace ConwaySloane.Paper285

theorem weighted_offdiag {ι : Type} [Fintype ι] (x : ι → E) (w : ι → ℝ)
    {L : ℝ} (hL : 0 < L) {f F : E → ℝ} (hp : ShiftedPoisson L f F) (hn : ∀ ξ, 0 ≤ F ξ)
    (V : ι → ι → CubicIndex → ℝ) (hsum : ∀ i j, Summable (V i j))
    (hdiag : ∀ i, V i i 0 = 0)
    (hv : ∀ i j n, (i ≠ j ∨ n ≠ 0) →
      w i * w j * f (x i - x j + L • lattice n) ≤ V i j n) :
    F 0 * ((∑ i, w i) / L^3)^2 - f 0 * ((∑ i, (w i)^2) / L^3) ≤
      (1/L^3) * ∑ i, ∑ j, ∑' n, V i j n := by
  classical
  have pair (i j : ι) :
      w i * w j * (∑' n, f (x i - x j + L • lattice n)) ≤
      (∑' n, V i j n) + (if i = j then f 0 * (w i)^2 else 0) := by
    refine hasSum_le ?_ ((hp (x i - x j)).1.hasSum.mul_left (w i * w j))
      ((hsum i j).hasSum.add (hasSum_ite_eq (0 : CubicIndex) _))
    intro n
    by_cases hz : n = 0
    · subst n
      by_cases hij : i = j
      · subst j
        simp [hdiag, sq, mul_comm]
      · simpa [hij] using hv i j 0 (.inl hij)
    · simpa [hz] using hv i j n (.inr hz)
  rw [sub_le_iff_le_add]
  refine (weighted_poisson x w hL hp hn).trans ?_
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun j _ => pair i j
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    ← Finset.mul_sum] at h
  refine (mul_le_mul_of_nonneg_left h (show 0 ≤ 1/L^3 by positivity)).trans_eq ?_
  ring

end ConwaySloane.Paper285
end
end
