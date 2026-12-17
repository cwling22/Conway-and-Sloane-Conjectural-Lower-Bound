module

public import DimensionThree

/-!
# Reduction to finite codebooks with uniformly small covering radius

A sufficiently fine grid of copies has squared distance strictly below 1/4
throughout the unit cube. The normalization by the number of sites exactly
offsets the quadratic scaling of the distortion, and duplicate sites can
only improve this bound.
-/

@[expose] public section
noncomputable section

namespace ConwaySloane.Three

/-- Replication cannot increase the normalized second moment. -/
theorem nsm_grid_le (C : Codebook 3) {k : ℕ} (hk : 0 < k) :
    nsm (Grid.copies hk C) ≤ nsm C := by
  have hs : ((Grid.copies hk C).sites.card : ℝ) ^ (2 / (3 : ℝ)) ≤
      (k : ℝ) ^ 2 * (C.sites.card : ℝ) ^ (2 / (3 : ℝ)) := by
    refine (Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr (Grid.copies_card hk C))
      (by norm_num : (0 : ℝ) ≤ 2 / 3)).trans ?_
    rw [Nat.cast_mul, Nat.cast_pow, Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast_mul (by positivity),
      show ((3 : ℕ) : ℝ) * (2 / 3) = 2 by norm_num, Real.rpow_two]
  simp only [nsm, Nat.cast_ofNat]
  refine (mul_le_mul_of_nonneg_right hs (mse_nonneg _)).trans ?_
  rw [mul_comm ((k : ℝ) ^ 2), mul_assoc]
  exact mul_le_mul_of_nonneg_left (Grid.mse_copies hk C) (by positivity)

/-- Each point can use the copy assigned to its subcube. This avoids
counting overlaps of the closed subcubes at boundary points. -/
theorem exists_fine_codebook (C : Codebook 3) :
    ∃ D : Codebook 3, nsm D ≤ nsm C ∧ ∀ x ∈ cube 3, error D x < 1 / 4 := by
  have hc : IsCompact (cube 3) := isCompact_Icc
  have hne : (cube 3).Nonempty :=
    ⟨0, le_rfl, fun _ => zero_le_one⟩
  obtain ⟨z, _, hz⟩ := hc.exists_isMaxOn hne (continuous_error C).continuousOn
  obtain ⟨k, hk⟩ := exists_nat_gt (4 * error C z + 1)
  have hk0 : 0 < k := Nat.cast_pos (α := ℝ) |>.mp (by linarith [error_nonneg C z])
  have hk2 : error C z < (k : ℝ) ^ 2 * (1 / 4) := by
    nlinarith [sq_nonneg ((k : ℝ) - 1), error_nonneg C z]
  refine ⟨Grid.copies hk0 C, nsm_grid_le C hk0, ?_⟩
  intro x hx
  obtain ⟨i, hi⟩ := Grid.cover hk0 x hx
  obtain ⟨y, hy, he⟩ := Finset.exists_mem_eq_inf' C.nonempty
    (sqDist ((k : ℝ) • x - Grid.offset i))
  refine (error_le _ x (Grid.place_mem hk0 C i hy)).trans_lt ?_
  apply lt_of_mul_lt_mul_left _ (sq_nonneg (k : ℝ))
  rw [Grid.sqDist_place hk0, ← he]
  exact (hz hi).trans_lt hk2

end ConwaySloane.Three

end
end
