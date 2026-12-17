module

public import DimensionThree

/-!
# Continuity of the cost for finitely many labelled sites

The labels remain fixed when sites coincide. This gives a continuous
normalization even at a collision. Discarding repeated sites can only
decrease the normalized cost.
-/

@[expose] public section
noncomputable section

open MeasureTheory

namespace ConwaySloane.Three

variable {ι : Type} [Fintype ι] [Nonempty ι]

/-- The codebook obtained by forgetting the labels of its sites. -/
def labelled (u : ι → Point 3) : Codebook 3 :=
  ⟨Finset.univ.image u, Finset.univ_nonempty.image u⟩

/-- Per-coordinate mean squared error normalized by the number of labels. -/
def labelledQ (u : ι → Point 3) : ℝ :=
  (Fintype.card ι : ℝ) ^ (2 / (3 : ℝ)) * mse (labelled u)

/-- The minimum can be taken over the fixed finite label set. -/
theorem error_labelled (u : ι → Point 3) (x : Point 3) :
    error (labelled u) x = Finset.univ.inf' Finset.univ_nonempty (fun i => sqDist x (u i)) :=
  Finset.inf'_image (Finset.univ_nonempty.image u) (sqDist x)

/-- Joint continuity in the list of sites and the source point. -/
theorem continuous_error_labelled :
    Continuous (fun z : (ι → Point 3) × Point 3 => error (labelled z.1) z.2) := by
  simp_rw [error_labelled]
  refine Continuous.finset_inf'_apply (f := fun (i : ι) (z : (ι → Point 3) × Point 3) =>
    sqDist z.2 (z.1 i)) Finset.univ_nonempty ?_
  intro i _
  unfold sqDist
  apply continuous_finsetSum
  intro j _
  fun_prop

theorem continuous_mse_labelled :
    Continuous (fun u : ι → Point 3 => mse (labelled u)) := by
  have hc : IsCompact (cube 3) := isCompact_Icc
  exact (continuous_parametric_integral_of_continuous (μ := volume)
    (f := fun u : ι → Point 3 => error (labelled u)) continuous_error_labelled hc).div_const _

theorem continuous_labelledQ : Continuous (labelledQ (ι := ι)) :=
  continuous_const.mul continuous_mse_labelled

/-- A strict covering bound on the compact cube survives small perturbations
of all the labelled sites simultaneously. -/
theorem isOpen_fine :
    IsOpen {u : ι → Point 3 | ∀ x ∈ cube 3, error (labelled u) x < 1 / 4} := by
  rw [isOpen_iff_mem_nhds]
  intro u hu
  have hc : IsCompact (cube 3) := isCompact_Icc
  have ho : IsOpen {z : (ι → Point 3) × Point 3 | error (labelled z.1) z.2 < 1 / 4} :=
    isOpen_lt continuous_error_labelled continuous_const
  obtain ⟨U, V, hU, _, huU, hV, hUV⟩ := generalized_tube_lemma
    (isCompact_singleton (x := u)) hc ho (by
      rintro ⟨v, x⟩ ⟨hv, hx⟩
      change v = u at hv
      subst v
      exact hu x hx)
  exact Filter.mem_of_superset (hU.mem_nhds (huU rfl)) fun v hv x hx =>
    hUV (a := (v, x)) ⟨hv, hV hx⟩

theorem nsm_le_labelledQ (u : ι → Point 3) : nsm (labelled u) ≤ labelledQ u := by
  have hc : (labelled u).sites.card ≤ Fintype.card ι :=
    Finset.card_image_le.trans_eq Finset.card_univ
  unfold nsm labelledQ
  rw [Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hc) (by norm_num))
    (mse_nonneg _)

end ConwaySloane.Three
end
end
