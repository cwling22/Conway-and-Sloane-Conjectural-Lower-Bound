module

public import ThreeEmpty
public import ThreeGrid

/-!
# Reduction to periodic configurations without five sites on an empty sphere

Tiling first makes the covering radius small without increasing normalized
error. The strict radius bound and every strict upper bound on the labelled
cost persist on a neighborhood. In this neighborhood one can choose a
generic configuration and then identify coincident classes modulo ℤ³.
-/

@[expose] public section
noncomputable section

namespace ConwaySloane.Three

/-- A codebook gives a labelling with exactly its own cost. -/
theorem labelled_sites (C : Codebook 3) [Nonempty ↥C.sites] :
    labelled (fun p : ↥C.sites => p.val) = C := by
  have he : Finset.univ.image (fun p : ↥C.sites => p.val) = C.sites := by
    ext x
    simp
  exact (by cases C; unfold labelled; congr 1)

theorem labelledQ_sites (C : Codebook 3) [Nonempty ↥C.sites] :
    labelledQ (fun p : ↥C.sites => p.val) = nsm C := by
  rw [labelledQ, labelled_sites, Fintype.card_coe]
  simp only [nsm, Nat.cast_ofNat]

/-- Every strict violation of a lower bound would give a periodic
violation with no empty five-point sphere. -/
theorem periodic_below {b : ℝ} (C : Codebook 3) (hc : 3 * nsm C < b) :
    ∃ M : UnitMotif, Simplicial M ∧ periodicQ M < b := by
  obtain ⟨D, hD, hf⟩ := exists_fine_codebook C
  have : Nonempty ↥D.sites := D.nonempty.to_subtype
  let U := {u : ↥D.sites → Point 3 | ∀ x ∈ cube 3, error (labelled u) x < 1 / 4}
  let V := {u : ↥D.sites → Point 3 | 3 * labelledQ u < b}
  have hu : IsOpen U := isOpen_fine
  have hv : IsOpen V := isOpen_lt (continuous_const.mul continuous_labelledQ) continuous_const
  have hn : (U ∩ V).Nonempty := by
    refine ⟨fun p => p.val, ?_, ?_⟩
    · simpa only [U, Set.mem_ofPred, labelled_sites] using hf
    · simp only [V, Set.mem_ofPred, labelledQ_sites]
      linarith
  obtain ⟨u, ⟨hu', hv'⟩, hg⟩ := dense_iff_inter_open.mp
    (dense_generic ↥D.sites) (U ∩ V) (hu.inter hv) hn
  refine ⟨periodize (labelled u), simplicial_of_generic hg hu', ?_⟩
  exact ((periodicQ_periodize_le (labelled u)).trans
    (mul_le_mul_of_nonneg_left (nsm_le_labelledQ u) (by norm_num))).trans_lt hv'

theorem G_bound_of_simplicial {b : ℝ}
    (h : ∀ M : UnitMotif, Simplicial M → b ≤ periodicQ M) :
    b ≤ 3 * G 3 := by
  apply (div_le_iff₀' (by norm_num : (0 : ℝ) < 3)).mp
  apply (le_G_iff _).mpr
  intro C
  apply (div_le_iff₀' (by norm_num : (0 : ℝ) < 3)).mpr
  by_contra! hC
  obtain ⟨M, hs, hM⟩ := periodic_below C hC
  exact (h M hs).not_gt hM

end ConwaySloane.Three
end
end
