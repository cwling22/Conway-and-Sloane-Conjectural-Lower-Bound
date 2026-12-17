module

public import DimensionThree

/-!
# Volume bound for passing to the unit period

Use the half-open cube for a disjoint decomposition. Integer translates
may overlap after they are brought into a single period, so the resulting
volume can decrease.
-/

@[expose] public section
noncomputable section

open MeasureTheory

namespace ConwaySloane.Three

/-- The portion of the union of all integer translates in a unit cube has
volume at most the volume of the original set. -/
theorem translated_union_le (s : Set (Point 3)) (hs : MeasurableSet s) :
    volume (cube 3 ∩ {x : Point 3 | ∃ z : Fin 3 → ℤ, (fun j => x j - (z j : ℝ)) ∈ s}) ≤
      volume s := by
  let tile : Set (Point 3) := Set.univ.pi fun _ => Set.Ico (0 : ℝ) 1
  have htile : MeasurableSet tile :=
    MeasurableSet.pi (Set.to_countable _) fun _ _ => measurableSet_Ico
  have hcube : tile =ᵐ[volume] cube 3 := by
    rw [volume_pi]
    exact Measure.univ_pi_Ico_ae_eq_Icc (f := (0 : Point 3)) (g := fun _ => 1)
  let shift (z : Fin 3 → ℤ) : Point 3 := fun j => (z j : ℝ)
  let piece (z : Fin 3 → ℤ) := s ∩ (fun x => x + shift z) ⁻¹' tile
  have hm (z) : MeasurableSet (piece z) :=
    hs.inter (htile.preimage (measurable_id.add measurable_const))
  have hd : Pairwise (Function.onFun Disjoint piece) := by
    intro z w hzw
    refine Set.disjoint_left.mpr fun x hz hw => hzw ?_
    funext j
    have hz' : ⌊x j + (z j : ℝ)⌋ = 0 := Int.floor_eq_zero_iff.mpr (hz.2 j (Set.mem_univ _))
    have hw' : ⌊x j + (w j : ℝ)⌋ = 0 := Int.floor_eq_zero_iff.mpr (hw.2 j (Set.mem_univ _))
    rw [Int.floor_add_intCast] at hz' hw'
    exact add_left_cancel (hz'.trans hw'.symm)
  let projected (z : Fin 3 → ℤ) := (fun x => x + -shift z) ⁻¹' piece z
  rw [← measure_congr (hcube.inter Filter.EventuallyEqSet.rfl)]
  refine le_trans (b := volume (⋃ z, projected z)) (measure_mono ?_) ?_
  · rintro x ⟨hx, z, hz⟩
    refine Set.mem_iUnion.mpr ⟨z, ?_⟩
    change x + -shift z ∈ s ∧ x + -shift z + shift z ∈ tile
    rw [← sub_eq_add_neg, sub_add_cancel]
    exact ⟨hz, hx⟩
  · calc
      _ ≤ ∑' z, volume (projected z) := measure_iUnion_le _
      _ = ∑' z, volume (piece z) := tsum_congr fun z =>
        measure_preimage_add_right volume (-shift z) (piece z)
      _ = volume (⋃ z, piece z) := (measure_iUnion hd hm).symm
      _ ≤ volume s := measure_mono (Set.iUnion_subset fun _ => Set.inter_subset_left)

end ConwaySloane.Three
end
end
