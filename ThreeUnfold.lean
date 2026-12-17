module

public import ThreePartition

/-!
# Unfolding one period into the cells of its representatives

Intersect the periodic Voronoi cells with the half-open unit cube, then
translate the pieces of each representative back to its unshifted cell.
The absolute integral over the cube controls the resulting series, so no
sign or continuity assumption on the test function is needed.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter

namespace ConwaySloane.Three

private theorem unfold_cells_aux (M : UnitMotif) (g : ℝ → ℝ)
    (hi : IntegrableOn (fun x => g (periodicError M x)) (cube 3)) :
    (∀ p : ↥M.sites, IntegrableOn (fun x => g (sqDist x p.val)) (cell M (p,0))) ∧
    (∫ x in cube 3, g (periodicError M x)) =
      ∑ p : ↥M.sites, ∫ x in cell M (p,0), g (sqDist x p.val) := by
  let tile : Set (Point 3) := Set.univ.pi fun _ => Set.Ico (0 : ℝ) 1
  let part (q : M.Index) := cell M q ∩ tile
  have ht : MeasurableSet tile :=
    MeasurableSet.pi (Set.to_countable _) fun _ _ => measurableSet_Ico
  have hm (q : M.Index) : MeasurableSet (part q) := (measurableSet_cell M q).inter ht
  have hc : (⋃ q : M.Index, part q) =ᵐ[volume] cube 3 := by
    have hu : (⋃ q : M.Index, part q) = tile := by
      refine Set.Subset.antisymm (Set.iUnion_subset fun _ => Set.inter_subset_right) ?_
      intro x hx
      obtain ⟨q, hq⟩ := periodicError_attained M x
      exact Set.mem_iUnion.mpr ⟨q, hq.symm, hx⟩
    rw [hu, volume_pi]
    exact Measure.univ_pi_Ico_ae_eq_Icc (f := (0 : Point 3)) (g := fun _ => 1)
  have hd : Pairwise (Function.onFun (AEDisjoint volume) part) := by
    intro q r hqr
    apply measure_mono_null _ (ae_iff.mp (ae_unique_cell M))
    rintro x ⟨hx, hx'⟩ h
    exact hqr (h.unique hx.1 hx'.1)
  have hfull := hi.congr_set_ae hc
  have hs := hasSum_integral_iUnion_ae (fun q => (hm q).nullMeasurableSet) hd hfull
  have hsn := hasSum_integral_iUnion_ae (fun q => (hm q).nullMeasurableSet) hd
    (Integrable.norm hfull)
  let shift (z : Fin 3 → ℤ) : Point 3 := fun j => (z j : ℝ)
  let piece (p : ↥M.sites) (z : Fin 3 → ℤ) :=
    (fun x => x + shift z) ⁻¹' part (p,z)
  have hpiece (p : ↥M.sites) (z : Fin 3 → ℤ) : MeasurableSet (piece p z) :=
    (hm _).preimage (measurable_id.add measurable_const)
  have hmem (p : ↥M.sites) (z : Fin 3 → ℤ) (x : Point 3) :
      x ∈ piece p z ↔ x ∈ cell M (p,0) ∧ x + shift z ∈ tile := by
    change x + shift z ∈ cell M (p,z) ∧ _ ↔ _
    rw [cell_shift]
    have h : (fun j => (x + shift z) j - (z j : ℝ)) = x := by
      ext j
      simp [shift]
    rw [h]
  have hcover (p : ↥M.sites) : (⋃ z, piece p z) = cell M (p,0) := by
    ext x
    simp only [Set.mem_iUnion, hmem]
    refine ⟨fun ⟨_, hx, _⟩ => hx, fun hx => ⟨fun j => -⌊x j⌋, hx, ?_⟩⟩
    intro j _
    change x j + ((-⌊x j⌋ : ℤ) : ℝ) ∈ Set.Ico (0 : ℝ) 1
    rw [Int.cast_neg, ← sub_eq_add_neg]
    exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  have hdisj (p : ↥M.sites) : Pairwise (Function.onFun Disjoint (piece p)) := by
    intro z w hzw
    refine Set.disjoint_left.mpr fun x hz hw => hzw ?_
    funext j
    have hz' : ⌊x j + (z j : ℝ)⌋ = 0 := Int.floor_eq_zero_iff.mpr (hz.2 j (Set.mem_univ _))
    have hw' : ⌊x j + (w j : ℝ)⌋ = 0 := Int.floor_eq_zero_iff.mpr (hw.2 j (Set.mem_univ _))
    rw [Int.floor_add_intCast] at hz' hw'
    exact add_left_cancel (hz'.trans hw'.symm)
  have herr (p : ↥M.sites) (z : Fin 3 → ℤ) {x : Point 3} (hx : x ∈ piece p z) :
      periodicError M (x + shift z) = sqDist x p.val := by
    have he : sqDist (x + shift z) (M.site (p,z)) = periodicError M (x + shift z) := hx.1
    rw [← he]
    simp [sqDist, UnitMotif.site, shift]
  have htrans (f : ℝ → ℝ) (p : ↥M.sites) (z : Fin 3 → ℤ) :
      (∫ x in part (p,z), f (periodicError M x)) =
      ∫ x in piece p z, f (sqDist x p.val) := by
    rw [← (measurePreserving_add_right volume (shift z)).setIntegral_preimage_emb
      (MeasurableEquiv.addRight _).measurableEmbedding (fun x => f (periodicError M x))]
    exact setIntegral_congr_fun (hpiece p z) fun _ hx => congrArg f (herr p z hx)
  have hrep (p : ↥M.sites) : IntegrableOn (fun x => g (sqDist x p.val)) (⋃ z, piece p z) := by
    refine integrableOn_iUnion_of_summable_integral_norm ?_ ?_
    · intro z
      have hh := ((measurePreserving_add_right volume (shift z)).integrableOn_comp_preimage
        (MeasurableEquiv.addRight _).measurableEmbedding).mpr
          (hfull.mono_set (Set.subset_iUnion part (p,z)))
      exact hh.congr_fun (fun _ hx => congrArg g (herr p z hx)) (hpiece p z)
    · exact (hsn.summable.prod_factor p).congr (htrans (fun r => ‖g r‖) p)
  constructor
  · intro p
    rw [← hcover p]
    exact hrep p
  · rw [← setIntegral_congr_set hc, ← hs.tsum_eq, hs.summable.tsum_prod, tsum_fintype]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← hcover p, integral_iUnion (hpiece p) (hdisj p) (hrep p)]
    exact tsum_congr (htrans g p)

/-- Integrability on a period implies integrability on each representative cell. -/
theorem integrableOn_cell (M : UnitMotif) (g : ℝ → ℝ)
    (hi : IntegrableOn (fun x => g (periodicError M x)) (cube 3)) (p : ↥M.sites) :
    IntegrableOn (fun x => g (sqDist x p.val)) (cell M (p,0)) :=
  (unfold_cells_aux M g hi).1 p

/-- An integral of the periodic error over a unit cube equals the sum of
the corresponding radial integrals over unshifted representative cells. -/
theorem unfold_cells (M : UnitMotif) (g : ℝ → ℝ)
    (hi : IntegrableOn (fun x => g (periodicError M x)) (cube 3)) :
    (∫ x in cube 3, g (periodicError M x)) =
      ∑ p : ↥M.sites, ∫ x in cell M (p,0), g (sqDist x p.val) :=
  (unfold_cells_aux M g hi).2

end ConwaySloane.Three
end
end
