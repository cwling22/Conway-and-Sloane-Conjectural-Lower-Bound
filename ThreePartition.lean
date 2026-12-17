module

public import ThreeCells
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Periodic Voronoi cells partition space up to null sets

Each tie set lies in a proper affine subspace. The countable set of
integer translates thus gives almost everywhere uniqueness on all of ℝ³.
-/

@[expose] public section
noncomputable section

open MeasureTheory

namespace ConwaySloane.Three

/-- The locus of points equidistant from two distinct sites is null. -/
theorem volume_bisector {a b : Point 3} (hab : a ≠ b) :
    volume {x : Point 3 | sqDist x a = sqDist x b} = 0 := by
  let A : AffineSubspace ℝ (Point 3) := {
    carrier := {x | sqDist x a = sqDist x b}
    smul_vsub_vadd_mem' := by
      intro c x y z hx hy hz
      simp only [Set.mem_ofPred_eq, vsub_eq_sub, vadd_eq_add] at hx hy hz ⊢
      apply sub_eq_zero.mp
      calc
        _ = c * ((sqDist x a - sqDist x b) - (sqDist y a - sqDist y b)) +
            (sqDist z a - sqDist z b) := by
          simp only [sqDist, ← Finset.sum_sub_distrib, Finset.mul_sum,
            ← Finset.sum_add_distrib, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
          apply Finset.sum_congr rfl
          intro j _
          ring
        _ = 0 := by rw [hx, hy, hz]; ring }
  refine Measure.addHaar_affineSubspace volume A ?_
  intro hA
  have ha : a ∈ A := by rw [hA]; exact Set.mem_univ _
  have h : sqDist a b = 0 := Eq.trans (show sqDist a a = sqDist a b from ha).symm
    (by simp [sqDist])
  apply hab
  funext j
  have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp
    (show ∑ k, (a k - b k) ^ 2 = 0 from h) j (Finset.mem_univ _)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hj)

/-- Two distinct Voronoi cells have null intersection. -/
theorem volume_cell_inter {M : UnitMotif} {p q : M.Index} (hpq : p ≠ q) :
    volume (cell M p ∩ cell M q) = 0 := by
  refine measure_mono_null ?_ (volume_bisector (M.site_injective.ne hpq))
  rintro x ⟨hp, hq⟩
  exact Eq.trans hp (Eq.symm hq)

theorem measurableSet_cell (M : UnitMotif) (p : M.Index) : MeasurableSet (cell M p) := by
  have hc : Continuous (fun x => sqDist x (M.site p)) :=
    continuous_finsetSum _ fun j _ => ((continuous_apply j).sub continuous_const).pow 2
  exact measurableSet_eq_fun hc.measurable (measurable_periodicError M)

/-- Almost every point is in exactly one of the closed Voronoi cells. -/
theorem ae_unique_cell (M : UnitMotif) :
    ∀ᵐ x ∂volume, ∃! p : M.Index, x ∈ cell M p := by
  have hall : ∀ᵐ x ∂volume, ∀ p q : M.Index,
      sqDist x (M.site p) = sqDist x (M.site q) → p = q := by
    refine ae_all_iff.mpr fun p => ae_all_iff.mpr fun q => ?_
    by_cases h : p = q
    · exact Filter.Eventually.of_forall fun _ _ => h
    · rw [ae_iff]
      simpa only [h, imp_false, not_not] using volume_bisector (M.site_injective.ne h)
  filter_upwards [hall] with x hx
  obtain ⟨p, hp⟩ := periodicError_attained M x
  refine ⟨p, hp.symm, fun q hq => hx q p ?_⟩
  exact Eq.trans hq hp

/-- Integer translation preserves the nearest-site error. -/
theorem periodicError_shift (M : UnitMotif) (z : Fin 3 → ℤ) (x : Point 3) :
    periodicError M (fun j => x j - (z j : ℝ)) = periodicError M x := by
  apply le_antisymm
  · obtain ⟨p, hp⟩ := periodicError_attained M x
    refine (periodicError_le M _ (p.1, p.2 - z)).trans_eq (Eq.trans ?_ hp.symm)
    apply Finset.sum_congr rfl
    intro j _
    simp only [UnitMotif.site, Pi.sub_apply, Int.cast_sub]
    ring
  · obtain ⟨p, hp⟩ := periodicError_attained M (fun j => x j - (z j : ℝ))
    refine (periodicError_le M _ (p.1, p.2 + z)).trans_eq (Eq.trans ?_ hp.symm)
    apply Finset.sum_congr rfl
    intro j _
    simp only [UnitMotif.site, Pi.add_apply, Int.cast_add]
    ring

/-- Translate a cell back to the cell of its motif representative. -/
theorem cell_shift (M : UnitMotif) (p : ↥M.sites) (z : Fin 3 → ℤ) (x : Point 3) :
    x ∈ cell M (p,z) ↔ (fun j => x j - (z j : ℝ)) ∈ cell M (p,0) := by
  simp only [cell, Set.mem_ofPred_eq, periodicError_shift]
  suffices h : sqDist x (M.site (p,z)) =
      sqDist (fun j => x j - (z j : ℝ)) (M.site (p,0)) by rw [h]
  apply Finset.sum_congr rfl
  intro j _
  simp only [UnitMotif.site, Pi.zero_apply, Int.cast_zero]
  ring

end ConwaySloane.Three
end
end
