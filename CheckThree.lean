import ThreeDimensions

/-!
# An external statement of the dimension-three result

The statements below use only Lean and Mathlib types and operations. The
first states the bound for any measurable quantizer with a finite alphabet.
The second takes the limit over exactly m distinct reconstruction points.
-/

open Filter MeasureTheory
open scoped Real Topology

namespace CheckThree

theorem assignment (Y : Finset (Fin 3 → ℝ)) (hY : Y.Nonempty)
    (q : (Fin 3 → ℝ) → Fin 3 → ℝ) (hq : Measurable q)
    (hqY : ∀ᵐ x ∂volume.restrict (Set.Icc (0 : Fin 3 → ℝ) (fun _ => 1)), q x ∈ Y) :
    43 / 1440 * (24 * (3 * Real.arccos (1 / 3) - π) / π) ^ (2 / (3 : ℝ)) ≤
      (Y.card : ℝ) ^ (2 / (3 : ℝ)) *
        ((∫ x in Set.Icc (0 : Fin 3 → ℝ) (fun _ => 1), ∑ j, (x j - q x j)^2) / 3) := by
  rw [← ConwaySloane.lowerBound_three_closed]
  exact ConwaySloane.three_dimensional_assignment ⟨Y,hY⟩ q hq hqY

open ConwaySloane in
theorem highRate :
    ∃ G₃ : ℝ,
      Tendsto (fun m : ℕ =>
        (m : ℝ) ^ (2 / (3 : ℝ)) *
          ⨅ Y : {Y : Finset (Fin 3 → ℝ) // Y.Nonempty ∧ Y.card = m},
            (∫ x in Set.Icc (0 : Fin 3 → ℝ) (fun _ => 1),
              Y.val.inf' Y.property.1 (fun y => ∑ j, (x j - y j)^2)) / 3)
        atTop (𝓝 G₃) ∧
      43 / 1440 * (24 * (3 * Real.arccos (1 / 3) - π) / π) ^ (2 / (3 : ℝ)) ≤ G₃ := by
  refine ⟨G 3, three_dimensional_limit.1.congr' ?_, three_dimensional_bound⟩
  filter_upwards [eventually_gt_atTop 0] with m hm
  rw [optimalMSE_eq_exact (by decide : 0 < 3) hm]
  let e : {Y : Finset (Fin 3 → ℝ) // Y.Nonempty ∧ Y.card = m} ≃
      {C : Codebook 3 // C.sites.card = m} :=
    ⟨fun Y => ⟨⟨Y.val, Y.property.1⟩,Y.property.2⟩,
      fun C => ⟨C.val.sites,C.val.nonempty,C.property⟩, fun _ => rfl, fun _ => rfl⟩
  have he : (⨅ Y, mse (e Y).val) = ⨅ C : {C : Codebook 3 // C.sites.card = m}, mse C.val :=
    congrArg sInf (e.surjective.range_comp (fun C => mse C.val))
  exact congrArg ((m : ℝ) ^ (2 / (3 : ℝ)) * ·) he.symm

#print axioms assignment
#print axioms highRate

end CheckThree
