module

public import ThreeShiftS
public import ThreeAverage
public import ThreeRays

/-!
# Opposite faces and their radii

For a simplex of dimension at least two, each opposite face has
positive squared circumradius. The signed sum over scaled sites can
therefore be indexed by the corresponding omitted vertices.
-/

@[expose] public section
noncomputable section

namespace ConwaySloane.Three.VF

variable {M : UnitMotif} {k : ℕ}

/-- Reinserting the omitted vertex recovers the original face. -/
theorem down_up (T : VF M (k+1)) (v : ↥T.B) :
    ∃ w : (T.down v).Next, w.val = v.val ∧ (T.down v).up w = T := by
  have he : insert v.val (T.down v).B = T.B := Finset.insert_erase v.property
  have hm : hits M (insert v.val (T.down v).B) := he.symm ▸ T.meet
  exact ⟨⟨v.val, Finset.notMem_erase _ _, hm⟩, rfl, VF.ext he⟩

/-- Deletion commutes with the passage to the scaled simplex. -/
theorem erase_eq_down (T : VF M (k+1)) (v : ↥T.B) {L : ℝ} (hL : 0 < L) :
    (T.simplex hL).B.erase (point L v.val) = ((T.down v).simplex hL).B := by
  obtain ⟨w, hw, he⟩ := T.down_up v
  have h := (T.down v).simplex_erase w hL
  rw [hw, he] at h
  exact h

/-- Assign the radius of the opposite face to each scaled site. -/
def omittedRad (T : VF M (k+1)) (L : ℝ) : Point 3 → ℝ :=
  Function.extend (fun v : ↥T.B => point L v.val) (fun v => L^2 * (T.down v).rad) 0

theorem omittedRad_apply (T : VF M (k+1)) (v : ↥T.B) {L : ℝ} (hL : 0 < L) :
    T.omittedRad L (point L v.val) = L^2 * (T.down v).rad := by
  have hi : Function.Injective (fun w : ↥T.B => point L w.val) :=
    (point_inj hL).comp Subtype.coe_injective
  exact hi.extend_apply (fun w => L^2 * (T.down w).rad) 0 v

/-- The opposite faces of a triangle or tetrahedron satisfy the
radius conditions required by the signed cone formula. -/
def opposite (T : VF M (k+1+1)) {L : ℝ} (hL : 0 < L) :
    Opposite (T.simplex hL) where
  r := T.omittedRad L
  pos := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    rw [T.omittedRad_apply ⟨p, hp⟩ hL]
    exact mul_pos (pow_pos hL _) (T.down ⟨p, hp⟩).rad_pos
  le := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    let v : ↥T.B := ⟨p, hp⟩
    rw [T.omittedRad_apply v hL, ← simplex_r _ hL]
    apply Simplex.radius_le
    rw [← T.erase_eq_down v hL]
    exact Finset.erase_subset _ _

/-- Express the signed cone sum as a sum over the actual vertices. -/
theorem opposite_sum (T : VF M (k+1+1)) {L : ℝ} (hL : 0 < L)
    (d : ℕ) (g : ℝ → ℝ → ℝ → ℝ) (y : ℝ) :
    (T.opposite hL).sum d g y =
      ∑ v : ↥T.B, (T.simplex hL).l (point L v.val) *
        coneAvg d (g ((T.down v).sVal hL) (L^2 * (T.down v).rad))
          (L^2 * (T.down v).rad) y := by
  rw [Opposite.sum, simplex_B, Finset.sum_image (point_inj hL).injOn,
    ← Finset.sum_coe_sort]
  refine Finset.sum_congr rfl fun v _ => ?_
  have he := T.erase_eq_down v hL
  rw [simplex_B T] at he
  simp only [opposite, he, T.omittedRad_apply v hL, sVal]

end ConwaySloane.Three.VF
end
end
