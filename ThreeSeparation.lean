module

public import ThreeAltitude
public import ThreeDisintegration
public import ThreeDualSpace
public import ThreeNext
public import ThreeDual
public import ThreeIntrinsic

/-!
# Distinct supporting planes in the dual flat

A common point of two extended faces produces one more coface.
Its altitude direction annihilates one normal but pairs positively
with the other. Thus coincident supporting planes are impossible.
-/

@[expose] public section
noncomputable section

open MeasureTheory

namespace ConwaySloane.Three.VF

variable {M : UnitMotif} {k : ℕ}

theorem next_nonempty (F : VF M k) (hk : k < 3) : Nonempty F.Next := by
  obtain ⟨x, V, hsub, hc, hx⟩ := exists_four_incident F.good F.B F.nonempty F.meet
  have hn : ¬ V ⊆ F.B := by
    intro hs
    have := Finset.card_le_card hs
    rw [hc, F.card] at this
    omega
  obtain ⟨p,hp,hpn⟩ := Finset.not_subset.mp hn
  exact ⟨⟨p, hpn, x, fun q hq => (hx q).mp (Finset.insert_subset hp hsub hq)⟩⟩

theorem space_up (F : VF M k) (v : F.Next) : (F.up v).space ≤ F.space := by
  apply Submodule.orthogonal_le
  apply vectorSpan_mono
  rw [geom_range, geom_range]
  exact Set.image_mono (Finset.coe_subset.mpr (Finset.subset_insert _ _))

theorem distinct_normals (F : VF M k) (v w : F.Next) (hvw : v ≠ w)
    (hj : hits M (insert w.val (F.up v).B)) (a b : ℝ) (hb : b ≠ 0) :
    a • innerSL ℝ (F.unitVec v) ≠ b • innerSL ℝ (F.unitVec w) := by
  let T := F.up v
  have hw : w.val ∉ T.B := by
    intro hw
    rcases Finset.mem_insert.mp hw with he | he
    · exact hvw (Subtype.ext he.symm)
    · exact w.property.1 he
  let q : T.Next := ⟨w.val, hw, hj⟩
  let d := T.unitVec q
  let z : F.space := ⟨d.val, F.space_up v d.property⟩
  obtain ⟨p, hp⟩ := F.nonempty
  have hvan : ∀ t ∈ T.B, inner ℝ (M.vec t - T.o) d.val = 0 :=
    (T.in_space_iff _).mp d.property
  have hc : inner ℝ (T.o - F.o) z.val = 0 := by
    rw [show T.o - F.o = (M.vec p - F.o) - (M.vec p - T.o) by abel, inner_sub_left,
      (F.in_space_iff _).mp z.property _ hp,
      hvan p (Finset.mem_insert_of_mem hp), sub_zero]
  have hv : inner ℝ (F.unitVec v) z = 0 := by
    apply (mul_eq_zero.mp (show ‖F.footVec v‖ * inner ℝ (F.unitVec v) z = 0 from ?_)).resolve_left
      (F.footVec_pos v).ne'
    rw [← F.unit_eval, ← sub_add_sub_cancel (M.vec v.val) T.o F.o, inner_add_left,
      hvan _ (Finset.mem_insert_self _ _), hc, zero_add]
  have hw' : inner ℝ (F.unitVec w) z ≠ 0 := by
    intro hz
    have hx := F.unit_eval w z
    rw [hz, mul_zero, ← sub_add_sub_cancel (M.vec w.val) T.o F.o, inner_add_left,
      hc, add_zero] at hx
    exact (T.footVec_pos q).ne' ((T.unit_altitude q).symm.trans hx)
  intro he
  have hh : a * inner ℝ (F.unitVec v) z = b * inner ℝ (F.unitVec w) z :=
    DFunLike.congr_fun he z
  rw [hv, mul_zero] at hh
  exact mul_ne_zero hb hw' hh.symm

/-- The nonzero supporting levels have distinct normalized functionals. -/
theorem dual_polytope (F : VF M k) : PolytopeData F.unitVec F.height := by
  have hsub := F.dual_subset_range
  constructor
  · rw [dual_region]
    exact F.isometry_shift.isClosedEmbedding.isCompact_preimage F.dual_compact
  · rw [dual_region]
    obtain ⟨x,hx⟩ := F.dual_nonempty
    obtain ⟨z,rfl⟩ := hsub hx
    exact ⟨z,hx⟩
  · exact F.unit_norm
  · intro v w hvw hv hw he
    obtain ⟨x,hx⟩ := (F.up v).dual_nonempty
    have him := hx
    rw [← F.dual_plane v] at him
    obtain ⟨z,⟨hz,heq⟩,rfl⟩ := him
    have hz' : innerSL ℝ (F.unitVec w) z = F.height w := by
      have hh : (F.height v)⁻¹ * innerSL ℝ (F.unitVec v) z =
          (F.height w)⁻¹ * innerSL ℝ (F.unitVec w) z := DFunLike.congr_fun he z
      rw [heq, inv_mul_cancel₀ hv] at hh
      exact (mul_left_cancel₀ (inv_ne_zero hw) (hh.symm.trans (inv_mul_cancel₀ hw).symm))
    have hw' : F.o + z.val ∈ (F.up w).dual := by
      rw [← F.dual_plane w]
      exact ⟨z,⟨hz,hz'⟩,rfl⟩
    refine F.distinct_normals v w hvw ?_ _ _ (inv_ne_zero hw) he
    refine ⟨(F.o + z.val).ofLp, fun p hp => ?_⟩
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact hw' _ (Finset.mem_insert_self _ _)
    · exact hx p hp

end ConwaySloane.Three.VF
end
end
