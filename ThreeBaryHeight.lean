module

public import ThreeAltitude
public import ThreeShiftS

/-!
# Signed height in terms of barycentric coordinates

The barycentric coordinates come from the scaled simplex. Both normal
displacements acquire the same factor under scaling.
-/

@[expose] public section
noncomputable section

namespace ConwaySloane.Three.VF

variable {M : UnitMotif} {k : ℕ}

private theorem scaled_dot (L : ℝ) (x y u : Vec) :
    (∑ i, ((L • WithLp.ofLp x) i - (L • WithLp.ofLp y) i) * WithLp.ofLp u i) =
      L * inner ℝ (x - y) u := by
  rw [PiLp.inner_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Real.inner_apply]
  change (L * x i - L * y i) * u i = L * ((x i - y i) * u i)
  ring

/-- The signed distance of the new circumcenter to the old normal origin
equals the altitude times its signed barycentric weight. -/
theorem height_bary (F : VF M k) (v : F.Next) {L : ℝ} (hL : 0 < L) :
    F.height v = ((F.up v).simplex hL).l (point L v.val) * ‖F.footVec v‖ := by
  let u := (F.unitVec v).val
  have hv : point L v.val ∈ ((F.up v).simplex hL).B :=
    Finset.mem_image_of_mem _ (Finset.mem_insert_self _ _)
  have hu : ∀ p ∈ (F.simplex hL).B,
      ∑ i, (p i - (F.simplex hL).o i) * WithLp.ofLp u i = 0 := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    exact (scaled_dot L (M.vec q) F.o u).trans
      (by rw [(F.in_space_iff u).mp (F.unitVec v).property q hq, mul_zero])
  have he := ((F.up v).simplex hL).signed_height (F.simplex hL) hv
    (F.simplex_erase v hL).symm (WithLp.ofLp u) hu
  rw [simplex_o, simplex_o, scaled_dot] at he
  have hp : point L v.val = L • WithLp.ofLp (M.vec v.val) := rfl
  rw [hp, scaled_dot, ← hp, F.unit_altitude v] at he
  apply mul_left_cancel₀ hL.ne'
  rw [height, real_inner_comm, he, mul_left_comm]

end ConwaySloane.Three.VF
end
end
