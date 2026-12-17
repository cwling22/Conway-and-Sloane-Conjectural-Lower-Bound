module

public import ThreeTranslate
public import ThreeAltitude
public import ThreeShiftS
public import ThreeDualSpace
import ThreeOrbits

/-!
# Signed height relative to a simplex altitude

For a flag consisting of a simplex and a codimension-one face, the ratio
of signed circumcenter displacement to altitude is determined by the two
sets of sites. In particular it survives simultaneous translation.
-/

@[expose] public section
noncomputable section

namespace ConwaySloane.Three.VF

variable {M : UnitMotif} {k : ℕ}

def ratio (F : VF M k) (T : VF M (k+1)) : ℝ :=
  (∑ p ∈ T.B, (‖M.vec p - F.o‖^2 - F.rad)) / (2 * ((((k:ℝ)+1) * T.vol / F.vol)^2))

/-- The extra site's excess squared distance from the old center
is twice the product of the altitude and the signed height. -/
private theorem excess_sq (F : VF M k) (v : F.Next) :
    ‖M.vec v.val - F.o‖^2 - F.rad = 2 * ‖F.footVec v‖ * F.height v := by
  have he (p : M.Index) (hp : p ∈ F.B) : ‖M.vec p - (F.up v).o‖^2 = (F.up v).rad :=
    (F.up v).dist_sq (Finset.mem_insert_of_mem hp)
  have hz := F.equidistant_in_space he
  have hu : inner ℝ (M.vec v.val - F.o) ((F.up v).o - F.o) =
      ‖F.footVec v‖ * F.height v := F.unit_eval v ⟨_, hz⟩
  obtain ⟨p, hp⟩ := F.nonempty
  have hv := (F.up v).dist_sq (p := v.val) (Finset.mem_insert_self _ _)
  have he' := he p hp
  rw [← sub_sub_sub_cancel_right _ _ F.o, norm_sub_sq_real, hu] at hv
  rw [← sub_sub_sub_cancel_right _ _ F.o, norm_sub_sq_real, F.dist_sq hp,
    (F.in_space_iff _).mp hz p hp] at he'
  linarith only [hv, he']

theorem ratio_up (F : VF M k) (v : F.Next) :
    F.ratio (F.up v) * ‖F.footVec v‖ = F.height v := by
  have hb : (F.up v).B = insert v.val F.B := rfl
  have hz : (∑ p ∈ F.B, (‖M.vec p - F.o‖^2 - F.rad)) = 0 :=
    Finset.sum_eq_zero fun _ hp => sub_eq_zero.mpr (F.dist_sq hp)
  have hf : 0 < F.vol := F.geom.volume_pos
  have hv := F.footVec_pos v
  rw [ratio, hb, Finset.sum_insert v.property.1, hz, add_zero, excess_sq,
    ← F.volume_up v, mul_div_cancel_left₀ _ hf.ne']
  field_simp

theorem ratio_shift {F F' : VF M k} {T T' : VF M (k+1)} (a : Shift)
    (hf : F'.B = F.B.image (shiftSite a)) (ht : T'.B = T.B.image (shiftSite a)) :
    F.ratio T = F'.ratio T' := by
  have hF : Translates F F' := ⟨a, hf⟩
  have hT : Translates T T' := ⟨a, ht⟩
  rw [ratio, ratio, hF.vol_eq, hT.vol_eq, hF.rad_eq, ht,
    Finset.sum_image (shiftSite_inj a).injOn, o_shift a hf]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [vec_shiftSite, add_sub_add_right_eq_sub]

end ConwaySloane.Three.VF
end
end
