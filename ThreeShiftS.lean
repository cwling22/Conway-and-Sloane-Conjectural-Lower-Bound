module

public import ThreeLift

/-!
# Translation and deletion in the scaled simplex

Translation preserves the edge lengths that determine the statistic s.
Deleting the newly adjoined site recovers the original scaled face.
-/

@[expose] public section
noncomputable section

namespace ConwaySloane.Three.VF

variable {M : UnitMotif} {k : ℕ}

theorem Translates.faceS_eq {F G : VF M k} (h : Translates F G)
    {L : ℝ} (hL : 0 < L) :
    faceS (F.simplex hL).B = faceS (G.simplex hL).B := by
  obtain ⟨a, ha⟩ := h
  have hp : Function.Injective (point (M := M) L) := point_inj hL
  have hs : Function.Injective (shiftSite (M := M) a) := by
    rintro ⟨p, x⟩ ⟨q, y⟩ he
    simpa [shiftSite] using he
  rw [faceS, faceS, (F.simplex hL).card, (G.simplex hL).card]
  congr 1
  rw [edgeEnergy, edgeEnergy, simplex_B, simplex_B, ha, Finset.image_image]
  congr 1
  rw [Finset.sum_image hp.injOn, Finset.sum_image (hp.comp hs).injOn]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_image hp.injOn, Finset.sum_image (hp.comp hs).injOn]
  refine Finset.sum_congr rfl fun q _ => ?_
  unfold sqDist
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Function.comp_apply, point, shiftSite, UnitMotif.site, Pi.smul_apply,
    Pi.add_apply, smul_eq_mul, Int.cast_add]
  ring

theorem simplex_erase (F : VF M k) (v : F.Next) {L : ℝ} (hL : 0 < L) :
    ((F.up v).simplex hL).B.erase (point L v.val) = (F.simplex hL).B := by
  have hv : point L v.val ∉ F.B.image (point L) := by
    intro h
    obtain ⟨p, hp, he⟩ := Finset.mem_image.mp h
    exact v.property.1 (point_inj hL he ▸ hp)
  rw [simplex_B, simplex_B, up, Finset.image_insert, Finset.erase_insert hv]

end ConwaySloane.Three.VF
end
end
