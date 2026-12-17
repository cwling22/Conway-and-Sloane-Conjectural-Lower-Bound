module

public import ThreeCircum

/-!
# Translating the Euclidean data of periodic faces

The enumeration of a face need not be preserved by translation. The
translated simplex agrees with the new enumeration up to a permutation.
Translation of the dual faces preserves their Hausdorff measures, so all
integrals of radial tests agree, including for faces of dimension zero.
-/

@[expose] public section
noncomputable section

open MeasureTheory

namespace ConwaySloane.Three.VF

variable {M : UnitMotif} {k : ℕ} {F G : VF M k}

theorem vec_shiftSite (a : Shift) (p : M.Index) :
    M.vec (shiftSite a p) = M.vec p + eu (fun j => (a j : ℝ)) := by
  apply PiLp.ext
  intro j
  simp [UnitMotif.vec, eu, shiftSite, UnitMotif.site, add_assoc]

private theorem geom_shift (a : Shift) (h : G.B = F.B.image (shiftSite a)) :
    let d := eu (fun j => (a j : ℝ))
    let t := (AffineIsometryEquiv.vaddConst ℝ d).toAffineIsometry
    ∃ e : Fin (k+1) ≃ Fin (k+1), G.geom = (F.geom.map t.toAffineMap t.injective).reindex e := by
  let d := eu (fun j => (a j : ℝ))
  have he (i : Fin (k + 1)) : ∃ j, F.geom.points j + d = G.geom.points i := by
    have hi : G.geom.points i ∈ M.vec '' (G.B : Set M.Index) := by
      rw [← G.geom_range]
      exact Set.mem_range_self _
    obtain ⟨q, hq, hi⟩ := hi
    have hq' : q ∈ F.B.image (shiftSite a) := h ▸ (show q ∈ G.B from hq)
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq'
    have hm : M.vec p ∈ Set.range F.geom.points := by
      rw [F.geom_range]
      exact Set.mem_image_of_mem _ hp
    obtain ⟨j, hj⟩ := hm
    exact ⟨j, by rw [hj, ← hi]; exact (vec_shiftSite a p).symm⟩
  choose σ hσ using he
  have hinj : Function.Injective σ := by
    intro i j hij
    apply G.geom.independent.injective
    rw [← hσ i, ← hσ j, hij]
  refine ⟨(Equiv.ofBijective σ ⟨hinj, Finite.surjective_of_injective hinj⟩).symm,
    Affine.Simplex.ext fun i => ?_⟩
  exact (hσ i).symm

theorem o_shift (a : Shift) (h : G.B = F.B.image (shiftSite a)) :
    G.o = F.o + eu (fun j => (a j : ℝ)) := by
  obtain ⟨e, he⟩ := geom_shift a h
  rw [o, he, Affine.Simplex.circumcenter_reindex, Affine.Simplex.circumcenter_map]
  rfl

theorem Translates.vol_eq (h : Translates F G) : F.vol = G.vol := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨e, he⟩ := geom_shift a ha
  rw [vol, vol, he, Affine.Simplex.volume_reindex, Affine.Simplex.volume_map]

theorem Translates.rad_eq (h : Translates F G) : F.rad = G.rad := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨e, he⟩ := geom_shift a ha
  rw [rad, rad, he, Affine.Simplex.circumradius_reindex, Affine.Simplex.circumradius_map]

private theorem cell_shiftSite_iff (a : Shift) (p : M.Index) (x : Vec) :
    WithLp.ofLp (x + eu (fun j => (a j : ℝ))) ∈ cell M (shiftSite a p) ↔
      WithLp.ofLp x ∈ cell M p := by
  rcases p with ⟨p, z⟩
  rw [shiftSite, cell_shift, cell_shift M p z x.ofLp]
  have he : (fun j => (x + eu (fun j => (a j : ℝ))).ofLp j - ((z + a) j : ℝ)) =
      (fun j => x.ofLp j - (z j : ℝ)) := by
    funext j
    simp [eu, add_sub_add_right_eq_sub]
  rw [he]

/-- Pulling a translated dual cell back by the integer translation
recovers the original dual cell. -/
theorem dual_preimage_shift (a : Shift) (h : G.B = F.B.image (shiftSite a)) :
    (fun x => x + eu (fun j => (a j : ℝ))) ⁻¹' G.dual = F.dual := by
  ext x
  simp only [Set.mem_preimage, dual, Set.mem_ofPred, h, Finset.forall_mem_image,
    cell_shiftSite_iff]

/-- The translation preserves the restricted Hausdorff measures. -/
theorem weight_shift (a : Shift) (h : G.B = F.B.image (shiftSite a)) :
    MeasurePreserving (fun x => x + eu (fun j => (a j : ℝ))) F.weight G.weight := by
  let e := IsometryEquiv.addRight (eu (fun j => (a j : ℝ)))
  have ht := (e.measurePreserving_euclideanHausdorffMeasure (3 - k)).restrict_preimage_emb
    e.toHomeomorph.measurableEmbedding G.dual
  have he : e ⁻¹' G.dual = F.dual := dual_preimage_shift a h
  rw [he] at ht
  exact ht

theorem Translates.integral_eq (h : Translates F G) (f : ℝ → ℝ) :
    (∫ x, f (F.rad + ‖x - F.o‖ ^ 2) ∂F.weight) =
      ∫ x, f (G.rad + ‖x - G.o‖ ^ 2) ∂G.weight := by
  have hr := h.rad_eq
  obtain ⟨a, ha⟩ := h
  have ht := (weight_shift a ha).integral_comp
    (MeasurableEquiv.addRight (eu (fun j => (a j : ℝ)))).measurableEmbedding
    (fun x => f (G.rad + ‖x - G.o‖ ^ 2))
  refine Eq.trans ?_ ht
  simp only [hr, o_shift a ha, add_sub_add_right_eq_sub]

end ConwaySloane.Three.VF
end
end
