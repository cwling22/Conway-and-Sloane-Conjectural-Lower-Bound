module

public import ThreeNext

/-!
# Translation classes of periodic faces and their incidences

Choose the unique translate whose smallest shift in each coordinate is
zero. Each vertex of this translate then has shift in {0,1}³, so there
are only finitely many representatives. To count flags from the larger
face, translate both faces until that face is the chosen representative.
-/

@[expose] public section
noncomputable section

open Finset

namespace ConwaySloane.Three.VF

variable {M : UnitMotif} {k : ℕ}

theorem shiftSite_inj (a : Shift) : Function.Injective (shiftSite (M := M) a) := by
  rintro ⟨p, z⟩ ⟨q, w⟩ h
  simpa [shiftSite] using h

private theorem shiftSite_cancel (p : M.Index) (a : Shift) :
    shiftSite (-a) (shiftSite a p) = p := by simp [shiftSite]

theorem hits_move (B : Finset M.Index) (h : hits M B) (a : Shift) :
    hits M (B.image (shiftSite a)) := by
  obtain ⟨x, hx⟩ := h
  refine ⟨fun j => x j + (a j : ℝ), ?_⟩
  intro q hq
  obtain ⟨⟨p,z⟩,hp,rfl⟩ := mem_image.mp hq
  apply (cell_shift M p (z + a) _).mpr
  have he : (fun j => x j + (a j : ℝ) - ((z + a) j : ℝ)) =
      (fun j => x j - (z j : ℝ)) := by
    ext j
    simp
  rw [he]
  exact (cell_shift M p z _).mp (hx _ hp)

/-- Translate every vertex label by a common lattice shift. -/
def moved (F : VF M k) (a : Shift) : VF M k :=
  ⟨F.B.image (shiftSite a), (card_image_of_injective _ (shiftSite_inj a)).trans F.card,
    hits_move _ F.meet a, F.good⟩

private theorem moved_cancel (F : VF M k) (a : Shift) : (F.moved a).moved (-a) = F := by
  apply VF.ext
  simp only [moved, image_image, Function.comp_def, shiftSite_cancel, image_id']

/-- The lower corner of the coordinate box of the integer shifts. -/
def corner (F : VF M k) : Shift :=
  fun j => (F.B.image (fun p => p.2 j)).min' (F.nonempty.image _)

theorem corner_le (F : VF M k) {p : M.Index} (hp : p ∈ F.B) (j : Fin 3) :
    F.corner j ≤ p.2 j := min'_le _ _ (mem_image_of_mem (fun q => q.2 j) hp)

theorem corner_attained (F : VF M k) (j : Fin 3) :
    ∃ p ∈ F.B, p.2 j = F.corner j :=
  mem_image.mp (min'_mem _ (F.nonempty.image (fun p => p.2 j)))

theorem corner_moved (F : VF M k) (a : Shift) : (F.moved a).corner = F.corner + a := by
  funext j
  apply le_antisymm
  · obtain ⟨p,hp,hj⟩ := F.corner_attained j
    rw [Pi.add_apply, ← hj]
    exact (F.moved a).corner_le (mem_image_of_mem (shiftSite a) hp) j
  · obtain ⟨p,hp,hj⟩ := (F.moved a).corner_attained j
    rw [← hj]
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    exact add_le_add_left (F.corner_le hq j) _

/-- Canonical representatives of face orbits. -/
abbrev Rep (M : UnitMotif) (k : ℕ) := {F : VF M k // F.corner = 0}

def canon (F : VF M k) : Rep M k :=
  ⟨F.moved (-F.corner), by rw [corner_moved, add_neg_cancel]⟩

theorem translates_canon (F : VF M k) : Translates F F.canon.val := ⟨-F.corner, rfl⟩

theorem rep_unique {F G : Rep M k} (h : Translates F.val G.val) : F = G := by
  obtain ⟨a, ha⟩ := h
  have he : G.val = F.val.moved a := VF.ext ha
  have hz := G.property
  rw [he, corner_moved, F.property, zero_add] at hz
  subst a
  apply Subtype.ext
  apply VF.ext
  rw [ha]
  rw [show shiftSite (M := M) 0 = id from funext fun p => by simp [shiftSite], image_id]

def vertices (M : UnitMotif) : Finset M.Index := univ ×ˢ Icc 0 1

theorem rep_vertices (F : Rep M k) : F.val.B ⊆ vertices M := by
  intro q hq
  refine mem_product.mpr ⟨mem_univ _, mem_Icc.mpr ⟨fun j => ?_, fun j => ?_⟩⟩
  · simpa only [F.property] using F.val.corner_le hq j
  · obtain ⟨p,hp,hj⟩ := F.val.corner_attained j
    obtain ⟨x,hx⟩ := F.val.meet
    have hn := near_of_box_of_mem_cell (cell_coord_bound (hx p hp)) (hx q hq)
    simpa only [hj, F.property, Pi.zero_apply, zero_add, Pi.one_apply] using
      (mem_nearSites_iff.mp hn j).2

instance repFintype (M : UnitMotif) (k : ℕ) : Fintype (Rep M k) := by
  let f : Rep M k → ↥(vertices M).powerset :=
    fun F => ⟨F.val.B, mem_powerset.mpr (rep_vertices F)⟩
  apply Fintype.ofInjective f
  intro F G h
  exact Subtype.ext (VF.ext (congrArg (fun x : ↥(vertices M).powerset => x.val) h))

private def siteRep (hs : Simplicial M) (p : ↥M.sites) : Rep M 0 :=
  ⟨siteFace hs (p,0), by
    funext j
    obtain ⟨q,hq,hj⟩ := (siteFace hs (p,0)).corner_attained j
    rw [← hj, show q = (p,0) from mem_singleton.mp hq]⟩

theorem sum_sites (hs : Simplicial M) (g : VF M 0 → ℝ) :
    (∑ F : Rep M 0, g F.val) = ∑ p : ↥M.sites, g (siteFace hs (p,0)) := by
  symm
  refine Fintype.sum_bijective (siteRep hs) ⟨?_, ?_⟩ _ _ (fun _ => rfl)
  · intro p q h
    have he : ({(p,0)} : Finset M.Index) = {(q,0)} :=
      congrArg (fun F : Rep M 0 => F.val.B) h
    simpa using he
  · intro F
    obtain ⟨⟨p,z⟩,hz⟩ := card_eq_one.mp F.val.card
    refine ⟨p, rep_unique ⟨z, ?_⟩⟩
    rw [hz]
    simp [siteRep, siteFace, shiftSite]

private abbrev Lower (M : UnitMotif) (k : ℕ) := Σ F : Rep M k, F.val.Next
private abbrev Upper (M : UnitMotif) (k : ℕ) := Σ T : Rep M (k+1), ↥T.val.B

private theorem lower_ext {x y : Lower M k} (h : x.1.val = y.1.val)
    (hv : x.2.val = y.2.val) : x = y := by
  obtain ⟨F,u⟩ := x
  obtain ⟨G,v⟩ := y
  have he : F = G := Subtype.ext h
  subst G
  exact congrArg (Sigma.mk F) (show u = v from Subtype.ext hv)

private theorem upper_ext {x y : Upper M k} (h : x.1.val = y.1.val)
    (hv : x.2.val = y.2.val) : x = y := by
  obtain ⟨T,u⟩ := x
  obtain ⟨U,v⟩ := y
  have he : T = U := Subtype.ext h
  subst U
  exact congrArg (Sigma.mk T) (show u = v from Subtype.ext hv)

private def advance (x : Lower M k) : Upper M k :=
  let T := x.1.val.up x.2
  ⟨T.canon, shiftSite (-T.corner) x.2.val,
    mem_image_of_mem _ (mem_insert_self _ _)⟩

private theorem advance_down (x : Lower M k) :
    (advance x).1.val.down (advance x).2 =
      x.1.val.moved (-(x.1.val.up x.2).corner) := by
  apply VF.ext
  let a := -(x.1.val.up x.2).corner
  change ((insert x.2.val x.1.val.B).image (shiftSite a)).erase (shiftSite a x.2.val) =
    x.1.val.B.image (shiftSite a)
  rw [← image_erase (shiftSite_inj a), erase_insert x.2.property.1]

private theorem insert_down (y : Upper M k) (a : Shift) :
    insert (shiftSite a y.2.val) ((y.1.val.down y.2).moved a).B = (y.1.val.moved a).B := by
  change insert _ ((y.1.val.B.erase y.2.val).image (shiftSite a)) = _
  rw [← image_insert, insert_erase y.2.property]
  rfl

private def retreat (y : Upper M k) : Lower M k :=
  let F := y.1.val.down y.2
  let a := -F.corner
  ⟨F.canon, shiftSite a y.2.val, by
    constructor
    · intro h
      obtain ⟨q,hq,he⟩ := mem_image.mp h
      exact (mem_erase.mp hq).1 (shiftSite_inj a he)
    · change hits M (insert (shiftSite a y.2.val) (F.moved a).B)
      rw [insert_down]
      exact (y.1.val.moved a).meet⟩

private theorem retreat_up (y : Upper M k) :
    (retreat y).1.val.up (retreat y).2 =
      y.1.val.moved (-(y.1.val.down y.2).corner) :=
  VF.ext (insert_down y _)

private theorem canon_moved_rep (F : Rep M k) (a : Shift) :
    (F.val.moved a).canon.val = F.val := by
  change (F.val.moved a).moved (-(F.val.moved a).corner) = _
  rw [corner_moved, F.property, zero_add, moved_cancel]

private def flagEquiv (M : UnitMotif) (k : ℕ) : Lower M k ≃ Upper M k where
  toFun := advance
  invFun := retreat
  left_inv x := by
    apply lower_ext
    · change ((advance x).1.val.down (advance x).2).canon.val = x.1.val
      rw [advance_down, canon_moved_rep]
    · change shiftSite (-((advance x).1.val.down (advance x).2).corner)
        (shiftSite (-(x.1.val.up x.2).corner) x.2.val) = x.2.val
      rw [advance_down, corner_moved, x.1.property, zero_add, shiftSite_cancel]
  right_inv y := by
    apply upper_ext
    · change ((retreat y).1.val.up (retreat y).2).canon.val = y.1.val
      rw [retreat_up, canon_moved_rep]
    · change shiftSite (-((retreat y).1.val.up (retreat y).2).corner)
        (shiftSite (-(y.1.val.down y.2).corner) y.2.val) = y.2.val
      rw [retreat_up, corner_moved, y.1.property, zero_add, shiftSite_cancel]

/-- Count each incident pair of faces once modulo simultaneous translations,
retaining the omitted vertex even when multiple flags have the same orbits. -/
theorem sum_flags (f : VF M k → VF M (k+1) → ℝ)
    (hf : ∀ (F F' : VF M k) (T T' : VF M (k+1)) (a : Shift),
      F'.B = F.B.image (shiftSite a) → T'.B = T.B.image (shiftSite a) →
        f F T = f F' T') :
    (∑ F : Rep M k, ∑ v : F.val.Next, f F.val (F.val.up v)) =
      ∑ T : Rep M (k+1), ∑ v : ↥T.val.B, f (T.val.down v) T.val := by
  rw [← Fintype.sum_sigma', ← Fintype.sum_sigma']
  refine Fintype.sum_equiv (flagEquiv M k) _ _ fun x => ?_
  refine hf _ _ _ _ (-(x.1.val.up x.2).corner) ?_ rfl
  exact congrArg VF.B (advance_down x)

end ConwaySloane.Three.VF
end
end
