module

public import ThreeVF

/-!
# Finiteness of incident cofaces

A point witnessing incidence belongs to the cell of each old vertex and
to that of the new one. The additional site must therefore be one of the
finitely many neighbors of any fixed old vertex.
-/

@[expose] public section
noncomputable section

namespace ConwaySloane.Three.VF

variable {M : UnitMotif} {k : ℕ}

theorem next_mem_near (F : VF M k) (v : F.Next) {p : M.Index} (hp : p ∈ F.B) :
    v.val ∈ nearSites M p := by
  obtain ⟨x, hx⟩ := v.property.2
  exact near_of_box_of_mem_cell (cell_coord_bound (hx p (Finset.mem_insert_of_mem hp)))
    (hx v.val (Finset.mem_insert_self _ _))

instance nextFintype (F : VF M k) : Fintype F.Next := by
  let p := F.nonempty.choose
  have hp : p ∈ F.B := F.nonempty.choose_spec
  let f : F.Next → ↥(nearSites M p) := fun v => ⟨v.val, next_mem_near F v hp⟩
  exact Fintype.ofInjective f fun _ _ h => Subtype.ext (congrArg (fun q : ↥(nearSites M p) => q.val) h)

end ConwaySloane.Three.VF
end
end
