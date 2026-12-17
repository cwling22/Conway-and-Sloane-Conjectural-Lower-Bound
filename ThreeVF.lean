module

public import ThreeIncident
public import ThreePartition
public import ThreeProjection
public import Mathlib.Geometry.Euclidean.Volume.Basic
public import Mathlib.Geometry.Euclidean.Circumcenter

/-!
# Indexing the faces of the periodic configuration

Each face is indexed by the sites on which it is defined.
The dimension k is the dimension of the Delaunay simplex.
-/

@[expose] public section
noncomputable section

open MeasureTheory

namespace ConwaySloane.Three

abbrev Vec := EuclideanSpace ℝ (Fin 3)
abbrev Shift := Fin 3 → ℤ

def eu (x : Point 3) : Vec := WithLp.toLp 2 x

def UnitMotif.vec (M : UnitMotif) (p : M.Index) : Vec := eu (M.site p)

variable {M : UnitMotif} {k : ℕ}

def hits (M : UnitMotif) (B : Finset M.Index) : Prop :=
  ∃ x, ∀ p ∈ B, x ∈ cell M p

@[ext]
structure VF (M : UnitMotif) (k : ℕ) where
  B : Finset M.Index
  card : B.card = k + 1
  meet : hits M B
  good : Simplicial M

namespace VF

theorem nonempty (F : VF M k) : F.B.Nonempty :=
  Finset.card_pos.mp (by rw [F.card]; omega)

abbrev Next (F : VF M k) :=
  {q : M.Index // q ∉ F.B ∧ hits M (insert q F.B)}

def up (F : VF M k) (v : F.Next) : VF M (k+1) :=
  ⟨insert v.val F.B, by rw [Finset.card_insert_of_notMem v.property.1, F.card],
    v.property.2, F.good⟩

def down (T : VF M (k+1)) (v : ↥T.B) : VF M k :=
  ⟨T.B.erase v.val, by rw [Finset.card_erase_of_mem v.property, T.card]; omega,
    by obtain ⟨x,hx⟩ := T.meet; exact ⟨x, fun q hq => hx q (Finset.erase_subset _ _ hq)⟩,
    T.good⟩

def shiftSite (a : Shift) (p : M.Index) : M.Index := (p.1, p.2 + a)

def Translates (F G : VF M k) : Prop := ∃ a : Shift, G.B = F.B.image (shiftSite a)

def dual (F : VF M k) : Set Vec :=
  {x | ∀ q ∈ F.B, WithLp.ofLp x ∈ cell M q}

def weight (F : VF M k) : Measure Vec :=
  (Measure.euclideanHausdorffMeasure (3-k)).restrict F.dual

def siteFace (hs : Simplicial M) (p : M.Index) : VF M 0 :=
  ⟨{p}, by simp, ⟨M.site p, by simpa using site_mem_cell M p⟩, hs⟩

end VF
end ConwaySloane.Three
end
end
