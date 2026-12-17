module

public import ThreeBarycentric
public import ThreeFields

/-!
# Local residual inequalities on simplices in three dimensions

The input records the circumcenter by signed barycentric coordinates.
The proofs require no sign constraint on these coordinates.
-/

@[expose] public section
noncomputable section

open Finset

namespace ConwaySloane.Three

/-- Certificate of a common circumcenter in the affine span of the vertices.
Here r denotes the squared circumradius. -/
structure Simplex (k : ℕ) where
  B : Finset (Point 3)
  o : Point 3
  l : Point 3 → ℝ
  r : ℝ
  card : B.card = k + 1
  unit : ∑ v ∈ B, l v = 1
  bar : ∀ j, ∑ v ∈ B, l v * v j = o j
  rad : ∀ v ∈ B, sqDist v o = r

/-- The signed sum of the boundary fields on the faces obtained by vertex deletion. -/
def Simplex.flux {k : ℕ} (T : Simplex k) (f : Field) (y : ℝ) : ℝ :=
  ∑ v ∈ T.B, T.l v * f.val y (faceS (T.B.erase v))

/-- The bulk term on an edge or a triangle in the transfer formula. -/
def Simplex.bulk {k : ℕ} (T : Simplex k) (f : Field) (y : ℝ) : ℝ :=
  f.val y (faceS T.B) + 2 / (3 - (k : ℝ)) * (y - T.r) * f.dy y (faceS T.B)

theorem Simplex.faceS_nonneg {k : ℕ} (T : Simplex k) : 0 ≤ faceS T.B := by
  have he : 0 ≤ edgeEnergy T.B :=
    div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sqDist_nonneg _ _) (by norm_num)
  rw [faceS, T.card, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
  exact div_nonneg he (by positivity)

theorem Simplex.faceE_nonneg {k : ℕ} (T : Simplex k) : 0 ≤ faceE T.B T.o :=
  sqDist_nonneg _ _

/-- Deleting an endpoint leaves a singleton of zero edge energy.
The signed energy identity therefore gives s = r on edges. -/
theorem Simplex.edge_radius (T : Simplex 1) : T.r = faceS T.B := by
  have h := signed_edgeEnergy_erase T.B T.o T.l T.r T.unit T.bar T.rad
  have hz : ∑ v ∈ T.B, T.l v * edgeEnergy (T.B.erase v) = 0 := by
    refine sum_eq_zero fun v hv => ?_
    have hc : (T.B.erase v).card = 1 := by rw [card_erase_of_mem hv, T.card]
    obtain ⟨w, hw⟩ := card_eq_one.mp hc
    simp [hw, edgeEnergy, sqDist]
  rw [hz] at h
  rw [faceS]
  norm_num [T.card] at h ⊢
  linarith

/-- The signed boundary term at a triangle or tetrahedron reduces to
the field at a single shifted argument, even if the argument is negative. -/
theorem Simplex.flux_eq {k : ℕ} (T : Simplex k) (hk : 2 ≤ k) (f : Field) (y : ℝ) :
    T.flux f y = f.val y (faceS T.B - faceE T.B T.o / faceB T.B) := by
  obtain ⟨a, b, hab⟩ := f.affine y
  have hc : 3 ≤ T.B.card := by rw [T.card]; omega
  unfold flux
  simp_rw [hab]
  exact signed_affine_faceS_erase T.B T.o T.l T.r hc T.unit T.bar T.rad a b

/-- The first residual is nonnegative along an admissible edge. -/
theorem edge_bulk_le (T : Simplex 1) {y : ℝ} (hy : 0 < y) (hr : T.r ≤ y) :
    T.bulk edgeField y ≤ phi F0 y := by
  rw [Simplex.bulk, T.edge_radius]
  norm_num
  exact edge_comparison hy T.faceS_nonneg (T.edge_radius.symm.le.trans hr)

/-- The signed sum over the three edges dominates the triangle bulk term. -/
theorem triangle_bulk_le (T : Simplex 2) {y : ℝ} (hy : 0 < y) (hr : T.r ≤ y) :
    T.bulk triangleField y ≤ T.flux edgeField y := by
  have hs : T.r = 4/3 * faceS T.B + faceE T.B T.o := by
    have h := radius_eq_faceS_add_faceE T.B T.o T.r (by rw [T.card]; decide) T.rad
    norm_num [faceA, T.card] at h
    exact h
  have hb : faceB T.B = 2/3 := by norm_num [faceB, T.card]
  rw [Simplex.bulk, T.flux_eq (by decide), hb, hs, ← sub_sub]
  norm_num
  exact triangle_comparison hy T.faceS_nonneg T.faceE_nonneg (hs.symm.le.trans hr)

/-- The terminal residual is the signed sum over the four triangles. -/
theorem tetra_flux_nonneg (T : Simplex 3) (hr : 0 < T.r) :
    0 ≤ T.flux triangleField T.r := by
  have hs : T.r = 3/2 * faceS T.B + faceE T.B T.o := by
    have h := radius_eq_faceS_add_faceE T.B T.o T.r (by rw [T.card]; decide) T.rad
    norm_num [faceA, T.card] at h
    exact h
  have hb : faceB T.B = 3/2 := by norm_num [faceB, T.card]
  rw [T.flux_eq (by decide), hb]
  exact tetrahedron_comparison hr T.faceE_nonneg hs.symm

end ConwaySloane.Three
end
end
