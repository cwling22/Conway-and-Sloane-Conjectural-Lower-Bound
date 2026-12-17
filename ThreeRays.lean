module

public import ThreeTransfer
public import ThreeCone

/-!
# From signed cones to the transfer equations

Along a normal ray from a face circumcenter, the squared radius has the
form r + t²(y−r). A d-dimensional cone has radial density d t^(d−1).

The geometric input below uses only laws for scalar functions of radius,
edge statistics and circumradius. It contains no quantization inequality,
angular constant, or special comparison field.
-/

@[expose] public section
noncomputable section

open MeasureTheory

namespace ConwaySloane.Three

/-- Squared radii of the opposite facets. Projection onto a facet
can only decrease the squared radius of its circumcenter. -/
structure Opposite {k : ℕ} (T : Simplex k) where
  r : Point 3 → ℝ
  pos : ∀ v ∈ T.B, 0 < r v
  le : ∀ v ∈ T.B, r v ≤ T.r

/-- Test functions g(s,r,y) with one possible jump in the radial variable.
At the jump the left value is used. -/
def RadialTest (g : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ s r : ℝ, ∃ d : ℝ, ∃ u v : ℝ → ℝ,
    ContinuousOn u (Set.Ioi 0) ∧ ContinuousOn v (Set.Ioi 0) ∧
    ∀ z, g s r z = if z ≤ d then u z else v z

/-- Average on the cones joining the opposite circumcenters to the dual
point. The coefficients are the signed barycentric coordinates of o. -/
def Opposite.sum {k : ℕ} {T : Simplex k} (R : Opposite T) (d : ℕ)
    (g : ℝ → ℝ → ℝ → ℝ) (y : ℝ) : ℝ :=
  ∑ v ∈ T.B, T.l v * coneAvg d (g (faceS (T.B.erase v)) (R.r v)) (R.r v) y

def Patch.eval {k : ℕ} (P : Patch k) (g : ℝ → ℝ → ℝ → ℝ) : ℝ :=
  ∫ y, g (faceS P.T.B) P.T.r y ∂P.μ

/-- The two signed radial disintegrations, in dual dimensions 2 and 1.
All sums run over translation classes with multiplicity. -/
structure SignedCones {ne : ℕ} (E : Fin ne → Patch 1) where
  nt : ℕ
  nv : ℕ
  T : Fin nt → Patch 2
  V : Fin nv → VertexPatch
  R : ∀ i, Opposite (T i).T
  S : ∀ i, Opposite (V i).T
  polygon : ∀ g, RadialTest g → ∑ i, (E i).eval g =
    ∑ i, ∫ y, (R i).sum 2 g y ∂(T i).μ
  segment : ∀ g, RadialTest g → ∑ i, (T i).eval g =
    ∑ i, (V i).weight * (S i).sum 1 g (V i).T.r

/-- The radial test whose integral over each cone is a boundary value. -/
def bulkTest (d : ℕ) (f : Field) (s r y : ℝ) : ℝ :=
  f.val y s + 2 / (d : ℝ) * (y - r) * f.dy y s

theorem bulkTest_valid (d : ℕ) (f : Field) : RadialTest (bulkTest d f) := by
  intro s r
  let c (y : ℝ) := 2 / (d : ℝ) * (y - r)
  have hc : ContinuousOn c (Set.Ioi 0) := continuousOn_const.mul
    (continuousOn_id.sub continuousOn_const)
  let low (y : ℝ) := f.dp y + (s - 1) * f.dh y
  let high := deriv (fun z => highField f.d (f.p (3/2)) (f.h (3/2)) z s)
  have hl : ContinuousOn low (Set.Ioi 0) := f.cp.add (continuousOn_const.mul f.ch)
  have hh : ContinuousOn high (Set.Ioi 0) := high_deriv_continuous _ _ _ _
  refine ⟨3/2, fun y => f.val y s + c y * low y, fun y => f.val y s + c y * high y,
    (f.continuous s).add (hc.mul hl), (f.continuous s).add (hc.mul hh), ?_⟩
  intro z
  unfold bulkTest Field.dy
  split <;> rfl

theorem Opposite.bulk_eq {k : ℕ} {T : Simplex k} (R : Opposite T) (d : ℕ)
    (hd : 0 < d) (f : Field) (y : ℝ) (hy : T.r ≤ y) :
    R.sum d (bulkTest d f) y = T.flux f y := by
  unfold Opposite.sum Simplex.flux
  refine Finset.sum_congr rfl fun v hv => congrArg (T.l v * ·) ?_
  exact cone_bulk f _ _ _ (R.pos v hv) ((R.le v hv).trans hy) hd

variable {ne : ℕ} {E : Fin ne → Patch 1}

theorem SignedCones.edge (D : SignedCones E) (f : Field) :
    ∑ i, (E i).interior f = ∑ i, (D.T i).boundary f := by
  calc
    _ = ∑ i, (E i).eval (bulkTest 2 f) := by
      simp only [Patch.interior, Simplex.bulk, Patch.eval, bulkTest, Nat.cast_one, Nat.cast_ofNat]
      norm_num
    _ = _ := by
      rw [D.polygon _ (bulkTest_valid _ _)]
      refine Finset.sum_congr rfl fun i _ => integral_congr_ae ?_
      filter_upwards [(D.T i).support] with y hy
      exact (D.R i).bulk_eq 2 (by decide) f y hy.1

theorem SignedCones.triangle (D : SignedCones E) (f : Field) :
    ∑ i, (D.T i).interior f = ∑ i, (D.V i).boundary f := by
  calc
    _ = ∑ i, (D.T i).eval (bulkTest 1 f) := by
      simp only [Patch.interior, Simplex.bulk, Patch.eval, bulkTest, Nat.cast_one, Nat.cast_ofNat]
      norm_num
    _ = _ := by
      rw [D.segment _ (bulkTest_valid _ _)]
      refine Finset.sum_congr rfl fun i _ => congrArg ((D.V i).weight * ·) ?_
      exact (D.S i).bulk_eq 1 (by decide) f _ le_rfl

end ConwaySloane.Three
end
end
