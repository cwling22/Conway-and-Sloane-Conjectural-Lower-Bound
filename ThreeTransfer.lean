module

public import ThreeSimplex
public import ThreeIntegrable
public import ThreeNormalization

/-!
# Summing the local inequalities

A patch carries the image of the weighted dual-face volume under x ↦ y.
The factor |F| / (binom(3,i) U) has already been included in this measure.
The resulting measure is positive. Only the boundary terms are signed.

This file gives a precise sufficient geometric input and proves its consequence.
It does not postulate that a periodic set admits this geometric data.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter
open scoped Real

namespace ConwaySloane.Three

/-- A dual face, measured by squared radius. -/
structure Patch (k : ℕ) where
  T : Simplex k
  μ : Measure ℝ
  finite : IsFiniteMeasure μ
  pos : 0 < T.r
  upper : ℝ
  support : ∀ᵐ y ∂μ, y ∈ Set.Icc T.r upper

attribute [instance] Patch.finite

/-- The dual of a tetrahedron is a point. The weight is its volume divided
by the period volume. -/
structure VertexPatch where
  T : Simplex 3
  pos : 0 < T.r
  weight : ℝ
  nonneg : 0 ≤ weight

variable {k : ℕ}

def Patch.interior (P : Patch k) (f : Field) : ℝ :=
  ∫ y, P.T.bulk f y ∂P.μ

def Patch.boundary (P : Patch k) (f : Field) : ℝ :=
  ∫ y, P.T.flux f y ∂P.μ

def VertexPatch.boundary (P : VertexPatch) (f : Field) : ℝ :=
  P.weight * P.T.flux f P.T.r

theorem Patch.bulk_int (P : Patch k) (f : Field) : Integrable (P.T.bulk f) P.μ :=
  field_bulk_integrable _ _ P.pos P.support f (faceS P.T.B) (2 / (3 - (k : ℝ))) P.T.r

theorem Patch.flux_int (P : Patch k) (f : Field) : Integrable (P.T.flux f) P.μ := by
  unfold Simplex.flux
  refine integrable_finsetSum _ (fun v _ => ?_)
  exact (field_val_integrable _ _ P.pos P.support f (faceS (P.T.B.erase v))).const_mul _

def Patch.mass (P : Patch k) : ℝ := ∫ _y, (1 : ℝ) ∂P.μ
def Patch.first (P : Patch k) : ℝ := ∫ y, y ∂P.μ
def Patch.inverse (P : Patch k) : ℝ := ∫ y, y ^ (-(3/2 : ℝ)) ∂P.μ

/-- At the first level we integrate the potential without taking the
difference of any divergent integrals. -/
theorem Patch.potential (P : Patch 1) :
    P.interior edgeField ≤ P.inverse + (3 * F0 / (2 * (43/36))) * P.first -
        (5 * F0 / 2) * P.mass := by
  have hi := inv_integrable _ _ P.pos P.support
  have hj := (radius_integrable _ _ P.pos P.support).const_mul (3 * F0 / (2 * (43/36)))
  have hc := (integrable_const (μ := P.μ) (1 : ℝ)).const_mul (5 * F0 / 2)
  have he : P.interior edgeField ≤ ∫ y, (y ^ (-(3/2 : ℝ)) +
      (3 * F0 / (2 * (43/36))) * y - (5 * F0 / 2) * 1) ∂P.μ := by
    refine integral_mono_ae (P.bulk_int edgeField) ((hi.add hj).sub hc) ?_
    filter_upwards [P.support] with y hy
    simpa only [phi, mul_one] using edge_bulk_le P.T (P.pos.trans_le hy.1) hy.1
  have hij : Integrable (fun y : ℝ => y ^ (-(3/2 : ℝ)) +
      (3 * F0 / (2 * (43/36))) * y) P.μ := hi.add hj
  rw [integral_sub hij hc, integral_add hi hj, integral_const_mul,
    integral_const_mul] at he
  exact he

theorem Patch.triangle (P : Patch 2) :
    P.interior triangleField ≤ P.boundary edgeField := by
  refine integral_mono_ae (P.bulk_int triangleField) (P.flux_int edgeField) ?_
  filter_upwards [P.support] with y hy
  exact triangle_bulk_le P.T (P.pos.trans_le hy.1) hy.1

theorem VertexPatch.terminal (P : VertexPatch) : 0 ≤ P.boundary triangleField :=
  mul_nonneg P.nonneg (tetra_flux_nonneg P.T P.pos)

/-- Equations (2)–(4) at fixed spatial mean J and intensity l. Every
quantity except those two numbers is part of the geometric witness.
The two equalities with test fields are signed identities, not bounds. -/
structure Transfer (J l : ℝ) where
  ne : ℕ
  nt : ℕ
  nv : ℕ
  E : Fin ne → Patch 1
  T : Fin nt → Patch 2
  V : Fin nv → VertexPatch
  mass : ∑ i, (E i).mass = 1
  first : ∑ i, (E i).first = (5/3) * J
  inverse : ∑ i, (E i).inverse ≤ l * (4 * π / 3)
  edge : ∀ f : Field, ∑ i, (E i).interior f = ∑ i, (T i).boundary f
  triangle : ∀ f : Field, ∑ i, (T i).interior f = ∑ i, (V i).boundary f

/-- Lemma 4.2 with both test fields explicitly constructed. -/
theorem Transfer.comparison {J l : ℝ} (D : Transfer J l) :
    0 ≤ l * (4 * π / 3) + (3 * F0 / (2 * (43/36))) * ((5/3) * J) - 5 * F0 / 2 := by
  calc
    0 ≤ ∑ i, (D.V i).boundary triangleField :=
      Finset.sum_nonneg fun i _ => (D.V i).terminal
    _ = ∑ i, (D.T i).interior triangleField := (D.triangle triangleField).symm
    _ ≤ ∑ i, (D.T i).boundary edgeField := Finset.sum_le_sum fun i _ => (D.T i).triangle
    _ = ∑ i, (D.E i).interior edgeField := (D.edge edgeField).symm
    _ ≤ ∑ i, ((D.E i).inverse + (3 * F0 / (2 * (43/36))) * (D.E i).first -
          (5 * F0 / 2) * (D.E i).mass) := Finset.sum_le_sum fun i _ => (D.E i).potential
    _ ≤ _ := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum, D.mass, D.first, mul_one]
      gcongr
      exact D.inverse

/-- At the chosen scale the linear and constant terms leave exactly −F. -/
theorem Transfer.normalized {J l : ℝ} (D : Transfer J l) (hl : 0 ≤ l)
    (hJ : J = 3/5 * (43/36)) :
    3 * lowerBound 3 ≤ l ^ (2/(3:ℝ)) * (3/5 * (43/36)) := by
  apply normalized_lower hl
  have h := D.comparison
  rw [hJ] at h
  apply sub_nonneg.mp
  convert h using 1
  ring

end ConwaySloane.Three
end
end
