module

public import ThreeSimplex

/-!
# Projection onto a simplex and signed normal heights

A point equidistant from the vertices differs from the circumcenter by
a vector orthogonal to the simplex. All distances and radii below are squared.
-/

@[expose] public section
noncomputable section

open Finset

namespace ConwaySloane.Three

variable {j k : ℕ}

theorem Simplex.projection (T : Simplex k) {x : Point 3} {y : ℝ}
    (hx : ∀ p ∈ T.B, sqDist x p = y) :
    T.r + sqDist x T.o = y := by
  have hc (i : Fin 3) : ∑ p ∈ T.B, T.l p * (p i - T.o i) = 0 := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, T.bar, T.unit, one_mul, sub_self]
  have hw := weighted_sqDist_of_centered T.B T.o x T.l hc
  have hl : ∑ p ∈ T.B, T.l p * sqDist x p = ∑ p ∈ T.B, T.l p * y :=
    sum_congr rfl fun p hp => by rw [hx p hp]
  have hr : ∑ p ∈ T.B, T.l p * sqDist p T.o = ∑ p ∈ T.B, T.l p * T.r :=
    sum_congr rfl fun p hp => by rw [T.rad p hp]
  rw [hl, hr, ← sum_mul, ← sum_mul, T.unit, one_mul, one_mul, one_mul] at hw
  exact (add_comm _ _).trans hw.symm

theorem Simplex.projection_orthogonal (T : Simplex k) {x : Point 3} {y : ℝ}
    (hx : ∀ p ∈ T.B, sqDist x p = y) {p : Point 3} (hp : p ∈ T.B) :
    ∑ i, (p i - T.o i) * (x i - T.o i) = 0 := by
  have he : sqDist p T.o + sqDist x T.o - sqDist x p =
      2 * ∑ i, (p i - T.o i) * (x i - T.o i) := by
    simp only [sqDist, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [T.rad p hp, T.projection hx, hx p hp] at he
  linarith only [he]

/-- Every vertex remains at the same distance along the normal line. -/
theorem Simplex.sqDist_normal (T : Simplex k) {x : Point 3} {y : ℝ}
    (hx : ∀ p ∈ T.B, sqDist x p = y) {p : Point 3} (hp : p ∈ T.B) (t : ℝ) :
    sqDist (T.o + t • (x - T.o)) p = T.r + t ^ 2 * (y - T.r) := by
  calc
    _ = sqDist p T.o + t ^ 2 * sqDist x T.o -
        2 * t * ∑ i, (p i - T.o i) * (x i - T.o i) := by
      simp only [sqDist, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
      exact sum_congr rfl fun i _ => by ring
    _ = _ := by
      rw [T.rad p hp, T.projection_orthogonal hx hp, ← T.projection hx]
      ring

theorem Simplex.radius_add_sqDist (A : Simplex j) (T : Simplex k) (h : A.B ⊆ T.B) :
    A.r + sqDist T.o A.o = T.r := by
  refine A.projection fun p hp => ?_
  rw [← T.rad p (h hp)]
  exact sum_congr rfl fun i _ => by ring

theorem Simplex.radius_le (A : Simplex j) (T : Simplex k) (h : A.B ⊆ T.B) :
    A.r ≤ T.r :=
  (le_add_of_nonneg_right (sqDist_nonneg _ _)).trans (A.radius_add_sqDist T h).le

/-- The signed height of the circumcenter above a face is the opposite
vertex height multiplied by its signed barycentric coordinate. -/
theorem Simplex.signed_height (T : Simplex k) (A : Simplex j)
    {v : Point 3} (hv : v ∈ T.B) (hA : A.B = T.B.erase v) (u : Point 3)
    (hu : ∀ p ∈ A.B, ∑ i, (p i - A.o i) * u i = 0) :
    ∑ i, (T.o i - A.o i) * u i = T.l v * ∑ i, (v i - A.o i) * u i := by
  have hc (i : Fin 3) : ∑ p ∈ T.B, T.l p * (p i - A.o i) = T.o i - A.o i := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, T.bar, T.unit, one_mul]
  calc
    _ = ∑ p ∈ T.B, T.l p * ∑ i, (p i - A.o i) * u i := by
      simp_rw [mul_sum, ← mul_assoc]
      rw [sum_comm (s := T.B)]
      exact sum_congr rfl fun i _ => by rw [← sum_mul, hc]
    _ = _ := by
      rw [← sum_erase_add _ _ hv, ← hA]
      have hz : ∑ p ∈ A.B, T.l p * ∑ i, (p i - A.o i) * u i = 0 :=
        sum_eq_zero fun p hp => by rw [hu p hp, mul_zero]
      rw [hz, zero_add]

end ConwaySloane.Three
end
end
