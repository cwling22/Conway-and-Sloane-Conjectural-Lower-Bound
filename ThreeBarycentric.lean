module

public import DimensionThree

/-!
# Signed deletion of one vertex

This is the finite algebra in the transfer identity (3), Section 4.1.
The argument uses a finite vertex set in any ambient dimension. It does
not assume the circumcenter lies in the simplex. The barycentric weights
are signed, and they enter only through identities.
-/

@[expose] public section
noncomputable section

open Finset

namespace ConwaySloane.Three

variable {n : ℕ}

/-- The sum of squared edge lengths. Each unordered edge occurs twice
in the double sum and the diagonal contributes zero. -/
def edgeEnergy (B : Finset (Point n)) : ℝ :=
  (∑ u ∈ B, ∑ v ∈ B, sqDist u v) / 2

/-- The vertex centroid, with uniform weights. -/
def faceCentroid (B : Finset (Point n)) : Point n :=
  fun j => (∑ v ∈ B, v j) / (B.card : ℝ)

/-- The statistic s of Section 4.1 for a simplex with at least two vertices. -/
def faceS (B : Finset (Point n)) : ℝ :=
  edgeEnergy B / (2 * ((B.card : ℝ) - 1) * (B.card : ℝ))

/-- The squared offset from the centroid. The point o is the circumcenter
when applying the transfer identity. -/
def faceE (B : Finset (Point n)) (o : Point n) : ℝ :=
  sqDist o (faceCentroid B)

/-- For a j-simplex with j + 1 vertices, this is aⱼ = 2j/(j + 1). -/
def faceA (B : Finset (Point n)) : ℝ :=
  2 * ((B.card : ℝ) - 1) / (B.card : ℝ)

/-- For a j-simplex with j + 1 vertices, this is bⱼ = j(j − 1)/(j + 1). -/
def faceB (B : Finset (Point n)) : ℝ :=
  ((B.card : ℝ) - 1) * ((B.card : ℝ) - 2) / (B.card : ℝ)

private theorem dist_sq_symm (x y : Point n) : sqDist x y = sqDist y x := by
  unfold sqDist
  exact sum_congr rfl fun j _ => by ring

/-- Expanding about any point with zero weighted displacement cancels
the cross term, including for weights of either sign. -/
theorem weighted_sqDist_of_centered (B : Finset (Point n)) (o x : Point n)
    (ℓ : Point n → ℝ) (hc : ∀ j, ∑ v ∈ B, ℓ v * (v j - o j) = 0) :
    ∑ v ∈ B, ℓ v * sqDist x v =
      (∑ v ∈ B, ℓ v) * sqDist x o + ∑ v ∈ B, ℓ v * sqDist v o := by
  have he (v : Point n) : ℓ v * sqDist x v =
      (ℓ v * sqDist x o + ℓ v * sqDist v o) -
        ∑ j, 2 * (x j - o j) * (ℓ v * (v j - o j)) := by
    simp only [sqDist, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by ring
  have hcross : ∑ v ∈ B, ∑ j, 2 * (x j - o j) * (ℓ v * (v j - o j)) = 0 := by
    rw [sum_comm]
    exact sum_eq_zero fun j _ => by rw [← mul_sum, hc j, mul_zero]
  simp_rw [he]
  rw [sum_sub_distrib, hcross, sub_zero, sum_add_distrib, sum_mul]

/-- Every vertex has signed mean squared distance 2R² to the other vertices. -/
theorem signed_sqDist (B : Finset (Point n)) (o : Point n) (ℓ : Point n → ℝ)
    (R2 : ℝ) (h1 : ∑ v ∈ B, ℓ v = 1)
    (ho : ∀ j, ∑ v ∈ B, ℓ v * v j = o j) (hr : ∀ v ∈ B, sqDist v o = R2)
    {u : Point n} (hu : u ∈ B) :
    ∑ v ∈ B, ℓ v * sqDist u v = 2 * R2 := by
  have hc (j : Fin n) : ∑ v ∈ B, ℓ v * (v j - o j) = 0 := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, ho j, h1, one_mul, sub_self]
  have hw : ∑ v ∈ B, ℓ v * sqDist v o = ∑ v ∈ B, ℓ v * R2 :=
    sum_congr rfl fun v hv => by rw [hr v hv]
  rw [weighted_sqDist_of_centered B o u ℓ hc, hw, ← sum_mul, h1, hr u hu]
  ring

private theorem sum_sqDist_centroid (B : Finset (Point n)) (hB : B.Nonempty)
    (x : Point n) :
    ∑ v ∈ B, sqDist x v =
      (B.card : ℝ) * sqDist x (faceCentroid B) + ∑ v ∈ B, sqDist v (faceCentroid B) := by
  have hk : (B.card : ℝ) ≠ 0 := (Nat.cast_pos.mpr (card_pos.mpr hB)).ne'
  have hc (j : Fin n) : ∑ v ∈ B, (1 : ℝ) * (v j - faceCentroid B j) = 0 := by
    simp only [one_mul, sum_sub_distrib, sum_const, nsmul_eq_mul, faceCentroid]
    rw [mul_div_cancel₀ _ hk, sub_self]
  simpa only [one_mul, sum_const, nsmul_eq_mul, mul_one] using
    weighted_sqDist_of_centered B (faceCentroid B) x (fun _ => 1) hc

/-- The parallel-axis identity for the edge sum. -/
theorem edgeEnergy_eq (B : Finset (Point n)) (o : Point n) (R2 : ℝ)
    (hB : B.Nonempty) (hr : ∀ v ∈ B, sqDist v o = R2) :
    edgeEnergy B = (B.card : ℝ) ^ 2 * (R2 - faceE B o) := by
  have ho : ∑ v ∈ B, sqDist o v = (B.card : ℝ) * R2 := by
    calc
      _ = ∑ _v ∈ B, R2 := sum_congr rfl fun v hv => (dist_sq_symm o v).trans (hr v hv)
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  have he : ∑ v ∈ B, sqDist v (faceCentroid B) = (B.card : ℝ) * (R2 - faceE B o) := by
    unfold faceE
    linarith only [ho, sum_sqDist_centroid B hB o]
  unfold edgeEnergy
  simp_rw [sum_sqDist_centroid B hB]
  rw [sum_add_distrib, ← mul_sum, he, sum_const, nsmul_eq_mul]
  ring

/-- The decomposition R² = aⱼ s + e on any face of positive dimension. -/
theorem radius_eq_faceS_add_faceE (B : Finset (Point n)) (o : Point n) (R2 : ℝ)
    (hB : 2 ≤ B.card) (hr : ∀ v ∈ B, sqDist v o = R2) :
    R2 = faceA B * faceS B + faceE B o := by
  have hk : (2 : ℝ) ≤ B.card := by exact_mod_cast hB
  have hk₀ : (B.card : ℝ) ≠ 0 := by linarith
  have hk₁ : (B.card : ℝ) - 1 ≠ 0 := by linarith
  rw [faceS, faceA, edgeEnergy_eq B o R2 (card_pos.mp (by omega)) hr]
  field_simp
  ring

/-- Removing v deletes exactly the edges incident with v. -/
theorem edgeEnergy_erase (B : Finset (Point n)) {v : Point n} (hv : v ∈ B) :
    edgeEnergy (B.erase v) = edgeEnergy B - ∑ u ∈ B, sqDist u v := by
  have hc : (∑ u ∈ B, ∑ w ∈ B.erase v, sqDist u w) + (∑ u ∈ B, sqDist u v) =
      ∑ u ∈ B, ∑ w ∈ B, sqDist u w := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun u _ => sum_erase_add B (sqDist u) hv
  have hvrow : ∑ w ∈ B.erase v, sqDist v w = ∑ u ∈ B, sqDist u v := by
    have hz : sqDist v v = 0 := by simp [sqDist]
    calc
      _ = ∑ w ∈ B, sqDist v w := by
        simpa only [hz, add_zero] using sum_erase_add B (sqDist v) hv
      _ = _ := sum_congr rfl fun w _ => dist_sq_symm v w
  have hr := sum_erase_add B (fun u => ∑ w ∈ B.erase v, sqDist u w) hv
  rw [hvrow] at hr
  unfold edgeEnergy
  linarith only [hr, hc]

/-- Summing the deletion identity with signed barycentric weights costs
twice the number of vertices times the common squared radius. -/
theorem signed_edgeEnergy_erase (B : Finset (Point n)) (o : Point n)
    (ℓ : Point n → ℝ) (R2 : ℝ) (h1 : ∑ v ∈ B, ℓ v = 1)
    (ho : ∀ j, ∑ v ∈ B, ℓ v * v j = o j) (hr : ∀ v ∈ B, sqDist v o = R2) :
    ∑ v ∈ B, ℓ v * edgeEnergy (B.erase v) = edgeEnergy B - (B.card : ℝ) * (2 * R2) := by
  have hs : ∑ v ∈ B, ℓ v * (∑ u ∈ B, sqDist u v) = (B.card : ℝ) * (2 * R2) := by
    simp_rw [mul_sum]
    rw [sum_comm]
    calc
      _ = ∑ _u ∈ B, 2 * R2 := sum_congr rfl fun _ hu => signed_sqDist B o ℓ R2 h1 ho hr hu
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  calc
    _ = ∑ v ∈ B, ℓ v * (edgeEnergy B - ∑ u ∈ B, sqDist u v) :=
      sum_congr rfl fun _ hv => by rw [edgeEnergy_erase B hv]
    _ = _ := by
      simp only [mul_sub, sum_sub_distrib, hs, ← sum_mul, h1, one_mul]

/-- The deletion identity on page 5. For a face B of dimension i + 1
the right-hand side is s(B) − e(B)/bᵢ₊₁. No positivity of ℓ is required. -/
theorem signed_faceS_erase (B : Finset (Point n)) (o : Point n) (ℓ : Point n → ℝ)
    (R2 : ℝ) (hB : 3 ≤ B.card) (h1 : ∑ v ∈ B, ℓ v = 1)
    (ho : ∀ j, ∑ v ∈ B, ℓ v * v j = o j) (hr : ∀ v ∈ B, sqDist v o = R2) :
    ∑ v ∈ B, ℓ v * faceS (B.erase v) = faceS B - faceE B o / faceB B := by
  have hk : (3 : ℝ) ≤ B.card := by exact_mod_cast hB
  have hk₀ : (B.card : ℝ) ≠ 0 := by linarith
  have hk₁ : (B.card : ℝ) - 1 ≠ 0 := by linarith
  have hk₂ : (B.card : ℝ) - 2 ≠ 0 := by linarith
  calc
    _ = (∑ v ∈ B, ℓ v * edgeEnergy (B.erase v)) /
        (2 * ((B.card : ℝ) - 2) * ((B.card : ℝ) - 1)) := by
      rw [sum_div]
      refine sum_congr rfl fun v hv => ?_
      rw [faceS, card_erase_of_mem hv, Nat.cast_sub (by omega : 1 ≤ B.card),
        Nat.cast_one, show (B.card : ℝ) - 1 - 1 = B.card - (2 : ℝ) by ring, mul_div_assoc]
    _ = _ := by
      rw [signed_edgeEnergy_erase B o ℓ R2 h1 ho hr, faceS, faceB,
        edgeEnergy_eq B o R2 (card_pos.mp (by omega)) hr]
      field_simp
      ring

/-- At fixed y, an affine function G(y,s) = a + b s therefore transfers
through the signed sum by substitution of the shifted argument in (3). -/
theorem signed_affine_faceS_erase (B : Finset (Point n)) (o : Point n) (ℓ : Point n → ℝ)
    (R2 : ℝ) (hB : 3 ≤ B.card) (h1 : ∑ v ∈ B, ℓ v = 1)
    (ho : ∀ j, ∑ v ∈ B, ℓ v * v j = o j) (hr : ∀ v ∈ B, sqDist v o = R2) (a b : ℝ) :
    ∑ v ∈ B, ℓ v * (a + b * faceS (B.erase v)) =
      a + b * (faceS B - faceE B o / faceB B) := by
  rw [← signed_faceS_erase B o ℓ R2 hB h1 ho hr, mul_sum]
  conv_rhs => lhs; rw [← one_mul a, ← h1, sum_mul]
  rw [← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

end ConwaySloane.Three

end
end
