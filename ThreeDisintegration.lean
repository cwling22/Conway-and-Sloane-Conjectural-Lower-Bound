module

public import ThreePyramidChart
public import ThreePyramidSum
public import ThreeNormal
public import ThreeCone

/-!
# Signed cone disintegration of a Euclidean polytope

Work in coordinates centered at the chosen apex. The apex may be
inside, on the boundary of, or outside the polytope. The normals
have length one. Duplicate supporting hyperplanes at nonzero height
are excluded. Redundant inequalities with empty faces are harmless.
-/

@[expose] public section
noncomputable section

open MeasureTheory

namespace ConwaySloane.Three

variable {ι E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Fintype ι] [Nonempty ι]

/-- Intersection of closed halfspaces with specified outward normals. -/
def region (u : ι → E) (h : ι → ℝ) : Set E :=
  {x | ∀ i, innerSL ℝ (u i) x ≤ h i}

/-- Coordinates of a point on the ith plane, based at the projection of zero. -/
def onPlane (u : ι → E) (h : ι → ℝ) (i : ι) (z : (innerSL ℝ (u i)).ker) : E :=
  z.val + h i • u i

/-- Bounded nonempty polytope, described by normalized inequalities. -/
structure PolytopeData (u : ι → E) (h : ι → ℝ) : Prop where
  compact : IsCompact (region u h)
  feasible : (region u h).Nonempty
  unit : ∀ i, ‖u i‖ = 1
  separate : ∀ i j, i ≠ j → h i ≠ 0 → h j ≠ 0 →
    (h i)⁻¹ • innerSL ℝ (u i) ≠ (h j)⁻¹ • innerSL ℝ (u j)

variable {u : ι → E} {h : ι → ℝ}

/-- The signed cone formula using intrinsic volume on each supporting plane. -/
theorem signed_cone_formula (P : PolytopeData u h) (f : E → ℝ)
    (hf : ∀ s : Set E, IsCompact s → IntegrableOn f s volume) :
    (∫ x in region u h, f x) =
    ∑ i, h i * ∫ z in onPlane u h i ⁻¹' region u h,
      ∫ t in Set.Ioc (0:ℝ) 1, t ^ (Module.finrank ℝ E - 1) * f (t • onPlane u h i z) := by
  let L := fun i => innerSL ℝ (u i)
  have hn (i : ι) : L i ≠ 0 := by
    have hu : L i (u i) = 1 := by
      change inner ℝ (u i) (u i) = 1
      rw [real_inner_self_eq_norm_sq, P.unit, one_pow]
    intro he
    rw [he] at hu
    exact zero_ne_one hu
  refine (integral_pyramid_sum volume L h P.compact P.feasible hn P.separate f hf).trans ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨e, he, hL, hm⟩ := normal_chart _ (P.unit i)
  have hi := integrableOn_pyramid volume L h P.compact f hf i
  have heq : faceSection L h i e = onPlane u h i ⁻¹' region u h := by
    ext z
    simp only [faceSection, he, onPlane, region, Set.mem_preimage, Set.mem_ofPred, L]
  rw [signed_pyramid L h i volume volume e hL hm f hi, heq]
  simp only [he, onPlane]

/-- Specialization to radial test functions. Each term is height divided
by dimension, times the unweighted face integral of the normalized ray average. -/
theorem radial_cone_formula (P : PolytopeData u h) (r : ℝ) (g : ℝ → ℝ)
    (hg : ∀ s : Set E, IsCompact s →
      IntegrableOn (fun x => g (r + ‖x‖^2)) s volume) :
    (∫ x in region u h, g (r + ‖x‖^2)) =
    ∑ i, (h i / (Module.finrank ℝ E : ℝ)) * ∫ z in onPlane u h i ⁻¹' region u h,
      coneAvg (Module.finrank ℝ E) g r (r + ‖onPlane u h i z‖^2) := by
  refine (signed_cone_formula P _ hg).trans ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨e, _⟩ := normal_chart _ (P.unit i)
  have hd : (Module.finrank ℝ E : ℝ) ≠ 0 := by
    rw [← finrank_height_chart e, Nat.cast_add, Nat.cast_one]
    positivity
  have hrad (x : E) (t : ℝ) : ray r (r + ‖x‖^2) t = r + ‖t • x‖^2 := by
    rw [ray, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    ring
  have hcone (x : E) : coneAvg (Module.finrank ℝ E) g r (r + ‖x‖^2) =
      (Module.finrank ℝ E : ℝ) *
      ∫ t in Set.Ioc (0:ℝ) 1, t ^ (Module.finrank ℝ E - 1) * g (r + ‖t • x‖^2) := by
    rw [coneAvg, intervalIntegral.integral_of_le zero_le_one, ← integral_const_mul]
    simp only [hrad, mul_assoc]
  simp_rw [hcone]
  rw [integral_const_mul, ← mul_assoc, div_mul_cancel₀ _ hd]

end ConwaySloane.Three
end
end
