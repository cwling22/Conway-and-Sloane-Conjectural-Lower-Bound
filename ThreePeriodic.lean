module

public import DimensionThree

/-!
# From a periodic lower bound to the uniform cube in dimension three

This is the forward implication of Section 2 of *An angle-sum bound for
quantization in three dimensions*. Repeating every codebook with period
ℤ³ can only decrease the distortion. Taking fractional parts and removing
duplicates can only decrease the number of sites per unit period.

The spatial coefficient `periodicQ` uses total squared error per vector.
The earlier `nsm` and `G` divide the distortion by the dimension.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter

namespace ConwaySloane.Three

/-- Distinct representatives in the half-open fundamental cube [0,1)³. -/
structure UnitMotif where
  sites : Finset (Point 3)
  nonempty : sites.Nonempty
  inCube : ∀ y ∈ sites, ∀ j, y j ∈ Set.Ico (0 : ℝ) 1

/-- Canonical representative modulo ℤ³. -/
def representative (y : Point 3) : Point 3 := fun j => Int.fract (y j)

/-- Each translation class of sites contributes a single representative. -/
def periodize (C : Codebook 3) : UnitMotif where
  sites := C.sites.image representative
  nonempty := C.nonempty.image _
  inCube := by
    intro y hy j
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hy
    exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩

theorem periodize_card_le (C : Codebook 3) :
    (periodize C).sites.card ≤ C.sites.card :=
  Finset.card_image_le

/-- A representative together with its integer shift identifies a site. -/
abbrev UnitMotif.Index (M : UnitMotif) := ↥M.sites × (Fin 3 → ℤ)

def UnitMotif.site (M : UnitMotif) (p : M.Index) : Point 3 :=
  fun j => p.1.val j + (p.2 j : ℝ)

theorem UnitMotif.representative_site (M : UnitMotif) (p : M.Index) :
    representative (M.site p) = p.1.val := by
  ext j
  rw [representative, UnitMotif.site, Int.fract_add_intCast]
  exact Int.fract_eq_self.mpr (M.inCube _ p.1.property j)

/-- Different representatives and shifts never give coincident sites. -/
theorem UnitMotif.site_injective (M : UnitMotif) : Function.Injective M.site := by
  intro p q hpq
  have he : p.1.val = q.1.val := by
    rw [← M.representative_site p, ← M.representative_site q, hpq]
  refine Prod.ext (Subtype.ext he) ?_
  ext j
  have h := congrFun hpq j
  simp only [UnitMotif.site, he, add_right_inj] at h
  exact_mod_cast h

/-- Every original site appears among the translates, even outside the cube. -/
theorem original_site_mem (C : Codebook 3) {y : Point 3} (hy : y ∈ C.sites) :
    ∃ p : (periodize C).Index, (periodize C).site p = y := by
  have hm : representative y ∈ (periodize C).sites := Finset.mem_image_of_mem _ hy
  exact ⟨(⟨representative y, hm⟩, fun j => ⌊y j⌋), funext fun j => Int.fract_add_floor (y j)⟩

/-- Pointwise squared error using all integer translates of every site. -/
def periodicError (M : UnitMotif) (x : Point 3) : ℝ := ⨅ p : M.Index, sqDist x (M.site p)

/-- The period has unit volume, so the intensity equals the motif size. -/
def periodicQ (M : UnitMotif) : ℝ :=
  (M.sites.card : ℝ) ^ (2 / (3 : ℝ)) * ∫ x in cube 3, periodicError M x

theorem periodicError_nonneg (M : UnitMotif) (x : Point 3) : 0 ≤ periodicError M x := by
  have : Nonempty M.sites := M.nonempty.to_subtype
  exact le_ciInf fun _ => sqDist_nonneg _ _

theorem periodicError_le (M : UnitMotif) (x : Point 3) (p : M.Index) :
    periodicError M x ≤ sqDist x (M.site p) :=
  ciInf_le (f := fun q : M.Index => sqDist x (M.site q))
    ⟨0, by rintro _ ⟨q, rfl⟩; exact sqDist_nonneg _ _⟩ p

theorem measurable_periodicError (M : UnitMotif) : Measurable (periodicError M) := by
  apply Measurable.iInf (f := fun p : M.Index => fun x => sqDist x (M.site p))
  intro p
  apply Continuous.measurable
  exact continuous_finsetSum _ fun j _ => ((continuous_apply j).sub continuous_const).pow 2

/-- A single fixed periodic site supplies an integrable majorant on the cube. -/
theorem integrable_periodicError (M : UnitMotif) :
    IntegrableOn (periodicError M) (cube 3) := by
  obtain ⟨y, hy⟩ := M.nonempty
  let p : M.Index := (⟨y, hy⟩, 0)
  have hc : Continuous (fun x => sqDist x (M.site p)) :=
    continuous_finsetSum _ fun j _ => ((continuous_apply j).sub continuous_const).pow 2
  have hi : IntegrableOn (fun x => sqDist x (M.site p)) (cube 3) := hc.integrableOn_Icc
  apply Integrable.mono' hi (measurable_periodicError M).aestronglyMeasurable
  refine Eventually.of_forall fun x => ?_
  rw [Real.norm_of_nonneg (periodicError_nonneg M x)]
  exact periodicError_le M x p

theorem periodicError_periodize_le (C : Codebook 3) (x : Point 3) :
    periodicError (periodize C) x ≤ error C x := by
  apply Finset.le_inf'
  intro y hy
  obtain ⟨p, rfl⟩ := original_site_mem C hy
  exact periodicError_le _ _ p

/-- Both the density factor and the integrated squared distance decrease weakly. -/
theorem periodicQ_periodize_le (C : Codebook 3) :
    periodicQ (periodize C) ≤ 3 * nsm C := by
  have hcount := Real.rpow_le_rpow (Nat.cast_nonneg (α := ℝ) _)
    (Nat.cast_le.mpr (periodize_card_le C)) (by norm_num : (0 : ℝ) ≤ 2 / 3)
  have hint := integral_mono (integrable_periodicError (periodize C)) (integrable_error C)
    (periodicError_periodize_le C)
  refine (mul_le_mul hcount hint (integral_nonneg (periodicError_nonneg _))
    (Real.rpow_nonneg (Nat.cast_nonneg _) _)).trans_eq ?_
  simp only [nsm, mse, Nat.cast_ofNat]
  ring

theorem codebook_bound_of_periodic {b : ℝ} (h : ∀ M : UnitMotif, b ≤ periodicQ M)
    (C : Codebook 3) : b ≤ 3 * nsm C :=
  (h (periodize C)).trans (periodicQ_periodize_le C)

/-- A uniform per-vector lower bound passes to the unrestricted cube infimum. -/
theorem G_bound_of_periodic {b : ℝ} (h : ∀ M : UnitMotif, b ≤ periodicQ M) :
    b ≤ 3 * G 3 := by
  apply (div_le_iff₀' (by norm_num : (0 : ℝ) < 3)).mp
  apply (le_G_iff _).mpr
  intro C
  exact (div_le_iff₀' (by norm_num : (0 : ℝ) < 3)).mpr (codebook_bound_of_periodic h C)

end ConwaySloane.Three
end
end
