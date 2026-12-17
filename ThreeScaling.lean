module

public import ThreePeriodic
import Mathlib.Algebra.Order.Round

/-!
# Attainment and rescaling of the periodic distortion

For each representative, rounding the three displacement coordinates gives
a closest translate. Minimizing over the finite motif then gives a closest
site. This makes the zero set countable and permits the positive rescaling
used in Section 5.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter

namespace ConwaySloane.Three

/-- Total squared error integrated over one period. -/
def spatialJ (M : UnitMotif) := ∫ x in cube 3, periodicError M x

/-- Every point has a nearest site among the integer translates of the motif. -/
theorem periodicError_attained (M : UnitMotif) (x : Point 3) :
    ∃ p : M.Index, periodicError M x = sqDist x (M.site p) := by
  let nearest (y : Point 3) : Point 3 := fun j => y j + (round (x j - y j) : ℝ)
  obtain ⟨y, hy, hmin⟩ :=
    M.sites.exists_min_image (fun z => sqDist x (nearest z)) M.nonempty
  let p : M.Index := (⟨y, hy⟩, fun j => round (x j - y j))
  refine ⟨p, le_antisymm (periodicError_le M x p) ?_⟩
  have : Nonempty M.Index := ⟨p⟩
  apply le_ciInf
  intro q
  refine (hmin q.1.val q.1.property).trans ?_
  apply Finset.sum_le_sum
  intro j _
  simp only [nearest, UnitMotif.site, sub_add_eq_sub_sub]
  exact sq_le_sq.mpr (round_le _ _)

/-- The periodic error vanishes exactly on the countable set of sites. -/
theorem periodicError_eq_zero_iff (M : UnitMotif) (x : Point 3) :
    periodicError M x = 0 ↔ x ∈ Set.range M.site := by
  constructor
  · intro hx
    obtain ⟨p, hp⟩ := periodicError_attained M x
    have hz : ∑ j, (x j - M.site p j) ^ 2 = 0 := hp.symm.trans hx
    refine ⟨p, funext fun j => ?_⟩
    have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hz j
      (Finset.mem_univ _)
    exact (sub_eq_zero.mp (sq_eq_zero_iff.mp hj)).symm
  · rintro ⟨p, rfl⟩
    exact le_antisymm ((periodicError_le M _ p).trans (by simp [sqDist]))
      (periodicError_nonneg M _)

/-- Removing the sites leaves a set of full volume on which the error is positive. -/
theorem spatialJ_pos (M : UnitMotif) : 0 < spatialJ M := by
  apply (setIntegral_pos_iff_support_of_nonneg_ae
    (Eventually.of_forall (periodicError_nonneg M)) (integrable_periodicError M)).mpr
  have hs : Function.support (periodicError M) ∩ cube 3 = cube 3 \ Set.range M.site := by
    ext x
    simp only [Set.mem_inter_iff, Function.mem_support, ne_eq, periodicError_eq_zero_iff,
      Set.mem_sdiff, and_comm]
  rw [hs, measure_sdiff_null ((Set.countable_range M.site).measure_zero volume), volume_cube]
  exact zero_lt_one

/-- Choose the length scale giving the prescribed distortion. The resulting
density factor preserves the total scale-invariant coefficient. -/
theorem choose_scale (M : UnitMotif) :
    ∃ L : ℝ, 0 < L ∧ L^2 * spatialJ M = 3/5 * (43/36) ∧
      ((M.sites.card : ℝ) / L^3) ^ (2 / (3 : ℝ)) * (3/5 * (43/36)) = periodicQ M := by
  have hJ := spatialJ_pos M
  let L : ℝ := Real.sqrt (3/5 * (43/36) / spatialJ M)
  have hL : 0 < L := by unfold L; positivity
  have hscale : L^2 * spatialJ M = 3/5 * (43/36) := by
    unfold L
    rw [Real.sq_sqrt (by positivity), div_mul_cancel₀ _ hJ.ne']
  refine ⟨L, hL, hscale, ?_⟩
  have hpow : (L^3) ^ (2 / (3 : ℝ)) = L^2 := by
    rw [← Real.rpow_natCast_mul hL.le]
    norm_num
  rw [Real.div_rpow (by positivity) (by positivity), hpow, ← hscale,
    ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ hL.ne')]
  rfl

end ConwaySloane.Three
end
end
