module

public import ThreeScaling
public import ThreeTiles
public import ThreeVolume

/-!
# A uniform small-ball estimate for periodic motifs

The sublevel set of the periodic squared error is covered by the integer
translates of one ball for each representative. Within the unit cube
each family covers at most the volume of one ball.
-/

@[expose] public section
noncomputable section

open MeasureTheory

namespace ConwaySloane.Three

/-- At scale L the fraction of points with squared error at most δ is
bounded by the site density times the volume of a ball of radius √δ. -/
theorem periodic_ball_bound (M : UnitMotif) {L δ : ℝ} (hL : 0 < L) (hd : 0 < δ) :
    (∫ x in cube 3, if L^2 * periodicError M x ≤ δ then (1:ℝ) else 0) ≤
      ((M.sites.card : ℝ) / L^3) * (4 * Real.pi / 3) * δ ^ (3/2 : ℝ) := by
  let S := {x : Point 3 | L^2 * periodicError M x ≤ δ}
  let B (p : Point 3) := {x : Point 3 | L^2 * sqDist x p ≤ δ}
  let T (p : Point 3) := cube 3 ∩ {x : Point 3 |
    ∃ z : Fin 3 → ℤ, (fun j => x j - (z j : ℝ)) ∈ B p}
  have hS : MeasurableSet S := measurableSet_le
    (measurable_const.mul (measurable_periodicError M)) measurable_const
  have hB (p : Point 3) : MeasurableSet (B p) := by
    have hc : Continuous (fun x => sqDist x p) :=
      continuous_finsetSum _ fun j _ => ((continuous_apply j).sub continuous_const).pow 2
    exact measurableSet_le (measurable_const.mul hc.measurable) measurable_const
  have hcov : S ∩ cube 3 ⊆ ⋃ p ∈ M.sites, T p := by
    rintro x ⟨hx, hcube⟩
    obtain ⟨p, hp⟩ := periodicError_attained M x
    refine Set.mem_iUnion₂.mpr ⟨p.1.val, p.1.property, hcube, p.2, ?_⟩
    have he : sqDist (fun j => x j - (p.2 j : ℝ)) p.1.val = sqDist x (M.site p) := by
      unfold sqDist UnitMotif.site
      apply Finset.sum_congr rfl
      intro j _
      ring
    change L^2 * sqDist _ _ ≤ δ
    rwa [he, ← hp]
  have hfin : volume (⋃ p ∈ M.sites, T p) ≠ ⊤ := by
    have hsub : (⋃ p ∈ M.sites, T p) ⊆ cube 3 :=
      Set.iUnion₂_subset fun _ _ => Set.inter_subset_left
    exact (lt_of_le_of_lt (measure_mono hsub) (by rw [volume_cube]; simp)).ne
  have hif : (fun x => if L^2 * periodicError M x ≤ δ then (1:ℝ) else 0) =
      S.indicator (1 : Point 3 → ℝ) := by
    ext x
    by_cases h : L^2 * periodicError M x ≤ δ <;> simp [Set.indicator, S, h]
  rw [hif, integral_indicator_one hS, measureReal_restrict_apply hS]
  calc
    _ ≤ volume.real (⋃ p ∈ M.sites, T p) := measureReal_mono hcov hfin
    _ ≤ ∑ p ∈ M.sites, volume.real (T p) := measureReal_biUnion_finset_le M.sites T
    _ ≤ ∑ _p ∈ M.sites, (4 * Real.pi / 3) * δ ^ (3/2 : ℝ) / L^3 := by
      refine Finset.sum_le_sum fun p _ => ?_
      exact (ENNReal.toReal_mono (ball_finite hL hd p)
        (translated_union_le (B p) (hB p))).trans_eq (ball_volume hL hd p)
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      ring

end ConwaySloane.Three
end
end
