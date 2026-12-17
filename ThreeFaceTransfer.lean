module

public import ThreeChartFace
public import ThreeSeparation
public import ThreeAverageShift

/-!
# Signed transfer for the actual periodic faces

Start in the flat orthogonal to the simplex and integrate over its dual
polytope. The measure on each facet is its intrinsic Euclidean volume.
The ratio of the two normalization factors converts the signed height
divided by dimension into a signed barycentric coordinate.
-/

@[expose] public section
noncomputable section

open MeasureTheory

namespace ConwaySloane.Three.VF

variable {M : UnitMotif} {k : ℕ}

private theorem factor_height (F : VF M k) (v : F.Next) (hk : k < 3) :
    F.factor * (F.height v / ((3-k : ℕ) : ℝ)) = F.ratio (F.up v) * (F.up v).factor := by
  rw [← F.ratio_up v, factor, factor]
  have hv := F.volume_up v
  interval_cases k <;> norm_num [Nat.choose] at hv ⊢
  · linear_combination F.ratio (F.up v) * hv / 3
  · linear_combination F.ratio (F.up v) * hv / 6
  · linear_combination F.ratio (F.up v) * hv / 3

private theorem scale_cone (d : ℕ) (g : ℝ → ℝ) (L r y : ℝ) :
    coneAvg d (fun x => g (L^2 * x)) r y = coneAvg d g (L^2 * r) (L^2 * y) := by
  have he (t : ℝ) : L^2 * ray r y t = ray (L^2 * r) (L^2 * y) t := by unfold ray; ring
  simp only [coneAvg, he]

private theorem radial_integrable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (L r : ℝ) (g : ℝ → ℝ)
    (hg : ∃ (d : ℝ) (u v : ℝ → ℝ), ContinuousOn u (Set.Ici (L^2*r)) ∧
      ContinuousOn v (Set.Ici (L^2*r)) ∧ ∀ z, g z = if z ≤ d then u z else v z)
    (s : Set E) (hs : IsCompact s) :
    IntegrableOn (fun x => g (L^2 * (r + ‖x‖^2))) s volume := by
  obtain ⟨d,u,v,hu,hv,he⟩ := hg
  let f (x : E) := L^2 * (r + ‖x‖^2)
  have hc : Continuous f := by unfold f; fun_prop
  have hm : Set.MapsTo f s (Set.Ici (L^2*r)) := fun x _ =>
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) (sq_nonneg _)
  have hi {w : ℝ → ℝ} (hw : ContinuousOn w (Set.Ici (L^2*r))) :
      Integrable (w ∘ f) (volume.restrict s) :=
    (hw.comp hc.continuousOn hm).integrableOn_compact hs
  have ht : MeasurableSet {x | f x ≤ d} := (isClosed_le hc continuous_const).measurableSet
  have hh : (fun x => g (f x)) = {x | f x ≤ d}.piecewise (u ∘ f) (v ∘ f) :=
    funext fun x => he (f x)
  change Integrable (fun x => g (f x)) _
  rw [hh]
  exact Integrable.piecewise ht.nullMeasurableSet (hi hu).integrableOn (hi hv).integrableOn

theorem avg_cones (F : VF M k) (hk : k < 3) (L : ℝ) (g : ℝ → ℝ)
    (hg : ∃ (d : ℝ) (u v : ℝ → ℝ), ContinuousOn u (Set.Ici (L^2 * F.rad)) ∧
      ContinuousOn v (Set.Ici (L^2 * F.rad)) ∧ ∀ z, g z = if z ≤ d then u z else v z) :
    F.avg L g = ∑ v : F.Next, F.ratio (F.up v) *
      (F.up v).avg L (coneAvg (3-k) g (L^2 * F.rad)) := by
  have : Nonempty F.Next := F.next_nonempty hk
  have hi := radial_cone_formula F.dual_polytope F.rad (fun x => g (L^2 * x))
    (radial_integrable L F.rad g hg)
  rw [F.dim_space] at hi
  rw [avg, weight, integral_isometry_restrict _ F.isometry_shift F.dim_space
    F.dual_subset_range, ← F.dual_region]
  have hr (z : F.space) : F.level L (F.o + z.val) = L^2 * (F.rad + ‖z‖^2) := by
    rw [level, add_sub_cancel_left]; rfl
  simp_rw [hr]
  rw [hi, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp_rw [scale_cone]
  rw [F.integral_plane v L (coneAvg (3-k) g (L^2 * F.rad)), ← mul_assoc,
    F.factor_height v hk, avg, mul_assoc]

theorem sum_avg_cones (M : UnitMotif) (k : ℕ) (hk : k < 3) {L : ℝ} (hL : 0 < L)
    (g : ℝ → ℝ → ℝ → ℝ)
    (hg : ∀ F : VF M k, ∃ (d : ℝ) (u v : ℝ → ℝ),
      ContinuousOn u (Set.Ici (L^2 * F.rad)) ∧ ContinuousOn v (Set.Ici (L^2 * F.rad)) ∧
      ∀ z, g (F.sVal hL) (L^2 * F.rad) z = if z ≤ d then u z else v z) :
    (∑ F : Rep M k, F.val.testAvg hL g) =
    ∑ T : Rep M (k+1), ∑ v : ↥T.val.B, (T.val.simplex hL).l (point L v.val) *
      T.val.avg L (coneAvg (3-k) (g ((T.val.down v).sVal hL) (L^2 * (T.val.down v).rad))
        (L^2 * (T.val.down v).rad)) := by
  refine Eq.trans ?_ (shift_avg_flags M k hL g)
  exact Finset.sum_congr rfl fun F _ => F.val.avg_cones hk L _ (hg F.val)

end ConwaySloane.Three.VF
end
end
