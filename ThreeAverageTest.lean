module

public import ThreePatch
public import ThreeSiteAverage

/-!
# Evaluation of radial tests against a face measure

The positive scaled circumradius keeps the entire range of the test
inside the domain of its two continuous branches.
-/

@[expose] public section
noncomputable section

open MeasureTheory

namespace ConwaySloane.Three.VF

variable {M : UnitMotif} {k : ℕ}

theorem regular_test (F : VF M (k+1)) {L : ℝ} (hL : 0 < L)
    (g : ℝ → ℝ → ℝ → ℝ) (hg : RadialTest g) :
    ∃ (d : ℝ) (u v : ℝ → ℝ),
      ContinuousOn u (Set.Ici (L^2 * F.rad)) ∧ ContinuousOn v (Set.Ici (L^2 * F.rad)) ∧
      ∀ z, g (F.sVal hL) (L^2 * F.rad) z = if z ≤ d then u z else v z := by
  obtain ⟨d, u, v, hu, hv, he⟩ := hg (F.sVal hL) (L^2 * F.rad)
  have hs : Set.Ici (L^2 * F.rad) ⊆ Set.Ioi 0 :=
    fun _ hz => (mul_pos (pow_pos hL 2) F.rad_pos).trans_le hz
  exact ⟨d, u, v, hu.mono hs, hv.mono hs, he⟩

theorem patch_test_integrable (F : VF M (k+1)) {L : ℝ} (hL : 0 < L)
    (g : ℝ → ℝ → ℝ → ℝ) (hg : RadialTest g) :
    Integrable (g (F.sVal hL) (L^2 * F.rad)) (F.patch hL).μ := by
  obtain ⟨d, u, v, hu, hv, he⟩ := F.regular_test hL g hg
  let P := F.patch hL
  have branch {w : ℝ → ℝ} (hw : ContinuousOn w (Set.Ici (L^2 * F.rad))) :
      Integrable w P.μ := by
    have hc : ContinuousOn w (Set.Icc P.T.r P.upper) := hw.mono Set.Icc_subset_Ici_self
    have hi : IntegrableOn w (Set.Icc P.T.r P.upper) P.μ := hc.integrableOn_Icc
    unfold IntegrableOn at hi
    rwa [Measure.restrict_eq_self_of_ae_mem P.support] at hi
  have heq : g (F.sVal hL) (L^2 * F.rad) = (Set.Iic d).piecewise u v := funext he
  rw [heq]
  exact Integrable.piecewise measurableSet_Iic.nullMeasurableSet
    (branch hu).integrableOn (branch hv).integrableOn

theorem testAvg_patch (F : VF M (k+1)) {L : ℝ} (hL : 0 < L)
    (g : ℝ → ℝ → ℝ → ℝ) (hg : RadialTest g) :
    F.testAvg hL g = (F.patch hL).eval g :=
  F.avg_patch_ae hL _ (F.patch_test_integrable hL g hg).aestronglyMeasurable

end ConwaySloane.Three.VF
end
end
