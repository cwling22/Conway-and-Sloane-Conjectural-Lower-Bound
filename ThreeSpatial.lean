module

public import ThreeMoments
public import ThreeTransfer
public import ThreeCone
public import ThreeBall

/-!
# From a spatial cone law to the three required moments

The constant and linear tests give the first two identities. A sublevel
indicator gives the inverse moment inequality via the small-ball volume
bound. The cutoff can be chosen uniformly since there are finitely many
patches and their lower squared radii are strictly positive.
-/

@[expose] public section
noncomputable section

open MeasureTheory

namespace ConwaySloane.Three

/-- Cone disintegration for test functions with two continuous branches
and one possible discontinuity. -/
def SpatialLaw (M : UnitMotif) (L : ℝ) {n : ℕ} (E : Fin n → Patch 1) : Prop :=
  ∀ g : ℝ → ℝ, (∃ (d : ℝ) (u v : ℝ → ℝ), Continuous u ∧ Continuous v ∧
    ∀ z, g z = if z ≤ d then u z else v z) →
    (∫ x in cube 3, g (L ^ 2 * periodicError M x)) =
      ∑ i, ∫ y, coneAvg 3 g 0 y ∂(E i).μ

variable {M : UnitMotif} {L : ℝ} {n : ℕ} {E : Fin n → Patch 1}

/-- Finite intersections of positive cutoff intervals admit a common
positive lower endpoint. This also applies to an empty family. -/
private theorem patch_cutoff (E : Fin n → Patch 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i, δ ≤ (E i).T.r := by
  suffices ∀ s : Finset (Fin n), ∃ δ : ℝ, 0 < δ ∧ ∀ i ∈ s, δ ≤ (E i).T.r by
    obtain ⟨δ, hd, he⟩ := this Finset.univ
    exact ⟨δ, hd, fun i => he i (Finset.mem_univ _)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨1, zero_lt_one, by simp⟩
  | @insert j s _ ih =>
    obtain ⟨δ, hd, he⟩ := ih
    refine ⟨min δ (E j).T.r, lt_min hd (E j).pos, ?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (he i hi)

/-- Sublevel mass in a single cone below its boundary radii. -/
private theorem patch_ball (P : Patch 1) {δ : ℝ} (hd : 0 < δ) (hp : δ ≤ P.T.r) :
    (∫ y, coneAvg 3 (fun z => if z ≤ δ then (1:ℝ) else 0) 0 y ∂P.μ) =
      δ ^ (3/2 : ℝ) * P.inverse := by
  rw [Patch.inverse, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [P.support] with y hy
  simpa only [coneAvg, ray, Nat.cast_ofNat, Nat.reduceSub] using! cone_ball hd (hp.trans hy.1)

theorem spatial_moments (hL : 0 < L) (h : SpatialLaw M L E) :
    (∑ i, (E i).mass = 1) ∧
    (∑ i, (E i).first = (5/3) * (L^2 * spatialJ M)) ∧
    (∑ i, (E i).inverse ≤ ((M.sites.card:ℝ)/L^3) * (4*Real.pi/3)) := by
  refine ⟨?_, ?_, ?_⟩
  · have hm := h (fun _ => 1)
      ⟨0, fun _ => 1, fun _ => 1, continuous_const, continuous_const, by simp⟩
    have hc (y : ℝ) : coneAvg 3 (fun _ => 1) 0 y = 1 := by
      simpa only [coneAvg, Nat.cast_ofNat, Nat.reduceSub] using cone_mass
    simp_rw [hc] at hm
    rw [setIntegral_const, measureReal_def, volume_cube, ENNReal.toReal_one, one_smul] at hm
    exact hm.symm
  · have hm := h (fun z => z) ⟨0, id, id, continuous_id, continuous_id, by simp⟩
    have hc (y : ℝ) : coneAvg 3 (fun z => z) 0 y = (3/5) * y := by
      simpa only [coneAvg, ray, Nat.cast_ofNat, Nat.reduceSub] using cone_y y
    calc
      _ = (5/3) * (∑ i, ∫ y, coneAvg 3 (fun z => z) 0 y ∂(E i).μ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro i _
        simp_rw [hc]
        rw [Patch.first, integral_const_mul]
        ring
      _ = _ := by rw [← hm, integral_const_mul, spatialJ]
  · obtain ⟨δ, hd, he⟩ := patch_cutoff E
    have hm := h (fun z => if z ≤ δ then 1 else 0)
      ⟨δ, fun _ => 1, fun _ => 0, continuous_const, continuous_const, fun _ => rfl⟩
    have hi := periodic_ball_bound M hL hd
    rw [hm] at hi
    simp_rw [fun i => patch_ball (E i) hd (he i), ← Finset.mul_sum] at hi
    rw [mul_comm _ (δ ^ (3/2 : ℝ))] at hi
    exact le_of_mul_le_mul_left hi (Real.rpow_pos_of_pos hd _)

end ConwaySloane.Three

end
end
