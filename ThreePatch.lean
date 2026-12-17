module

public import ThreeAverage

/-!
# Weighted patches of squared radii

Each face gives a finite measure of squared distances by pushing its
intrinsic volume forward and multiplying by the simplex factor.
A tetrahedron has a singleton dual carrying unit counting mass.
-/

@[expose] public section
noncomputable section

open MeasureTheory

namespace ConwaySloane.Three.VF

variable {M : UnitMotif} {k : ℕ}

theorem factor_nonneg (F : VF M k) : 0 ≤ F.factor :=
  div_nonneg F.geom.volume_pos.le (Nat.cast_nonneg _)

theorem level_continuous (F : VF M k) (L : ℝ) : Continuous (F.level L) := by
  unfold level
  fun_prop

theorem level_bounds (F : VF M k) (L : ℝ) :
    ∃ b, ∀ᵐ y ∂(F.weight.map (F.level L)), y ∈ Set.Icc (L^2 * F.rad) b := by
  obtain ⟨z, _, hz⟩ := F.dual_compact.exists_isMaxOn F.dual_nonempty
    (F.level_continuous L).continuousOn
  refine ⟨F.level L z, (ae_map_iff (F.level_continuous L).aemeasurable measurableSet_Icc).mpr ?_⟩
  filter_upwards [ae_restrict_mem F.dual_compact.measurableSet] with x hx
  exact ⟨mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) (sq_nonneg _), hz hx⟩

def patch (F : VF M (k+1)) {L : ℝ} (hL : 0 < L) : Patch (k+1) where
  T := F.simplex hL
  μ := ENNReal.ofReal F.factor • F.weight.map (F.level L)
  finite := by
    have := F.weight.isFiniteMeasure_map (F.level L)
    constructor
    rw [smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  pos := mul_pos (pow_pos hL _) F.rad_pos
  upper := (F.level_bounds L).choose
  support := Measure.ae_smul_measure (F.level_bounds L).choose_spec _

@[simp] theorem patch_T (F : VF M (k+1)) {L : ℝ} (hL : 0 < L) :
    (F.patch hL).T = F.simplex hL := rfl

theorem patch_measure (F : VF M (k+1)) {L : ℝ} (hL : 0 < L) :
    (F.patch hL).μ = ENNReal.ofReal F.factor • F.weight.map (F.level L) := rfl

theorem avg_patch_ae (F : VF M (k+1)) {L : ℝ} (hL : 0 < L) (g : ℝ → ℝ)
    (hg : AEStronglyMeasurable g (F.patch hL).μ) :
    F.avg L g = ∫ y, g y ∂(F.patch hL).μ := by
  rw [avg, patch_measure, integral_smul_measure, ENNReal.toReal_ofReal F.factor_nonneg,
    smul_eq_mul]
  by_cases h : F.factor = 0
  · simp [h]
  have hc : ENNReal.ofReal F.factor ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (lt_of_le_of_ne F.factor_nonneg (Ne.symm h))).ne'
  have hg' : AEStronglyMeasurable g (F.weight.map (F.level L)) :=
    ⟨_, hg.stronglyMeasurable_mk, (Measure.ae_ennreal_smul_measure_iff hc).mp hg.ae_eq_mk⟩
  rw [integral_map (F.level_continuous L).aemeasurable hg']

theorem avg_patch (F : VF M (k+1)) {L : ℝ} (hL : 0 < L) (g : ℝ → ℝ)
    (hg : Measurable g) :
    F.avg L g = ∫ y, g y ∂(F.patch hL).μ :=
  F.avg_patch_ae hL g hg.aestronglyMeasurable

def vertex (F : VF M 3) {L : ℝ} (hL : 0 < L) : VertexPatch where
  T := F.simplex hL
  pos := mul_pos (pow_pos hL _) F.rad_pos
  weight := F.factor
  nonneg := F.factor_nonneg

@[simp] theorem vertex_T (F : VF M 3) {L : ℝ} (hL : 0 < L) :
    (F.vertex hL).T = F.simplex hL := rfl

@[simp] theorem vertex_weight (F : VF M 3) {L : ℝ} (hL : 0 < L) :
    (F.vertex hL).weight = F.factor := rfl

theorem dual_vertex (F : VF M 3) : F.dual = {F.o} := by
  have he : F.space = ⊥ := Submodule.finrank_eq_zero.mp F.dim_space
  have hx {x : Vec} (h : x ∈ F.dual) : x = F.o := by
    have hm := F.dual_in_space h
    rw [he, Submodule.mem_bot, sub_eq_zero] at hm
    exact hm
  obtain ⟨x, h⟩ := F.dual_nonempty
  exact Set.Subset.antisymm (fun _ hy => hx hy) (Set.singleton_subset_iff.mpr (hx h ▸ h))

theorem weight_vertex (F : VF M 3) : F.weight = Measure.dirac F.o := by
  rw [weight, F.dual_vertex, Nat.sub_self, Measure.euclideanHausdorffMeasure_zero,
    Measure.restrict_singleton, Measure.hausdorffMeasure_zero_singleton, one_smul]

theorem avg_vertex (F : VF M 3) {L : ℝ} (hL : 0 < L) (g : ℝ → ℝ) :
    F.avg L g = (F.vertex hL).weight * g (L^2 * F.rad) := by
  rw [avg, F.weight_vertex, integral_dirac, vertex_weight]
  simp [level]

end ConwaySloane.Three.VF
end
end
