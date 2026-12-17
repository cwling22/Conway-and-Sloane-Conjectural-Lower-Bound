module

public import ThreeCircum

/-!
# Scaled simplices of periodic faces

The circumcenter in Euclidean space has affine coordinates on the
enumerated vertices. We transfer these signed coefficients to the scaled
sites, where the comparison inequalities use coordinate sums.
-/

@[expose] public section
noncomputable section

namespace ConwaySloane.Three.VF

variable {M : UnitMotif} {k : ℕ}

def point (L : ℝ) (p : M.Index) : Point 3 := L • M.site p

theorem point_inj {L : ℝ} (hL : 0 < L) : Function.Injective (point (M := M) L) :=
  (smul_right_injective (Point 3) hL.ne').comp M.site_injective

theorem rad_pos (F : VF M (k+1)) : 0 < F.rad :=
  pow_pos F.geom.circumradius_pos _

theorem scaled_weights (F : VF M k) {L : ℝ} (hL : 0 < L) :
    ∃ l : Point 3 → ℝ, (∑ v ∈ F.B.image (point L), l v) = 1 ∧
      ∀ j, (∑ v ∈ F.B.image (point L), l v * v j) = (L • WithLp.ofLp F.o) j := by
  obtain ⟨w, hw, ho⟩ :=
    eq_affineCombination_of_mem_affineSpan_of_fintype F.geom.circumcenter_mem_affineSpan
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hw] at ho
  let p (i : Fin (k+1)) := point L (F.enum i).val
  have hp : Function.Injective p :=
    (point_inj hL).comp (Subtype.coe_injective.comp F.enum.injective)
  have he : F.B.image (point L) = Finset.univ.image p := by
    ext x
    constructor
    · intro hx
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨i, hi⟩ := F.enum.surjective ⟨q, hq⟩
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, by simp [p, hi]⟩
    · intro hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_image_of_mem _ (F.enum i).property
  rw [he]
  refine ⟨Function.extend p w 0, ?_, ?_⟩
  · rw [Finset.sum_image hp.injOn]
    simpa only [hp.extend_apply] using hw
  · intro j
    rw [Finset.sum_image hp.injOn, o, ho, WithLp.ofLp_sum, Finset.smul_sum,
      Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [hp.extend_apply, WithLp.ofLp_smul]
    change w i * (L * M.site (F.enum i) j) = L * (w i * M.site (F.enum i) j)
    ring

theorem scaled_radius (F : VF M k) (L : ℝ) :
    ∀ v ∈ F.B.image (point L), sqDist v (L • WithLp.ofLp F.o) = L^2 * F.rad := by
  intro v hv
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hv
  have hm : M.vec q ∈ Set.range F.geom.points := by
    rw [F.geom_range]
    exact ⟨q, hq, rfl⟩
  obtain ⟨i, hi⟩ := hm
  have he : dist (M.vec q) F.o = F.geom.circumradius := by
    rw [← hi]
    exact F.geom.dist_circumcenter_eq_circumradius i
  rw [rad, ← he, EuclideanSpace.dist_sq_eq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Real.dist_eq]
  change (L * M.site q j - L * WithLp.ofLp F.o j)^2 =
    L^2 * |M.site q j - WithLp.ofLp F.o j|^2
  rw [sq_abs, ← mul_pow, mul_sub]

/-- The scaled simplex with signed barycentric coordinates of its circumcenter. -/
def simplex (F : VF M k) {L : ℝ} (hL : 0 < L) : Simplex k where
  B := F.B.image (point L)
  o := L • WithLp.ofLp F.o
  l := (scaled_weights F hL).choose
  r := L^2 * F.rad
  card := by rw [Finset.card_image_of_injective _ (point_inj hL), F.card]
  unit := (scaled_weights F hL).choose_spec.1
  bar := (scaled_weights F hL).choose_spec.2
  rad := scaled_radius F L

@[simp] theorem simplex_B (F : VF M k) {L : ℝ} (hL : 0 < L) :
    (F.simplex hL).B = F.B.image (point L) := rfl

@[simp] theorem simplex_r (F : VF M k) {L : ℝ} (hL : 0 < L) :
    (F.simplex hL).r = L^2 * F.rad := rfl

@[simp] theorem simplex_o (F : VF M k) {L : ℝ} (hL : 0 < L) :
    (F.simplex hL).o = L • WithLp.ofLp F.o := rfl

end ConwaySloane.Three.VF
end
end
