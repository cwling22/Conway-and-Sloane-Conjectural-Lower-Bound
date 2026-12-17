module

public import ThreeTranslate
public import ThreeShiftS
public import ThreeAverage
public import ThreeRatio
public import ThreeBaryHeight
public import ThreeOrbits
public import ThreeOmitted

/-!
# Reindexing the translated averages

The radial average, edge statistic, and squared circumradius are independent
of the choice of representative. This allows a sum over faces with a new
site to be counted instead by the larger faces and their omitted vertices.
The signed geometric ratio then becomes a barycentric coordinate.
-/

@[expose] public section
noncomputable section

namespace ConwaySloane.Three.VF

variable {M : UnitMotif} {k : ℕ} {F G : VF M k}

theorem Translates.avg_eq (h : Translates F G) (L : ℝ) (g : ℝ → ℝ) :
    F.avg L g = G.avg L g := by
  rw [avg, avg, factor, factor, h.vol_eq]
  exact congrArg (_ * ·) (h.integral_eq fun y => g (L ^ 2 * y))

theorem Translates.sVal_eq (h : Translates F G) {L : ℝ} (hL : 0 < L) :
    F.sVal hL = G.sVal hL :=
  h.faceS_eq hL

theorem ratio_eq_bary (F : VF M k) (v : F.Next) {L : ℝ} (hL : 0 < L) :
    F.ratio (F.up v) = ((F.up v).simplex hL).l (point L v.val) :=
  mul_right_cancel₀ (F.footVec_pos v).ne' ((F.ratio_up v).trans (F.height_bary v hL))

private def avgFlag {L : ℝ} (hL : 0 < L) (g : ℝ → ℝ → ℝ → ℝ)
    (F : VF M k) (T : VF M (k+1)) : ℝ :=
  F.ratio T * T.avg L (coneAvg (3-k) (g (F.sVal hL) (L^2 * F.rad)) (L^2 * F.rad))

private theorem avgFlag_shift {L : ℝ} (hL : 0 < L) (g : ℝ → ℝ → ℝ → ℝ)
    (F F' : VF M k) (T T' : VF M (k+1)) (a : Shift)
    (hf : F'.B = F.B.image (shiftSite a)) (ht : T'.B = T.B.image (shiftSite a)) :
    avgFlag hL g F T = avgFlag hL g F' T' := by
  have hF : Translates F F' := ⟨a, hf⟩
  have hT : Translates T T' := ⟨a, ht⟩
  rw [avgFlag, avgFlag, ratio_shift a hf ht, hF.sVal_eq hL, hF.rad_eq, hT.avg_eq]

theorem ratio_down (T : VF M (k+1)) (v : ↥T.B) {L : ℝ} (hL : 0 < L) :
    (T.down v).ratio T = (T.simplex hL).l (point L v.val) := by
  obtain ⟨w, hw, he⟩ := T.down_up v
  have hr := (T.down v).ratio_eq_bary w hL
  rw [he, hw] at hr
  exact hr

/-- Count the signed averages first by the lower face, then by the
upper face. Each omitted vertex contributes its own barycentric weight. -/
theorem shift_avg_flags (M : UnitMotif) (k : ℕ) {L : ℝ} (hL : 0 < L)
    (g : ℝ → ℝ → ℝ → ℝ) :
    (∑ F : Rep M k, ∑ v : F.val.Next, F.val.ratio (F.val.up v) *
      (F.val.up v).avg L (coneAvg (3-k) (g (F.val.sVal hL) (L^2 * F.val.rad))
        (L^2 * F.val.rad))) =
    ∑ T : Rep M (k+1), ∑ v : ↥T.val.B, (T.val.simplex hL).l (point L v.val) *
      T.val.avg L (coneAvg (3-k) (g ((T.val.down v).sVal hL) (L^2 * (T.val.down v).rad))
        (L^2 * (T.val.down v).rad)) := by
  refine (sum_flags (M := M) (k := k) (avgFlag hL g) (avgFlag_shift hL g)).trans ?_
  refine Finset.sum_congr rfl fun T _ => Finset.sum_congr rfl fun v _ => ?_
  rw [avgFlag, T.val.ratio_down v hL]

end ConwaySloane.Three.VF
end
end
