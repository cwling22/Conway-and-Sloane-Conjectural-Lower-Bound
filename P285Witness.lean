module

public import P285Lens
public import P285Omission

/-!
# Omitted sites and their witnesses

The two summands of the index type label the retained sites and the
omitted sites respectively. The witness map may be many-to-one.
-/

@[expose] public section
noncomputable section

open MeasureTheory Finset
open scoped Classical
namespace ConwaySloane.Paper285

local notation "ℰ" => EuclideanSpace ℝ (Fin 3)

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
    (x : ι → ℰ) (y : κ → ℰ) (w : κ → ι)

private theorem seen_indicator (r : ℝ) (q : ℰ) :
      ((ballIndices x r q).card : ℝ) =
      ∑ i, (Metric.closedBall (x i) r).indicator (fun _ => (1 : ℝ)) q := by
    simp only [Set.indicator_apply, ballIndices, sum_boole]

private theorem seen_sum (r : ℝ) (q : ℰ) :
    ((ballIndices (Sum.elim x y) r q).card : ℝ) =
      (ballIndices x r q).card + ((ballIndices y r q).card : ℝ) := by
  rw [seen_indicator, seen_indicator, seen_indicator, Fintype.sum_sum_type]
  rfl

/-- At each query every visible omitted site with a visible witness
contributes a full unit of additional excess. -/
theorem witness_excess_count (r : ℝ) (q : ℰ) :
    excessCount x r q + (∑ i, (Metric.closedBall (y i) r ∩
      Metric.closedBall (x (w i)) r).indicator (fun _ => (1:ℝ)) q) ≤
      excessCount (Sum.elim x y) r q := by
  rw [excessCount, excessCount, seen_sum]
  by_cases hp : (ballIndices x r q).Nonempty
  · have hc : (1:ℝ) ≤ (ballIndices x r q).card := by exact_mod_cast card_pos.mpr hp
    rw [max_eq_left (sub_nonneg.mpr hc)]
    refine le_trans ?_ (le_max_left _ _)
    rw [show ((ballIndices x r q).card : ℝ) + (ballIndices y r q).card - 1 =
      (ballIndices x r q).card - (1:ℝ) + (ballIndices y r q).card by ring]
    apply add_le_add_right
    simp only [Set.indicator_apply, sum_boole, ballIndices]
    exact Nat.cast_le.mpr <| card_le_card fun i hi =>
      mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2.1⟩
  · have hn (i : κ) : q ∉ Metric.closedBall (x (w i)) r := fun hi =>
      hp ⟨w i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
    rw [not_nonempty_iff_eq_empty.mp hp]
    simp [hn]

theorem lensFormula_antitone {r : ℝ} (hr : 0 ≤ r) : AntitoneOn
    (fun d => lensFormula d r) (Set.Ici 0) := by
  intro a ha b hb hab
  change 0 ≤ a at ha
  change 0 ≤ b at hb
  have hv : 0 ≤ v := by unfold v; positivity
  simp only [lensFormula]
  by_cases hbr : b ≤ 2*r
  · rw [max_eq_left (by linarith : 0 ≤ r - b/2), max_eq_left (by linarith : 0 ≤ r - a/2)]
    have he : 0 ≤ 12*r^2 - a^2 - a*b - b^2 := by
      nlinarith [mul_self_le_mul_self hb hbr, mul_self_le_mul_self ha hab,
        mul_le_mul_of_nonneg_right hab hb]
    apply sub_nonneg.mp
    convert mul_nonneg (mul_nonneg hv (sub_nonneg.mpr hab)) (div_nonneg he (by norm_num : (0:ℝ) ≤ 16)) using 1
    ring
  · rw [max_eq_right (by linarith : r - b/2 ≤ 0), zero_pow (by decide : 2 ≠ 0), mul_zero, zero_mul]
    positivity

/-- The full-space analogue of the change in mean excess at radius r. -/
theorem witness_excess_integral (hw : ∀ i, dist (y i) (x (w i)) ≤ h) {r : ℝ} (hr : 0 ≤ r) :
    excessIntegral volume x r + (Fintype.card κ : ℝ) * lensFormula h r ≤
      excessIntegral volume (Sum.elim x y) r := by
  let f (i : κ) := (Metric.closedBall (y i) r ∩
      Metric.closedBall (x (w i)) r).indicator (fun _ => (1:ℝ))
  have hm (i : κ) : MeasurableSet (Metric.closedBall (y i) r ∩
      Metric.closedBall (x (w i)) r) := measurableSet_closedBall.inter measurableSet_closedBall
  have hi (i : κ) : Integrable (f i) volume :=
    (integrable_indicator_iff (hm i)).mpr <| integrableOn_const
      ((isCompact_closedBall (y i) r).inter_right Metric.isClosed_closedBall).measure_ne_top
  have hj := integrable_finsetSum univ (fun i _ => hi i)
  have he := integral_mono ((excessCount_integrable volume x r).add hj)
    (excessCount_integrable volume (Sum.elim x y) r) (witness_excess_count x y w r)
  simp only [Pi.add_apply] at he
  rw [integral_add (excessCount_integrable volume x r) hj, integral_finsetSum _ (fun i _ => hi i)] at he
  refine le_trans (add_le_add le_rfl ?_) he
  rw [← card_univ, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun i _ => ?_
  rw [show (∫ q, f i q) = _ from integral_indicator_const _ (hm i),
    smul_eq_mul, mul_one, volume_lens _ _ hr]
  exact lensFormula_antitone hr dist_nonneg (dist_nonneg.trans (hw i)) (hw i)

theorem lensFormula_h_integral :
    (m - A^2) * lensFormula h A + (∫ r in (0:ℝ)..A, 2*r*lensFormula h r) =
      2 * I 0 A h := by
  have h0 : 0 ≤ h/2 := by norm_num [h]
  have hA : h/2 ≤ A := by norm_num [h,A]
  have he := band_primitive 2 (h0.trans hA) h
  rw [Radial.band, ite_eq_left (by norm_num [h,A] : h < 2*A), pairWeight, ite_eq_left rfl,
    one_mul, one_mul, max_eq_right h0] at he
  simp_rw [mul_assoc (2:ℝ)]
  rw [intervalIntegral.integral_const_mul, he, I_h hA, lensFormula,
    max_eq_left (sub_nonneg.mpr hA)]
  unfold Radial.J Lh
  ring

/-- After weighting the excess, every omitted site earns two cap integrals.
Neither the lenses nor the witnesses need be disjoint. -/
theorem witness_short_excess (hw : ∀ i, dist (y i) (x (w i)) ≤ h) :
    shortExcess volume x + (Fintype.card κ : ℝ) * (2 * I 0 A h) ≤
      shortExcess volume (Sum.elim x y) := by
  let c := (Fintype.card κ : ℝ)
  have hc : 0 ≤ A := by norm_num [A]
  have hA := mul_le_mul_of_nonneg_left (witness_excess_integral x y w hw hc)
    (show 0 ≤ m - A^2 by norm_num [m,A,B])
  have hi (f : ι → ℰ) :
      IntervalIntegrable (fun r => 2*r*excessIntegral volume f r) volume 0 A :=
    (excessIntegral_mono volume f).intervalIntegrable.continuousOn_mul (by fun_prop)
  have hj : IntervalIntegrable (fun r => c * (2*r*lensFormula h r)) volume 0 A :=
    Continuous.intervalIntegrable (by unfold lensFormula; fun_prop) _ _
  have he : (∫ r in (0:ℝ)..A, 2*r*excessIntegral volume x r + c*(2*r*lensFormula h r)) ≤
      ∫ r in (0:ℝ)..A, 2*r*excessIntegral volume (Sum.elim x y) r := by
    refine intervalIntegral.integral_mono_on hc ((hi x).add hj) ((excessIntegral_mono volume (Sum.elim x y)).intervalIntegrable.continuousOn_mul (by fun_prop)) fun r hr => ?_
    have ht := mul_le_mul_of_nonneg_left (witness_excess_integral x y w hw hr.1)
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hr.1)
    unfold c
    linarith only [ht]
  rw [intervalIntegral.integral_add (hi x) hj, intervalIntegral.integral_const_mul] at he
  rw [shortExcess, shortExcess, ← lensFormula_h_integral]
  unfold c at he
  linarith only [he, hA]

end ConwaySloane.Paper285
end
end
