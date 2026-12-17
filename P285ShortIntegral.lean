module

public import P285Occupancy
public import P285Radial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Weighted radial integration of the short pair bounds

The count integral and the intersection measures are monotone in
radius and hence integrable on each bounded interval. This allows
signed pair weights. The endpoint term and four interval terms recover
the form of (3) for a finite set and an arbitrary query measure finite
on compact sets.
-/

@[expose] public section
noncomputable section

open MeasureTheory Finset
open scoped Classical
namespace ConwaySloane.Paper285

local notation "ℰ" => EuclideanSpace ℝ (Fin 3)

variable {ι : Type*} [Fintype ι] {K : ℕ} {l z : ℝ}

def excessIntegral (μ : Measure ℰ) (x : ι → ℰ) (r : ℝ) :=
  ∫ q, excessCount x r q ∂μ

/-- The integrated short-radius term of (2) for the retained family. -/
def shortExcess (μ : Measure ℰ) (x : ι → ℰ) : ℝ :=
  (m - A^2) * excessIntegral μ x A + ∫ r in (0 : ℝ)..A, 2 * r * excessIntegral μ x r

def bandCharge (μ : Measure ℰ) (x : ι → ℰ) (K : ℕ) (l z : ℝ) (i j : ι) : ℝ :=
  pairWeight K z (dist (x i) (x j)) * ∫ r in l..z, r * μ.real (pairLens x r i j)

/-- Contribution per ordered distinct pair, using the actual measure
of the lens at each radius. -/
def shortCharge (μ : Measure ℰ) (x : ι → ℰ) (i j : ι) : ℝ :=
  (m - A^2) / 2 * (pairWeight 6 A (dist (x i) (x j)) * μ.real (pairLens x A i j)) +
    bandCharge μ x 2 (h/2) (0.57735*h) i j +
    bandCharge μ x 3 (0.57735*h) (0.61237*h) i j +
    bandCharge μ x 4 (0.61237*h) (0.70710*h) i j +
    bandCharge μ x 6 (0.70710*h) A i j

variable (μ : Measure ℰ) [IsFiniteMeasureOnCompacts μ] (x : ι → ℰ)

theorem excessIntegral_mono : Monotone (excessIntegral μ x) := by
  intro r s hrs
  refine integral_mono (excessCount_integrable μ x r) (excessCount_integrable μ x s) fun q => ?_
  refine max_le_max (sub_le_sub_right ?_ _) le_rfl
  refine Nat.cast_le.mpr <| card_le_card fun i hi => ?_
  exact mem_filter.mpr ⟨mem_univ _, Metric.closedBall_subset_closedBall hrs (mem_filter.mp hi).2⟩

omit [Fintype ι] in
theorem pairLens_mono (i j : ι) : Monotone (fun r => μ.real (pairLens x r i j)) := by
  intro r s hrs
  exact measureReal_mono (Set.inter_subset_inter (Metric.closedBall_subset_closedBall hrs)
    (Metric.closedBall_subset_closedBall hrs))
    ((isCompact_closedBall (x i) s).inter_right Metric.isClosed_closedBall).measure_ne_top

private theorem intExcess (a b : ℝ) :
    IntervalIntegrable (fun r => 2 * r * excessIntegral μ x r) volume a b :=
  (excessIntegral_mono μ x).intervalIntegrable.continuousOn_mul (by fun_prop)

omit [Fintype ι] in
private theorem intSum {s : Finset ι} {f : ι → ℝ → ℝ}
    (hi : ∀ i ∈ s, IntervalIntegrable (f i) volume l z) :
    IntervalIntegrable (fun r => ∑ i ∈ s, f i r) volume l z := by
  have he : (fun r => ∑ i ∈ s, f i r) = ∑ i ∈ s, f i := funext fun r => (Finset.sum_apply r s f).symm
  rw [he]
  exact IntervalIntegrable.sum s hi

theorem ShortBand.sum_bandCharge_le (b : ShortBand K l z)
    (hs : ∀ i j, i ≠ j → h ≤ dist (x i) (x j)) :
    (∑ i, ∑ j ∈ univ.erase i, bandCharge μ x K l z i j) ≤
      ∫ r in l..z, 2 * r * excessIntegral μ x r := by
  let f (i j : ι) (r : ℝ) := pairWeight K z (dist (x i) (x j)) *
    (r * μ.real (pairLens x r i j))
  have hi (i j : ι) : IntervalIntegrable (f i j) volume l z :=
    ((pairLens_mono μ x i j).intervalIntegrable.continuousOn_mul
      continuous_id.continuousOn).const_mul _
  have hj (i : ι) : IntervalIntegrable (fun r => ∑ j ∈ univ.erase i, f i j r) volume l z :=
    intSum (fun j _ => hi i j)
  have hl : 0 ≤ l ∧ l ≤ z := by cases b <;> norm_num [h, A]
  have he : (∑ i, ∑ j ∈ univ.erase i, bandCharge μ x K l z i j) =
      ∫ r in l..z, ∑ i, ∑ j ∈ univ.erase i, f i j r := by
    rw [intervalIntegral.integral_finsetSum (fun i _ => hj i)]
    refine sum_congr rfl fun i _ => ?_
    rw [intervalIntegral.integral_finsetSum (fun j _ => hi i j)]
    exact sum_congr rfl fun _ _ => (intervalIntegral.integral_const_mul _ _).symm
  rw [he]
  refine intervalIntegral.integral_mono_on hl.2 (intSum fun i _ => hj i) (intExcess μ x l z)
    fun r hr => ?_
  have hp := mul_le_mul_of_nonneg_left (b.pair_integral hr x hs μ) (hl.1.trans hr.1)
  have he' : (∑ i, ∑ j ∈ univ.erase i, f i j r) =
      r * (∑ i, ∑ j ∈ univ.erase i, pairWeight K z (dist (x i) (x j)) *
        μ.real (pairLens x r i j)) := by
    simp only [f, mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [he', excessIntegral]
  linarith only [hp]

/-- For any finite h-separated family, the contribution (2) dominates
the ordered sum of (3) with the actual lens measures. -/
theorem sum_shortCharge_le (hs : ∀ i j, i ≠ j → h ≤ dist (x i) (x j)) :
    (∑ i, ∑ j ∈ univ.erase i, shortCharge μ x i j) ≤ shortExcess μ x := by
  have he : (∑ i, ∑ j ∈ univ.erase i,
      (m - A^2) / 2 * (pairWeight 6 A (dist (x i) (x j)) * μ.real (pairLens x A i j))) ≤
        (m - A^2) * excessIntegral μ x A := by
    have hu := ShortBand.six.pair_integral
      (show A ∈ Set.Icc (0.70710*h) A by constructor <;> norm_num [h, A]) x hs μ
    have hpos : 0 ≤ m - A^2 := by norm_num [m, A, B]
    simp only [← mul_sum, excessIntegral]
    linarith only [mul_le_mul_of_nonneg_left hu hpos]
  let g (r : ℝ) := 2 * r * excessIntegral μ x r
  have ha (a b c : ℝ) :
      (∫ r in a..b, g r) + (∫ r in b..c, g r) = ∫ r in a..c, g r :=
    intervalIntegral.integral_add_adjacent_intervals (intExcess μ x a b) (intExcess μ x b c)
  have h0 : 0 ≤ ∫ r in (0 : ℝ)..(h/2), g r := by
    apply intervalIntegral.integral_nonneg (by norm_num [h])
    exact fun r hr => mul_nonneg (mul_nonneg (by norm_num) hr.1)
      (integral_nonneg fun _ => le_max_right _ _)
  have hb := add_le_add (add_le_add (add_le_add (add_le_add h0
    (ShortBand.two.sum_bandCharge_le μ x hs)) (ShortBand.three.sum_bandCharge_le μ x hs))
    (ShortBand.four.sum_bandCharge_le μ x hs)) (ShortBand.six.sum_bandCharge_le μ x hs)
  rw [zero_add, ha 0 (h/2) (0.57735*h), ha 0 (0.57735*h) (0.61237*h),
    ha 0 (0.61237*h) (0.70710*h), ha 0 (0.70710*h) A] at hb
  simp only [shortCharge, sum_add_distrib, shortExcess, add_assoc]
  simp only [add_assoc] at hb
  exact add_le_add he hb

/-- Lens volume formula used in Sections 2.2 and 2.3. -/
def lensFormula (d r : ℝ) : ℝ := v * (max (r - d/2) 0)^2 * (r + d/4)

private theorem deriv_J (d r : ℝ) :
    HasDerivAt (Radial.J d) (r * (r - d/2)^2 * (r + d/4)) r := by
  have ha := ((hasDerivAt_id' r).pow 5).div_const 5
  have hb := (((hasDerivAt_id' r).pow 4).const_mul (3*d)).div_const 16
  have hc := (((hasDerivAt_id' r).pow 2).const_mul (d^3)).div_const 32
  convert (ha.sub hb).add hc using 1
  · rfl
  norm_num
  ring

private theorem lens_lower_zero (d a b : ℝ) (ha : a ≤ b) (hb : b ≤ d/2) :
    (∫ r in a..b, r * lensFormula d r) = 0 := by
  refine Eq.trans (intervalIntegral.integral_congr (g := fun _ => 0) ?_)
    intervalIntegral.integral_zero
  intro r hr
  rw [Set.uIcc_of_le ha] at hr
  simp [lensFormula, max_eq_right (sub_nonpos.mpr (hr.2.trans hb))]

/-- Integration at and across the lens threshold gives exactly the
piecewise expression used in the radial verification. -/
theorem band_primitive (K : ℕ) {l z : ℝ} (hlz : l ≤ z) (d : ℝ) :
    pairWeight K z d * (∫ r in l..z, r * lensFormula d r) = v * Radial.band K l z d := by
  have hi (a b : ℝ) : IntervalIntegrable (fun r => r * lensFormula d r) volume a b := by
    exact Continuous.intervalIntegrable (by unfold lensFormula; fun_prop) _ _
  unfold Radial.band
  by_cases hd : d < 2*z
  · rw [ite_eq_left hd]
    let t := max l (d/2)
    have htz : t ≤ z := max_le hlz (by linarith)
    have ha : (∫ r in l..t, r * lensFormula d r) = 0 := by
      rcases le_total l (d/2) with h | h
      · rw [show t = d/2 from max_eq_right h]
        exact lens_lower_zero d l _ h le_rfl
      · rw [show t = l from max_eq_left h, intervalIntegral.integral_same]
    have hb : (∫ r in t..z, r * lensFormula d r) = v * (Radial.J d z - Radial.J d t) := by
      rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (f := Radial.J d)
        (f' := fun r => r * (r - d/2)^2 * (r + d/4)) (fun r _ => deriv_J d r)
        (Continuous.intervalIntegrable (by fun_prop) _ _), ← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro r hr
      rw [Set.uIcc_of_le htz] at hr
      have htd : d/2 ≤ t := le_max_right _ _
      change r * lensFormula d r = v * (r * (r - d/2)^2 * (r + d/4))
      rw [lensFormula, max_eq_left (sub_nonneg.mpr (htd.trans hr.1))]
      ring
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi l t) (hi t z), ha, hb, zero_add]
    exact mul_left_comm _ _ _
  · rw [ite_eq_right hd, lens_lower_zero d l z hlz (by linarith), mul_zero, mul_zero]

omit [Fintype ι] [IsFiniteMeasureOnCompacts μ] in
theorem shortCharge_eq_of_lens (i j : ι)
    (hlens : ∀ r ∈ Set.Icc (0 : ℝ) A,
      μ.real (pairLens x r i j) = lensFormula (dist (x i) (x j)) r) :
    shortCharge μ x i j = v * Radial.short (dist (x i) (x j)) := by
  let d := dist (x i) (x j)
  have he {k : ℕ} {a b : ℝ} (hb : ShortBand k a b) :
      bandCharge μ x k a b i j = v * Radial.band k a b d := by
    have hu : 0 ≤ a ∧ a ≤ b ∧ b ≤ A := by cases hb <;> norm_num [h, A]
    rw [bandCharge, ← band_primitive _ hu.2.1 d]
    congr 1
    apply intervalIntegral.integral_congr
    intro r hr
    rw [Set.uIcc_of_le hu.2.1] at hr
    change r * μ.real (pairLens x r i j) = r * lensFormula d r
    rw [hlens r ⟨hu.1.trans hr.1, hr.2.trans hu.2.2⟩]
  rw [shortCharge, he ShortBand.two, he ShortBand.three, he ShortBand.four, he ShortBand.six,
    hlens A ⟨by norm_num [A], le_rfl⟩, Radial.short, lensFormula]
  unfold d
  ring

/-- Equation (3) in the normalization of the radial comparison, under
the full lens identity on the contributing radii. -/
theorem sum_radial_short_le (hs : ∀ i j, i ≠ j → h ≤ dist (x i) (x j))
    (hlens : ∀ i j, i ≠ j → ∀ r ∈ Set.Icc (0 : ℝ) A,
      μ.real (pairLens x r i j) = lensFormula (dist (x i) (x j)) r) :
    (∑ i, ∑ j ∈ univ.erase i, v * Radial.short (dist (x i) (x j))) ≤ shortExcess μ x := by
  refine le_trans (le_of_eq ?_) (sum_shortCharge_le μ x hs)
  exact sum_congr rfl fun i _ => sum_congr rfl fun j hj =>
    (shortCharge_eq_of_lens μ x i j (hlens i j (mem_erase.mp hj).1.symm)).symm

end ConwaySloane.Paper285
end
end
