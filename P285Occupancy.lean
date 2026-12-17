module

public import P285Packing

/-!
# Integrating the short-band pair bound

Each pair contributes when the query belongs to the intersection of its
two balls. The measure can be Lebesgue measure, a restriction to a period,
or any measure finite on compact sets.
-/

@[expose] public section
noncomputable section

open Finset MeasureTheory
open scoped Classical
namespace ConwaySloane.Paper285

local notation "ℰ" => EuclideanSpace ℝ (Fin 3)

variable {ι : Type*} [Fintype ι] {K : ℕ} {l z r : ℝ}

def ballIndices (x : ι → ℰ) (r : ℝ) (q : ℰ) : Finset ι :=
  univ.filter (fun i => q ∈ Metric.closedBall (x i) r)

/-- The number of sites seen in excess of the first one. -/
def excessCount (x : ι → ℰ) (r : ℝ) (q : ℰ) : ℝ :=
  max (((ballIndices x r q).card : ℝ) - 1) 0

def pairLens (x : ι → ℰ) (r : ℝ) (i j : ι) : Set ℰ :=
  Metric.closedBall (x i) r ∩ Metric.closedBall (x j) r

private theorem pairTotal_sub (x : ι → ℰ) (f : ℝ → ℝ) :
    pairTotal x f = ∑ i, ((∑ j, f (dist (x i) (x j))) - f (dist (x i) (x i))) := by
  exact sum_congr rfl fun i _ => sum_erase_eq_sub (mem_univ i)

omit [Fintype ι] in
private theorem pairTotal_subset_eq (s : Finset ι) (x : ι → ℰ) (f : ℝ → ℝ) :
    pairTotal (fun i : ↥s => x i) f =
      ∑ i ∈ s, ∑ j ∈ s.erase i, f (dist (x i) (x j)) := by
  rw [pairTotal_sub, ← sum_coe_sort s]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_erase_eq_sub i.property, sum_coe_sort s (fun j => f (dist (x i) (x j)))]

private theorem pairTotal_lens (x : ι → ℰ) (r : ℝ) (q : ℰ) (f : ℝ → ℝ) :
    pairTotal (fun i : ↥(ballIndices x r q) => x i) f =
      ∑ i, ∑ j ∈ univ.erase i, (pairLens x r i j).indicator
        (fun _ => f (dist (x i) (x j))) q := by
  rw [pairTotal_subset_eq, ballIndices, sum_filter]
  refine sum_congr rfl fun i _ => ?_
  rw [← filter_erase, sum_filter]
  by_cases hi : q ∈ Metric.closedBall (x i) r
  · simp only [hi, ite_true, Set.indicator_apply, pairLens, Set.mem_inter_iff, true_and]
  · simp [pairLens, hi]

/-- Pointwise pairing for an arbitrary query, including empty balls. -/
theorem ShortBand.pair_lens_le (b : ShortBand K l z) (hr : r ∈ Set.Icc l z)
    (x : ι → ℰ) (hs : ∀ i j, i ≠ j → h ≤ dist (x i) (x j)) (q : ℰ) :
    (∑ i, ∑ j ∈ univ.erase i, (pairLens x r i j).indicator
      (fun _ => pairWeight K z (dist (x i) (x j))) q) / 2 ≤ excessCount x r q := by
  have hh (i : ↥(ballIndices x r q)) : dist (x i) q ≤ r := by
    rw [dist_comm]
    exact Metric.mem_closedBall.mp (mem_filter.mp i.property).2
  have ht := (b.pair_bound hr (fun i : ↥(ballIndices x r q) => x i) q hh
    (fun i j hij => hs i j (fun e => hij (Subtype.ext e)))).2
  rw [pairTotal_lens x r q, Fintype.card_coe] at ht
  exact ht

theorem excessCount_integrable (μ : Measure ℰ) [IsFiniteMeasureOnCompacts μ]
    (x : ι → ℰ) (r : ℝ) : Integrable (excessCount x r) μ := by
  let f (i : ι) := (Metric.closedBall (x i) r).indicator (fun _ => (1 : ℝ))
  have hi (i : ι) : Integrable (f i) μ :=
    (integrable_indicator_iff measurableSet_closedBall).mpr
      (integrableOn_const (isCompact_closedBall _ _).measure_ne_top)
  have he (q : ℰ) : (∑ i, f i q) = ((ballIndices x r q).card : ℝ) := by
    simp only [f, Set.indicator_apply, ballIndices, sum_boole]
  have hm : Measurable (fun q => ((ballIndices x r q).card : ℝ)) := by
    simp_rw [← he]
    exact Finset.measurable_sum _ fun i _ => measurable_const.indicator measurableSet_closedBall
  refine Integrable.mono' (integrable_finsetSum univ (fun i _ => hi i))
    ((hm.sub measurable_const).max measurable_const).aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun q => ?_
  rw [he, excessCount, Real.norm_of_nonneg (le_max_right _ _)]
  exact max_le (sub_le_self _ (by norm_num)) (Nat.cast_nonneg _)

/-- The integral lower bound used in (3). The factor 1/2 converts the
ordered sum to the unordered sum before radial integration. -/
theorem ShortBand.pair_integral (b : ShortBand K l z) (hr : r ∈ Set.Icc l z)
    (x : ι → ℰ) (hs : ∀ i j, i ≠ j → h ≤ dist (x i) (x j))
    (μ : Measure ℰ) [IsFiniteMeasureOnCompacts μ] :
    (∑ i, ∑ j ∈ univ.erase i,
      pairWeight K z (dist (x i) (x j)) * μ.real (pairLens x r i j)) / 2 ≤
        ∫ q, excessCount x r q ∂μ := by
  let f (i j : ι) := (pairLens x r i j).indicator
    (fun _ => pairWeight K z (dist (x i) (x j)))
  have hm (i j : ι) : MeasurableSet (pairLens x r i j) :=
    measurableSet_closedBall.inter measurableSet_closedBall
  have hi (i j : ι) : Integrable (f i j) μ :=
    (integrable_indicator_iff (hm i j)).mpr <| integrableOn_const
      ((isCompact_closedBall (x i) r).inter_right Metric.isClosed_closedBall).measure_ne_top
  have hj (i : ι) : Integrable (fun q => ∑ j ∈ univ.erase i, f i j q) μ :=
    integrable_finsetSum _ fun j _ => hi i j
  have hh := integral_mono ((integrable_finsetSum univ (fun i _ => hj i)).div_const 2)
    (excessCount_integrable μ x r) (b.pair_lens_le hr x hs)
  rw [integral_div, integral_finsetSum _ (fun i _ => hj i)] at hh
  refine le_trans (le_of_eq ?_) hh
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => hi i j)]
  refine sum_congr rfl fun j _ => ?_
  rw [show (∫ q, f i j q ∂μ) = _ from integral_indicator_const _ (hm i j), smul_eq_mul, mul_comm]

end ConwaySloane.Paper285
end
end
