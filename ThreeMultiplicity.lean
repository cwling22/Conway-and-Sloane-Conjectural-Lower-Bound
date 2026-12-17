module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.Real.Sign
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Max

/-!
# Signed multiplicity along a ray

Use the reciprocal radial parameter t. Each inequality aᵢ ≤ t hᵢ cuts
out a lower or upper half-line in t, or a constant condition if hᵢ = 0.
The two extreme active constraints have opposite signs. At a point inside
the polytope only the positive contribution remains.
-/

@[expose] public section
noncomputable section

open scoped Classical
open Finset

namespace ConwaySloane.Three

variable {ι : Type} [Fintype ι]

/-- The ray hits facet i at a reciprocal parameter in (0,1]. -/
def coneHit (a h : ι → ℝ) (i : ι) : Prop :=
  0 < a i / h i ∧ a i / h i ≤ 1 ∧ ∀ j, a j ≤ a i / h i * h j

/-- A nonempty section of the ray has a positive hit, found by maximizing
the lower endpoints of the half-lines. -/
private theorem positive_hit (a h : ι → ℝ) (hex : ∃ i, 0 < a i)
    {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) (hf : ∀ j, a j ≤ t * h j) :
    ∃ i, coneHit a h i ∧ 0 < h i := by
  obtain ⟨k, hk⟩ := hex
  have hpk : 0 < h k := pos_of_mul_pos_right (hk.trans_le (hf k)) ht.le
  let S := univ.filter (fun i => 0 < h i)
  have hmem {j : ι} (hj : 0 < h j) : j ∈ S := mem_filter.mpr ⟨mem_univ _, hj⟩
  obtain ⟨i, hi, hmax⟩ := S.exists_max_image (fun j => a j / h j) ⟨k, hmem hpk⟩
  have hpi := (mem_filter.mp hi).2
  have hle : a i / h i ≤ t := (div_le_iff₀ hpi).mpr (hf i)
  refine ⟨i, ⟨(div_pos hk hpk).trans_le (hmax _ (hmem hpk)), hle.trans ht', ?_⟩, hpi⟩
  intro j
  rcases le_or_gt (h j) 0 with hj | hj
  · exact (hf j).trans (mul_le_mul_of_nonpos_right hle hj)
  · exact (div_le_iff₀ hj).mp (hmax _ (hmem hj))

/-- If the section is nonempty but excludes the test point, its other
endpoint is the least upper bound imposed by a negative-height facet. -/
private theorem negative_hit (a h : ι → ℝ) (hout : ¬ ∀ i, a i ≤ h i)
    {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) (hf : ∀ j, a j ≤ t * h j) :
    ∃ i, coneHit a h i ∧ h i < 0 := by
  obtain ⟨k, hk⟩ := not_forall.mp hout
  have hnk : h k < 0 := lt_of_not_ge fun hge =>
    hk ((hf k).trans (mul_le_of_le_one_left hge ht'))
  let S := univ.filter (fun i => h i < 0)
  have hmem {j : ι} (hj : h j < 0) : j ∈ S := mem_filter.mpr ⟨mem_univ _, hj⟩
  obtain ⟨i, hi, hmin⟩ := S.exists_min_image (fun j => a j / h j) ⟨k, hmem hnk⟩
  have hni := (mem_filter.mp hi).2
  have hle : t ≤ a i / h i := (le_div_iff_of_neg hni).mpr (hf i)
  have hu : a k / h k < 1 := (div_lt_one_of_neg hnk).mpr (not_le.mp hk)
  refine ⟨i, ⟨ht.trans_le hle, (hmin _ (hmem hnk)).trans hu.le, ?_⟩, hni⟩
  intro j
  rcases le_or_gt 0 (h j) with hj | hj
  · exact (hf j).trans (mul_le_mul_of_nonneg_right hle hj)
  · exact (le_div_iff_of_neg hj).mp (hmin _ (hmem hj))

/-- Each exit contributes one and each entry contributes minus one.
Distinct intersection parameters exclude rays through lower-dimensional faces.
The zero-height exclusion is explicit for geometric applications, though
it already follows from the boundary exclusion. -/
theorem cone_multiplicity (a h : ι → ℝ) (hex : ∃ i, 0 < a i)
    (_hz : ∀ i, h i = 0 → a i ≠ 0) (hb : ∀ i, a i ≠ h i)
    (hd : ∀ i j, i ≠ j → h i ≠ 0 → h j ≠ 0 → a i / h i ≠ a j / h j) :
    (∑ i, if coneHit a h i then Real.sign (h i) else 0) =
      if ∀ i, a i ≤ h i then (1:ℝ) else 0 := by
  by_cases he : ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ ∀ i, a i ≤ t * h i
  · obtain ⟨t, ht, ht', hf⟩ := he
    have split (i : ι) :
        (if coneHit a h i then Real.sign (h i) else 0) =
          (if coneHit a h i ∧ 0 < h i then (1:ℝ) else 0) -
          (if coneHit a h i ∧ h i < 0 then (1:ℝ) else 0) := by
      by_cases hi : coneHit a h i
      · rcases lt_trichotomy (h i) 0 with hn | hz | hp
        · simp [hi, hn, not_lt.mpr hn.le, Real.sign_of_neg hn]
        · simp [coneHit, hz] at hi
        · simp [hi, hp, not_lt.mpr hp.le, Real.sign_of_pos hp]
      · simp [hi]
    simp_rw [split, sum_sub_distrib]
    obtain ⟨i, hi⟩ := positive_hit a h hex ht ht' hf
    have hp : (∑ j, if coneHit a h j ∧ 0 < h j then (1:ℝ) else 0) = 1 := by
      rw [sum_eq_single_of_mem i (mem_univ _), ite_eq_left hi]
      intro j _ hji
      refine ite_eq_right fun hj => hd j i hji hj.2.ne' hi.2.ne' (le_antisymm ?_ ?_)
      · exact (div_le_iff₀ hj.2).mpr (hi.1.2.2 j)
      · exact (div_le_iff₀ hi.2).mpr (hj.1.2.2 i)
    rw [hp]
    split
    · rename_i hin
      rw [sum_eq_zero, sub_zero]
      intro j _
      refine ite_eq_right fun hj => ?_
      have hlt : a j / h j < 1 := lt_of_le_of_ne hj.1.2.1 (div_ne_one_of_ne (hb j))
      exact (not_lt.mpr (hin j)) ((div_lt_one_of_neg hj.2).mp hlt)
    · rename_i hout
      obtain ⟨k, hk⟩ := negative_hit a h hout ht ht' hf
      rw [sum_eq_single_of_mem k (mem_univ _), ite_eq_left hk, sub_self]
      intro j _ hjk
      refine ite_eq_right fun hj => hd j k hjk hj.2.ne hk.2.ne (le_antisymm ?_ ?_)
      · exact (le_div_iff_of_neg hk.2).mpr (hj.1.2.2 k)
      · exact (le_div_iff_of_neg hj.2).mpr (hk.1.2.2 j)
  · have hout : ¬ ∀ i, a i ≤ h i := fun hin => he ⟨1, zero_lt_one, le_rfl, by simpa using hin⟩
    rw [ite_eq_right hout]
    exact sum_eq_zero fun i _ => ite_eq_right fun hi => he ⟨a i / h i, hi⟩

end ConwaySloane.Three
end
end
