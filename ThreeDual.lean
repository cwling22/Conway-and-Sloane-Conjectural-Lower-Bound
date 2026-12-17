module

public import ThreeCircum
public import ThreeNext
public import ThreeFeet
public import ThreeAltitude
public import ThreeDualSpace
public import ThreeDisintegration

/-!
# Supporting inequalities of a common Voronoi face

For a point equidistant from all the defining sites, it suffices to
compare against the sites of incident cofaces. Otherwise a segment
from a feasible point first meets a violated bisector, and this first
intersection exhibits the missing incidence.
-/

@[expose] public section
noncomputable section

open Finset

namespace ConwaySloane.Three.VF

variable {M : UnitMotif} {k : ℕ}

private theorem first_hit {ι : Type} (s : Finset ι) (a b : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∃ i ∈ s, b i < 0) :
    ∃ t : ℝ, (∀ i ∈ s, 0 ≤ (1-t) * a i + t * b i) ∧
      ∃ q ∈ s, b q < 0 ∧ (1-t) * a q + t * b q = 0 := by
  let V := s.filter (fun i => b i < 0)
  have hn : V.Nonempty := by
    obtain ⟨i, hi, hlt⟩ := hb
    exact ⟨i, mem_filter.mpr ⟨hi, hlt⟩⟩
  let r (i : ι) := a i / (a i - b i)
  obtain ⟨q, hq, hmin⟩ := exists_min_image V r hn
  obtain ⟨hq', hneg⟩ := mem_filter.mp hq
  have hd : 0 < a q - b q := sub_pos.mpr (hneg.trans_le (ha q hq'))
  have h0 : 0 ≤ r q := div_nonneg (ha q hq') hd.le
  have h1 : r q ≤ 1 := (div_le_iff₀ hd).mpr (by linarith)
  refine ⟨r q, ?_, q, hq', hneg, ?_⟩
  · intro i hi
    by_cases h : b i < 0
    · have hpos := sub_pos.mpr (h.trans_le (ha i hi))
      have hle := (le_div_iff₀ hpos).mp (hmin i (mem_filter.mpr ⟨hi, h⟩))
      linarith only [hle]
    · exact add_nonneg (mul_nonneg (sub_nonneg.mpr h1) (ha i hi))
        (mul_nonneg h0 (not_lt.mp h))
  · have he : r q * (a q - b q) = a q := div_mul_cancel₀ _ hd.ne'
    linarith only [he]

private theorem diff_segment (x y u v : Point 3) (t : ℝ) :
    sqDist ((1-t) • x + t • y) v - sqDist ((1-t) • x + t • y) u =
    (1-t) * (sqDist x v - sqDist x u) + t * (sqDist y v - sqDist y u) := by
  simp only [sqDist, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← sum_sub_distrib,
    mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

/-- Only incident sites have to be tested in the equidistance locus. -/
theorem mem_dual_iff_next (F : VF M k) {x : Vec} {p : M.Index} (hp : p ∈ F.B)
    (hx : ∀ q ∈ F.B, sqDist (WithLp.ofLp x) (M.site p) = sqDist (WithLp.ofLp x) (M.site q)) :
    x ∈ F.dual ↔ ∀ v : F.Next,
      sqDist (WithLp.ofLp x) (M.site p) ≤ sqDist (WithLp.ofLp x) (M.site v.val) := by
  refine ⟨fun h v => mem_cell_iff.mp (h p hp) v.val, fun h => ?_⟩
  let w := WithLp.ofLp x
  suffices hh : w ∈ cell M p from fun q hq => (hx q hq).symm.trans hh
  by_contra hn
  rw [mem_cell_iff_near] at hn
  push Not at hn
  obtain ⟨y, hy⟩ := F.meet
  let D (z : Point 3) (q : M.Index) := sqDist z (M.site q) - sqDist z (M.site p)
  have ha (q : M.Index) (_ : q ∈ nearSites M p) : 0 ≤ D y q :=
    sub_nonneg.mpr (mem_cell_iff.mp (hy p hp) q)
  have hb : ∃ q ∈ nearSites M p, D w q < 0 := by
    obtain ⟨q, hq, hl⟩ := hn
    exact ⟨q, hq, sub_neg.mpr hl⟩
  obtain ⟨t, ht, q, _, hq, he⟩ := first_hit _ _ _ ha hb
  let z := (1-t) • y + t • w
  have hz : z ∈ cell M p := by
    refine mem_cell_iff_near.mpr fun i hi => sub_nonneg.mp ?_
    unfold z
    rw [diff_segment]
    exact ht i hi
  have hnq : q ∉ F.B := fun hmem => (sub_neg.mp hq).ne (hx q hmem).symm
  have hh : hits M (insert q F.B) := by
    refine ⟨z, fun i hi => ?_⟩
    suffices D z i = 0 from (sub_eq_zero.mp this).trans hz
    change sqDist ((1-t) • y + t • w) (M.site i) - sqDist ((1-t) • y + t • w) (M.site p) = 0
    rw [diff_segment]
    rcases mem_insert.mp hi with rfl | hi
    · exact he
    · have hye : sqDist y (M.site i) = sqDist y (M.site p) :=
        Eq.trans (hy i hi) (Eq.symm (hy p hp))
      have hwe : sqDist w (M.site i) = sqDist w (M.site p) := (hx i hi).symm
      rw [hye, hwe, sub_self, sub_self, mul_zero, mul_zero, add_zero]
  exact (sub_neg.mp hq).not_ge (h ⟨q, hnq, hh⟩)

private theorem sq_normal (F : VF M k) (z : F.space) (q : M.Index) :
    sqDist (F.o + z.val).ofLp (M.site q) =
      ‖M.vec q - F.o‖^2 - 2 * inner ℝ (M.vec q - F.o) z.val + ‖z.val‖^2 := by
  rw [← eu_sqDist]
  change ‖F.o + z.val - M.vec q‖^2 = _
  rw [norm_sub_rev, ← sub_sub, norm_sub_sq_real]

theorem sq_normal_base (F : VF M k) (z : F.space) {p : M.Index} (hp : p ∈ F.B) :
    sqDist (F.o + z.val).ofLp (M.site p) = F.rad + ‖z.val‖^2 := by
  rw [F.sq_normal, F.dist_sq hp, (F.in_space_iff _).mp z.property p hp, mul_zero, sub_zero]

theorem center_diff_mem (F : VF M k) (v : F.Next) :
    (F.up v).o - F.o ∈ F.space :=
  F.equidistant_in_space (r := (F.up v).rad)
    (fun _ hp => (F.up v).dist_sq (mem_insert_of_mem hp))

private theorem up_base_dist (F : VF M k) (v : F.Next) (z : F.space)
    (hz : F.o + z.val = (F.up v).o) :
    sqDist (F.o + z.val).ofLp (M.site v.val) = F.rad + ‖z.val‖^2 := by
  obtain ⟨p,hp⟩ := F.nonempty
  rw [← F.sq_normal_base z hp, hz, ← eu_sqDist, ← eu_sqDist]
  change ‖(F.up v).o - M.vec v.val‖^2 = ‖(F.up v).o - M.vec p‖^2
  rw [norm_sub_rev, (F.up v).dist_sq (mem_insert_self _ _), norm_sub_rev,
    (F.up v).dist_sq (mem_insert_of_mem hp)]

/-- The gap to a new site's squared distance is twice its altitude
times the signed slack of the corresponding halfspace. -/
theorem signed_bisector (F : VF M k) (v : F.Next) (z : F.space) :
    sqDist (F.o + z.val).ofLp (M.site v.val) - (F.rad + ‖z.val‖^2) =
      2 * ‖F.footVec v‖ * (F.height v - innerSL ℝ (F.unitVec v) z) := by
  let u : F.space := ⟨(F.up v).o - F.o, F.center_diff_mem v⟩
  have hu : F.o + u.val = (F.up v).o := add_sub_cancel _ _
  have he := F.up_base_dist v u hu
  have hh : inner ℝ (F.unitVec v) u = F.height v := rfl
  rw [F.sq_normal, F.unit_eval, hh] at he
  rw [F.sq_normal, F.unit_eval]
  change _ = 2 * ‖F.footVec v‖ * (F.height v - inner ℝ (F.unitVec v) z)
  linarith only [he]

/-- The common cell in normal coordinates is exactly the finite region
cut out by the incident cofaces. -/
theorem dual_region (F : VF M k) :
    region F.unitVec F.height = (fun z : F.space => F.o + z.val) ⁻¹' F.dual := by
  ext z
  obtain ⟨p, hp⟩ := F.nonempty
  have hx (q) (hq : q ∈ F.B) :
      sqDist (F.o + z.val).ofLp (M.site p) = sqDist (F.o + z.val).ofLp (M.site q) :=
    (F.sq_normal_base z hp).trans (F.sq_normal_base z hq).symm
  rw [Set.mem_preimage, F.mem_dual_iff_next hp hx, region, Set.mem_ofPred_eq]
  refine forall_congr' fun v => ?_
  rw [F.sq_normal_base z hp, ← sub_nonneg, ← sub_nonneg (b := F.rad + ‖z.val‖^2),
    F.signed_bisector, mul_nonneg_iff_of_pos_left (mul_pos (by norm_num) (F.footVec_pos v))]

/-- Equality in one of the normalized halfspaces cuts out the dual of the
enlarged simplex, including any lower-dimensional boundary points. -/
theorem dual_plane (F : VF M k) (v : F.Next) :
    (fun z : F.space => F.o + z.val) ''
      {z | z ∈ region F.unitVec F.height ∧ innerSL ℝ (F.unitVec v) z = F.height v} =
    (F.up v).dual := by
  obtain ⟨p, hp⟩ := F.nonempty
  have heq (z : F.space) (hz : F.o + z.val ∈ F.dual) :
      innerSL ℝ (F.unitVec v) z = F.height v ↔ (F.o + z.val).ofLp ∈ cell M v.val := by
    have hr : F.rad + ‖z.val‖^2 = periodicError M (F.o + z.val).ofLp :=
      (F.sq_normal_base z hp).symm.trans (hz p hp)
    change _ ↔ sqDist _ _ = _
    rw [← hr, ← sub_eq_zero (b := F.rad + ‖z.val‖^2), F.signed_bisector, mul_eq_zero,
      or_iff_right (mul_pos (by norm_num) (F.footVec_pos v)).ne', sub_eq_zero, eq_comm]
  rw [F.dual_region]
  ext x
  constructor
  · rintro ⟨z, ⟨hz, he⟩, rfl⟩
    intro q hq
    rcases mem_insert.mp hq with rfl | hq
    · exact (heq z hz).mp he
    · exact hz q hq
  · intro hx
    have h : x ∈ F.dual := fun q hq => hx q (mem_insert_of_mem hq)
    let z : F.space := ⟨x - F.o, F.dual_in_space h⟩
    have hz : F.o + z.val = x := add_sub_cancel _ _
    have hz' : F.o + z.val ∈ F.dual := hz.symm ▸ h
    refine ⟨z, ⟨hz', (heq z hz').mpr ?_⟩, hz⟩
    rw [hz]
    exact hx _ (mem_insert_self _ _)

end ConwaySloane.Three.VF
end
end
