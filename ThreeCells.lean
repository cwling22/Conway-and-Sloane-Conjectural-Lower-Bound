module

public import ThreeScaling
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Data.Pi.Interval
public import Mathlib.Data.Int.Interval

/-!
# Periodic Voronoi cells

A comparison with the six axial translates bounds each cell by a unit cube.
Only a finite family of translates can then compete for nearest site.
-/

@[expose] public section
noncomputable section

namespace ConwaySloane.Three

/-- The closed periodic Voronoi cell. A point on a tie belongs to every
cell attaining the minimum there. -/
def cell (M : UnitMotif) (p : M.Index) : Set (Point 3) :=
  {x | sqDist x (M.site p) = periodicError M x}

/-- Each motif representative is tested at the 27 shifts within one
coordinate step of the chosen shift. -/
def nearSites (M : UnitMotif) (p : M.Index) : Finset M.Index :=
  Finset.univ ×ˢ Finset.Icc (p.2 - 1) (p.2 + 1)

variable {M : UnitMotif} {p q : M.Index} {x : Point 3}

theorem mem_cell_iff :
    x ∈ cell M p ↔ ∀ q : M.Index, sqDist x (M.site p) ≤ sqDist x (M.site q) := by
  constructor
  · intro hx q
    exact (show sqDist x (M.site p) = periodicError M x from hx).le.trans (periodicError_le M x q)
  · intro hx
    have : Nonempty M.Index := ⟨p⟩
    exact le_antisymm (le_ciInf hx) (periodicError_le M x p)

theorem site_mem_cell (M : UnitMotif) (p : M.Index) : M.site p ∈ cell M p := by
  rw [mem_cell_iff]
  intro q
  exact (show sqDist (M.site p) (M.site p) = 0 by simp [sqDist]).le.trans (sqDist_nonneg _ _)

theorem mem_nearSites_iff :
    q ∈ nearSites M p ↔ ∀ j, p.2 j - 1 ≤ q.2 j ∧ q.2 j ≤ p.2 j + 1 := by
  simp only [nearSites, Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_Icc,
    Pi.le_def, Pi.sub_apply, Pi.one_apply, Pi.add_apply, forall_and]

private def axial (p : M.Index) (i : Fin 3) (k : ℤ) : M.Index :=
  (p.1, fun j => p.2 j + if j = i then k else 0)

private theorem axial_near (p : M.Index) (i : Fin 3) {k : ℤ} (hk : -1 ≤ k) (hk' : k ≤ 1) :
    axial p i k ∈ nearSites M p := by
  rw [mem_nearSites_iff]
  intro j
  simp only [axial]
  split <;> omega

private theorem sqDist_axial (p : M.Index) (x : Point 3) (i : Fin 3) (k : ℤ) :
    sqDist x (M.site (axial p i k)) - sqDist x (M.site p) =
      (k : ℝ) ^ 2 - 2 * k * (x i - M.site p i) := by
  unfold sqDist
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
  · simp [axial, UnitMotif.site]
    ring
  · intro j _ hji
    simp [axial, UnitMotif.site, hji]
  · simp

private theorem near_coord_bound
    (hx : ∀ q ∈ nearSites M p, sqDist x (M.site p) ≤ sqDist x (M.site q)) (i : Fin 3) :
    |x i - M.site p i| ≤ 1 / 2 := by
  have hp := sub_nonneg.mpr (hx _ (axial_near p i (k := 1) (by decide) (by decide)))
  have hn := sub_nonneg.mpr (hx _ (axial_near p i (k := -1) (by decide) (by decide)))
  rw [sqDist_axial] at hp hn
  norm_num at hp hn
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Nearest-site points are within half a period in each coordinate. -/
theorem cell_coord_bound (hx : x ∈ cell M p) (i : Fin 3) :
    |x i - M.site p i| ≤ 1 / 2 :=
  near_coord_bound (fun q _ => mem_cell_iff.mp hx q) i

/-- A nearest site for a point in the box around p must belong to the
finite set of nearby translates. This also handles points of equality. -/
theorem near_of_box_of_mem_cell
    (hx : ∀ i, |x i - M.site p i| ≤ 1 / 2) (hq : x ∈ cell M q) :
    q ∈ nearSites M p := by
  rw [mem_nearSites_iff]
  intro i
  obtain ⟨h₁, h₂⟩ := abs_le.mp (hx i)
  obtain ⟨h₃, h₄⟩ := abs_le.mp (cell_coord_bound hq i)
  obtain ⟨hp0, hp1⟩ := M.inCube _ p.1.property i
  obtain ⟨hq0, hq1⟩ := M.inCube _ q.1.property i
  simp only [UnitMotif.site] at h₁ h₂ h₃ h₄
  have ha : p.2 i - 2 < q.2 i := by
    exact_mod_cast (show (p.2 i : ℝ) - 2 < q.2 i by linarith)
  have hb : q.2 i < p.2 i + 2 := by
    exact_mod_cast (show (q.2 i : ℝ) < p.2 i + 2 by linarith)
  omega

/-- A finite family of squared-distance comparisons defines the entire
cell. No extra bounding-box inequalities are needed. -/
theorem mem_cell_iff_near :
    x ∈ cell M p ↔ ∀ q ∈ nearSites M p, sqDist x (M.site p) ≤ sqDist x (M.site q) := by
  refine ⟨fun hx q _ => mem_cell_iff.mp hx q, fun hx => ?_⟩
  obtain ⟨q, hq⟩ := periodicError_attained M x
  have hn : q ∈ nearSites M p := near_of_box_of_mem_cell (near_coord_bound hx) hq.symm
  exact le_antisymm ((hx q hn).trans_eq hq.symm) (periodicError_le M x p)

/-- Bisector comparisons are affine inequalities in the source coordinates. -/
theorem sqDist_le_iff_halfspace (x a b : Point 3) :
    sqDist x a ≤ sqDist x b ↔
      (∑ i, 2 * (b i - a i) * x i) ≤ (∑ i, (b i ^ 2 - a i ^ 2)) := by
  have he : sqDist x b - sqDist x a =
      (∑ i, (b i ^ 2 - a i ^ 2)) - (∑ i, 2 * (b i - a i) * x i) := by
    unfold sqDist
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [← sub_nonneg, he, sub_nonneg]

/-- A periodic cell is the intersection of closed affine halfspaces.
There are 27 comparisons per motif representative. -/
theorem cell_eq_halfspaces (M : UnitMotif) (p : M.Index) :
    cell M p = ⋂ q ∈ nearSites M p, {x : Point 3 |
      (∑ i, 2 * (M.site q i - M.site p i) * x i) ≤
        (∑ i, (M.site q i ^ 2 - M.site p i ^ 2))} := by
  ext x
  simp only [mem_cell_iff_near, Set.mem_iInter, Set.mem_ofPred, sqDist_le_iff_halfspace]

theorem cell_closed (M : UnitMotif) (p : M.Index) : IsClosed (cell M p) := by
  rw [cell_eq_halfspaces]
  refine isClosed_iInter fun q => isClosed_iInter fun _ => ?_
  exact isClosed_le (continuous_finsetSum _ fun i _ =>
    continuous_const.mul (continuous_apply i)) continuous_const

theorem cell_compact (M : UnitMotif) (p : M.Index) : IsCompact (cell M p) := by
  have hc : IsCompact (Set.Icc (fun i => M.site p i - 1 / 2) (fun i => M.site p i + 1 / 2)) :=
    isCompact_Icc
  refine hc.of_isClosed_subset (cell_closed M p) fun x hx => ⟨fun i => ?_, fun i => ?_⟩
  · linarith [(abs_le.mp (cell_coord_bound hx i)).1]
  · linarith [(abs_le.mp (cell_coord_bound hx i)).2]

theorem cell_convex (M : UnitMotif) (p : M.Index) : Convex ℝ (cell M p) := by
  rw [cell_eq_halfspaces]
  refine convex_iInter fun q => convex_iInter fun _ => ?_
  intro x hx y hy a b ha hb hab
  simp only [Set.mem_ofPred] at hx hy ⊢
  have hc := add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
  rw [← add_mul, hab, one_mul] at hc
  refine le_trans (le_of_eq ?_) hc
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Strict comparison against all other nearby sites suffices for interior
membership, since only finitely many inequalities need to persist. -/
theorem mem_interior_cell_of_strict
    (hx : ∀ q ∈ nearSites M p, q ≠ p → sqDist x (M.site p) < sqDist x (M.site q)) :
    x ∈ interior (cell M p) := by
  let U := ⋂ q ∈ (nearSites M p).erase p,
    {z : Point 3 | sqDist z (M.site p) < sqDist z (M.site q)}
  have hc (q : M.Index) : Continuous (fun z => sqDist z (M.site q)) :=
    continuous_finsetSum _ fun i _ => ((continuous_apply i).sub continuous_const).pow 2
  have ho : IsOpen U := isOpen_biInter_finset fun q _ => isOpen_lt (hc p) (hc q)
  have hu : x ∈ U := Set.mem_iInter₂.mpr fun q hq =>
    hx q (Finset.mem_erase.mp hq).2 (Finset.mem_erase.mp hq).1
  apply mem_interior_iff_mem_nhds.mpr
  refine Filter.mem_of_superset (ho.mem_nhds hu) fun y hy => mem_cell_iff_near.mpr ?_
  intro q hq
  by_cases he : q = p
  · rw [he]
  · exact le_of_lt (Set.mem_iInter₂.mp hy q (Finset.mem_erase.mpr ⟨he, hq⟩))

/-- Each periodic cell has its generating site in its interior. -/
theorem site_mem_interior_cell (M : UnitMotif) (p : M.Index) :
    M.site p ∈ interior (cell M p) := by
  apply mem_interior_cell_of_strict
  intro q _ hq
  rw [show sqDist (M.site p) (M.site p) = 0 by simp [sqDist]]
  refine lt_of_le_of_ne (sqDist_nonneg _ _) fun he => hq (M.site_injective ?_)
  ext i
  have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp
    (show (∑ j, (M.site p j - M.site q j) ^ 2) = 0 from he.symm) i (Finset.mem_univ _)
  exact (sub_eq_zero.mp (sq_eq_zero_iff.mp hi)).symm

end ConwaySloane.Three
end
end
