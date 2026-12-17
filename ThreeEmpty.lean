module

public import ThreeGeneric
public import ThreeLabels
public import ThreePeriodic

/-!
# Empty spheres under periodization

A squared covering radius below 1/4 excludes two translates of the same
site from an empty sphere. The five-point determinant therefore only has
to be tested on tuples with distinct labels.
-/

@[expose] public section
noncomputable section

namespace ConwaySloane.Three

/-- No empty sphere has five distinct sites on its boundary. -/
def Simplicial (M : UnitMotif) : Prop :=
  ∀ (x : Point 3) (a : Fin 5 → M.Index), Function.Injective a →
    (∀ i, sqDist x (M.site (a i)) = periodicError M x) → False

/-- Translating the source and all sites together reduces the estimate
on all of space to an estimate in the fundamental cube. -/
theorem periodicError_periodize_rep_le (C : Codebook 3) (x : Point 3) :
    periodicError (periodize C) x ≤ error C (representative x) := by
  apply Finset.le_inf'
  intro y hy
  obtain ⟨p, rfl⟩ := original_site_mem C hy
  refine (periodicError_le _ x (p.1, p.2 + fun j => ⌊x j⌋)).trans_eq ?_
  unfold sqDist
  apply Finset.sum_congr rfl
  intro j _
  simp only [UnitMotif.site, representative, Pi.add_apply, Int.cast_add, Int.fract]
  ring

private theorem close_coord {x y : Point 3} (h : sqDist x y < 1 / 4) (j : Fin 3) :
    x j - y j < 1 / 2 ∧ -1 / 2 < x j - y j := by
  have ht : (x j - y j) ^ 2 < (1 / 4 : ℝ) :=
    (Finset.single_le_sum (f := fun k => (x k - y k) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ j)).trans_lt h
  constructor <;> nlinarith

/-- In a ball of radius strictly less than 1/2 there is at most one lift
of each representative. -/
theorem UnitMotif.close_lift_eq {M : UnitMotif} {x : Point 3} {p q : M.Index}
    (h : p.1 = q.1) (hp : sqDist x (M.site p) < 1 / 4)
    (hq : sqDist x (M.site q) < 1 / 4) : p = q := by
  refine Prod.ext h ?_
  funext k
  have ha := close_coord hp k
  have hb := close_coord hq k
  simp only [UnitMotif.site, h] at ha hb
  have h₁ : (p.2 k : ℝ) < (q.2 k : ℝ) + 1 := by linarith only [ha.2, hb.1]
  have h₂ : (q.2 k : ℝ) < (p.2 k : ℝ) + 1 := by linarith only [ha.1, hb.2]
  have h₃ : p.2 k < q.2 k + 1 := by exact_mod_cast h₁
  have h₄ : q.2 k < p.2 k + 1 := by exact_mod_cast h₂
  omega

variable {ι : Type} [Fintype ι] [Nonempty ι] {u : ι → Point 3}

/-- Fineness and genericity together exclude empty cospheres everywhere
in the periodized configuration, including across period boundaries. -/
theorem simplicial_of_generic (hg : Generic u)
    (hf : ∀ x ∈ cube 3, error (labelled u) x < 1 / 4) :
    Simplicial (periodize (labelled u)) := by
  intro x a ha he
  have hx : representative x ∈ cube 3 :=
    ⟨fun _ => Int.fract_nonneg _, fun _ => (Int.fract_lt_one _).le⟩
  have hr := (periodicError_periodize_rep_le (labelled u) x).trans_lt (hf _ hx)
  have hlab (i : Fin 5) : ∃ t : ι, representative (u t) = (a i).1.val := by
    obtain ⟨y, hy, heq⟩ := Finset.mem_image.mp (a i).1.property
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hy
    exact ⟨t, heq⟩
  choose l hl using hlab
  have hl_inj : Function.Injective l := by
    intro i j hij
    apply ha
    refine UnitMotif.close_lift_eq ?_ ((he i).trans_lt hr) ((he j).trans_lt hr)
    apply Subtype.ext
    rw [← hl i, ← hl j, hij]
  let k (i : Fin 5) (j : Fin 3) := (a i).2 j - ⌊u (l i) j⌋
  apply hg.not_cospherical l hl_inj k x (periodicError (periodize (labelled u)) x)
  intro i
  rw [← he i]
  unfold sqDist
  apply Finset.sum_congr rfl
  intro j _
  simp only [UnitMotif.site, ← hl i, representative, Int.fract, k, Int.cast_sub]
  ring

end ConwaySloane.Three
end
end
