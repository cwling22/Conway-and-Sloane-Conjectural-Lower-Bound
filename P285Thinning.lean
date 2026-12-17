module

public import P285Window
public import P285Data

/-!
# Maximal thinning in a cubic period

The labels may include repeated points. The separation condition keeps
all noncentral translates, even for two copies of the same label.
Maximizing cardinality gives a retained witness within the open cutoff
for every omitted representative.
-/

@[expose] public section
noncomputable section

open Finset

namespace ConwaySloane.Paper285

variable {ι : Type*} {L : ℝ}

/-- Every nonzero vector of the integer lattice has length at least one. -/
theorem lattice_one_le {n : CubicIndex} (hn : n ≠ 0) : 1 ≤ ‖lattice n‖ := by
  obtain ⟨i,hi⟩ : ∃ i, n i ≠ 0 := by
    by_contra! h
    exact hn (funext h)
  have he : (1:ℤ) ≤ |n i| := by
    rcases lt_or_gt_of_ne hi with h' | h'
    · rw [abs_of_neg h']; omega
    · rw [abs_of_pos h']; omega
  have hc : (1:ℝ) ≤ |(n i:ℝ)| := by exact_mod_cast he
  exact hc.trans (PiLp.norm_apply_le (lattice n) i)

theorem shift_separated (hL : h ≤ L) (x : E) {n : CubicIndex} (hn : n ≠ 0) :
    h ≤ ‖x - x + L • lattice n‖ := by
  have hp : 0 ≤ L := le_trans (by norm_num [h]) hL
  rw [sub_self, zero_add, norm_smul, Real.norm_of_nonneg hp]
  exact hL.trans (le_mul_of_one_le_right hp (lattice_one_le hn))

def TorusSeparated (x : ι → E) (L : ℝ) (Y : Finset ι) : Prop :=
  ∀ i ∈ Y, ∀ j ∈ Y, ∀ n : CubicIndex,
    (i ≠ j ∨ n ≠ 0) → h ≤ ‖x i - x j + L • lattice n‖

/-- A maximum-cardinality separated subfamily with the short-distance
witnesses required in Section 2. -/
structure Thinning (x : ι → E) (L : ℝ) where
  kept : Finset ι
  separated : TorusSeparated x L kept
  maximal : ∀ Y : Finset ι, TorusSeparated x L Y → Y.card ≤ kept.card
  witness : ∀ i ∉ kept, ∃ j ∈ kept, ∃ n : CubicIndex, ‖x i - x j + L • lattice n‖ < h

theorem exists_thinning [Fintype ι] (x : ι → E) (hL : h ≤ L) : Nonempty (Thinning x L) := by
  classical
  let choices := (univ : Finset ι).powerset.filter (TorusSeparated x L)
  have hmem (Y : Finset ι) : Y ∈ choices ↔ TorusSeparated x L Y := by
    simp [choices]
  have hne : choices.Nonempty := ⟨∅, (hmem _).mpr (by simp [TorusSeparated])⟩
  obtain ⟨Y,hy,hmax⟩ := exists_max_image choices card hne
  have hs := (hmem Y).mp hy
  refine ⟨⟨Y, hs, fun Z hz => hmax Z ((hmem Z).mpr hz), ?_⟩⟩
  intro i hi
  by_contra! hall
  have hin : TorusSeparated x L (insert i Y) := by
    intro j hj k hk n hne'
    rcases mem_insert.mp hj with rfl | hj' <;> rcases mem_insert.mp hk with rfl | hk'
    · exact shift_separated hL _ (hne'.resolve_left (not_not.mpr rfl))
    · exact hall k hk' n
    · rw [dist_reverse]
      exact hall j hj' (-n)
    · exact hs j hj' k hk' n hne'
  have hc := hmax _ ((hmem _).mpr hin)
  rw [card_insert_of_notMem hi] at hc
  omega

namespace Thinning

variable {x : ι → E} (D : Thinning x L)

/-- Reindex the retained representatives as a finite sequence. -/
def labels : Fin D.kept.card ≃ ↥D.kept := (Fintype.equivFinOfCardEq (Fintype.card_coe _)).symm

def sites (i : Fin D.kept.card) : E := x (D.labels i).val

theorem sites_separated (i j : Fin D.kept.card) (n : CubicIndex) (hne : i ≠ j ∨ n ≠ 0) :
    h ≤ ‖D.sites i - D.sites j + L • lattice n‖ :=
  D.separated _ (D.labels i).property _ (D.labels j).property n
    (hne.imp_left fun hij he => hij (D.labels.injective (Subtype.ext he)))

/-- The distance bound applies to any two distinct lifted labels. -/
theorem lifts_separated (p q : Fin D.kept.card × CubicIndex) (hne : p ≠ q) :
    h ≤ dist (D.sites p.1 + L • lattice p.2) (D.sites q.1 + L • lattice q.2) := by
  have hn : p.1 ≠ q.1 ∨ p.2 - q.2 ≠ 0 := by
    by_contra! h
    exact hne (Prod.ext h.1 (sub_eq_zero.mp h.2))
  have hs := D.sites_separated p.1 q.1 _ hn
  have he : lattice (p.2-q.2) = lattice p.2 - lattice q.2 := by ext; simp [lattice]
  rw [he, smul_sub] at hs
  rw [dist_eq_norm, add_sub_add_comm]
  exact hs

theorem sites_witness (i : ι) (hi : i ∉ D.kept) :
    ∃ j : Fin D.kept.card, ∃ n : CubicIndex, ‖x i - D.sites j + L • lattice n‖ < h := by
  obtain ⟨j,hj,n,hn⟩ := D.witness i hi
  obtain ⟨k,hk⟩ := D.labels.surjective ⟨j,hj⟩
  exact ⟨k,n,by simpa only [sites,hk] using hn⟩

/-- The witness for an omitted center can be fixed once and repeated
under every lattice translation. -/
theorem periodic_witness (i : ι) (hi : i ∉ D.kept) :
    ∃ j : Fin D.kept.card, ∃ n : CubicIndex, ∀ a : CubicIndex,
      dist (x i + L • lattice a) (D.sites j + L • lattice (a-n)) < h := by
  obtain ⟨j,n,hn⟩ := D.sites_witness i hi
  refine ⟨j,n,fun a => ?_⟩
  have he : lattice (a-n) = lattice a - lattice n := by ext; simp [lattice]
  rw [dist_eq_norm, he, smul_sub,
    show x i + L • lattice a - (D.sites j + (L • lattice a - L • lattice n)) =
      x i - D.sites j + L • lattice n by abel]
  exact hn

theorem nonempty [Nonempty ι] : D.kept.Nonempty := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  by_cases hi : i ∈ D.kept
  · exact ⟨i,hi⟩
  obtain ⟨j,hj,_⟩ := D.witness i hi
  exact ⟨j,hj⟩

theorem density_le [Fintype ι] (hc : (Fintype.card ι : ℝ) ≤ L^3) :
    (D.kept.card : ℝ) ≤ L^3 :=
  le_trans (Nat.cast_le.mpr (card_le_univ D.kept)) hc

end Thinning
end ConwaySloane.Paper285
end
end
