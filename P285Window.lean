module

public import P285Poisson
import Mathlib.Data.Pi.Interval
import Mathlib.Data.Int.Interval

/-!
# A common symmetric window of translates

A single integer box bounds all displacements relevant to a finite motif.
Reversing an ordered pair negates the lattice index and preserves distance.
-/

@[expose] public section
noncomputable section

namespace ConwaySloane.Paper285

theorem dist_reverse (x y : E) (L : ℝ) (n : CubicIndex) :
    ‖x - y + L • lattice n‖ = ‖y - x + L • lattice (-n)‖ := by
  have hn : lattice (-n) = -lattice n := by ext; simp [lattice]
  rw [← norm_neg (x - y + L • lattice n), neg_add, neg_sub, hn, smul_neg]

theorem exists_window {N : ℕ} (x : Fin N → E) {L : ℝ} (hL : 0 < L) (R : ℝ) :
    ∃ U : Finset CubicIndex, (∀ n, n ∈ U ↔ -n ∈ U) ∧
      ∀ i j n, ‖x i - x j + L • lattice n‖ < R → n ∈ U := by
  let C := ∑ i, ∑ j, ‖x i - x j‖
  let b : CubicIndex := fun _ => ⌈(R + C) / L⌉
  refine ⟨Finset.Icc (-b) b, ?_, ?_⟩
  · intro n
    rw [Finset.mem_Icc, Finset.mem_Icc, neg_le_neg_iff, neg_le, and_comm]
  intro i j n h
  have hc : ‖x i - x j‖ ≤ C :=
    (Finset.single_le_sum (f := fun t => ‖x i - x t‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (f := fun t => ∑ s, ‖x t - x s‖)
          (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ i))
  have hb : ‖lattice n‖ ≤ (R + C) / L := by
    rw [le_div_iff₀ hL, mul_comm, ← Real.norm_of_nonneg hL.le, ← norm_smul]
    have ht := norm_sub_le (x i - x j + L • lattice n) (x i - x j)
    rw [add_sub_cancel_left] at ht
    exact ht.trans (add_le_add h.le hc)
  have he (k : Fin 3) : -(b k : ℝ) ≤ (n k : ℝ) ∧ (n k : ℝ) ≤ (b k : ℝ) :=
    abs_le.mp ((show |(n k : ℝ)| ≤ ‖lattice n‖ from PiLp.norm_apply_le (lattice n) k).trans
      (hb.trans (Int.le_ceil _)))
  refine Finset.mem_Icc.mpr ⟨fun k => ?_, fun k => ?_⟩
  · change -b k ≤ n k
    exact_mod_cast (he k).1
  · exact_mod_cast (he k).2

end ConwaySloane.Paper285
end
end
