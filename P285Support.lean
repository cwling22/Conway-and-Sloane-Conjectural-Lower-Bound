module

public import P285Poisson
import Mathlib.Data.Pi.Interval
import Mathlib.Data.Int.Interval

/-!
# Compactly supported pair sums

Only a finite box of integer translates can contribute within a fixed
radius, for any shift and any strictly positive cubic period.
-/

@[expose] public section
noncomputable section

namespace ConwaySloane.Paper285

theorem summable_compact {L : ℝ} (hL : 0 < L) (x : E) (R : ℝ)
    (V : CubicIndex → ℝ) (hv : ∀ n, R ≤ ‖x + L • lattice n‖ → V n = 0) :
    Summable V := by
  let N := ⌈(R + ‖x‖) / L⌉
  refine summable_of_ne_finset_zero
    (s := Finset.Icc (fun _ => -N) (fun _ => N)) fun n hn => hv n ?_
  by_contra! h
  have hb : ‖lattice n‖ ≤ (R + ‖x‖) / L := by
    rw [le_div_iff₀ hL, mul_comm, ← Real.norm_of_nonneg hL.le, ← norm_smul]
    have ht := norm_sub_le (x + L • lattice n) x
    rw [add_sub_cancel_left] at ht
    exact ht.trans (add_le_add_left h.le _)
  have hc (i : Fin 3) : -(N : ℝ) ≤ (n i : ℝ) ∧ (n i : ℝ) ≤ (N : ℝ) :=
    abs_le.mp ((show |(n i : ℝ)| ≤ ‖lattice n‖ from PiLp.norm_apply_le (lattice n) i).trans
      (hb.trans (Int.le_ceil _)))
  apply hn
  refine Finset.mem_Icc.mpr ⟨fun i => ?_, fun i => ?_⟩
  · exact_mod_cast (hc i).1
  · exact_mod_cast (hc i).2

end ConwaySloane.Paper285
end
end
