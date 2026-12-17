module

public import P285Window
public import P285Radial

/-!
# Symmetrization of the directed savings

The reversal (i,j,n) ↦ (j,i,−n) preserves separation and the common
window. Hence the two endpoint contributions have equal sums.
-/

@[expose] public section
noncomputable section

namespace ConwaySloane.Paper285

def sepDist {N : ℕ} (x : Fin N → E) (L : ℝ) (i j : Fin N) (n : CubicIndex) : ℝ :=
  ‖x i - x j + L • lattice n‖

def Wcut (q : Bool → ℝ → ℝ) (a c : Bool) (d : ℝ) : ℝ :=
  if h ≤ d then W q a c d else 0

def base (d : ℝ) : ℝ := if h ≤ d then v * Radial.Gr d else 0

theorem Wcut_eq (q : Bool → ℝ → ℝ) (a c : Bool) (d : ℝ) :
    Wcut q a c d = base d + (pe q a d + pe q c d)/2 := by
  by_cases hd : h ≤ d
  · simp only [Wcut, base, ite_eq_left hd, W]
  · simp [Wcut, base, pe, hd]

theorem symmetrize {N : ℕ} (x : Fin N → E) (L : ℝ) (q : Bool → ℝ → ℝ)
    (a : Fin N → Bool) (U : Finset CubicIndex) (hu : ∀ n, n ∈ U ↔ -n ∈ U) :
    (∑ i, ∑ j, ∑ n ∈ U, Wcut q (a i) (a j) (sepDist x L i j n)) =
      ∑ i, ∑ j, ∑ n ∈ U, (base (sepDist x L i j n) + pe q (a i) (sepDist x L i j n)) := by
  have he : (∑ i, ∑ j, ∑ n ∈ U, pe q (a j) (sepDist x L i j n)) =
      ∑ i, ∑ j, ∑ n ∈ U, pe q (a i) (sepDist x L i j n) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    exact Finset.sum_equiv (Equiv.neg CubicIndex) hu fun n _ =>
      congrArg (pe q (a i)) (dist_reverse (x j) (x i) L n)
  simp only [Wcut_eq, Finset.sum_add_distrib, ← Finset.sum_div]
  rw [he]
  ring

end ConwaySloane.Paper285
end
end
