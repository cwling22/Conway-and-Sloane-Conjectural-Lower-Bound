module

public import P285Fourier
public import P285Pairs
public import P285Polynomial
public import P285Scalar
public import P285Schwartz

/-!
# Weighted energy inequality with an explicit positive Fourier transform

There are no analytic or numerical assumptions on the test function.
The comparison hypothesis applies to every translated pair except the
untranslated diagonal. The density of the diagonal is counted exactly.
-/

@[expose] public section
noncomputable section

open FourierTransform
open scoped SchwartzMap Real
namespace ConwaySloane.Paper285

theorem fhat_positive (w : E) : 0 < fhat w := by
  have ht : 0 < t := by norm_num [t]
  have hq : 0 < Q (π^2 * ‖w‖^2 / t) := Q_pos (by positivity)
  exact mul_pos (mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.exp_pos _)) hq

theorem kernel_poisson {L : ℝ} (hL : 0 < L) :
    ShiftedPoisson L f fhat := by
  obtain ⟨g, hg⟩ := f_schwartz
  apply schwartz_poisson hL g hg
  intro w
  rw [SchwartzMap.fourier_coe]
  have he : (⇑g) = fun x => (f x : ℂ) := funext hg
  rw [he, fourier_f]

theorem kernel_energy {ι : Type} [Fintype ι] (x : ι → E) (w : ι → ℝ)
    {L : ℝ} (hL : 0 < L) (V : ι → ι → CubicIndex → ℝ)
    (hsum : ∀ i j, Summable (V i j)) (hdiag : ∀ i, V i i 0 = 0)
    (hv : ∀ i j n, (i ≠ j ∨ n ≠ 0) →
      w i * w j * f (x i - x j + L • lattice n) ≤ V i j n) :
    fhat0 * ((∑ i, w i) / L^3)^2 - P 0 * ((∑ i, (w i)^2) / L^3) ≤
      (1/L^3) * ∑ i, ∑ j, ∑' n, V i j n := by
  have he := weighted_offdiag x w hL (kernel_poisson hL)
    (fun ξ => (fhat_positive ξ).le) V hsum hdiag hv
  have ha : fhat 0 = fhat0 := by simp [fhat, fhat0_eq]
  have hb : f 0 = P 0 := by simp [f]
  rw [ha, hb] at he
  exact he

end ConwaySloane.Paper285
end
end
