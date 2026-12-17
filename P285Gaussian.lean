module

public import P285Poisson
public import P285Q
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Rapid decay of Gaussian polynomial kernels

After differentiation, a Gaussian times a function of temperate growth
is again the same Gaussian times a function of temperate growth. The
argument works for real normed target spaces, including the spaces of
linear maps needed at each successive derivative.
-/

@[expose] public section
noncomputable section

open scoped SchwartzMap ContDiff
open Function

namespace ConwaySloane.Paper285

/-- Radial kernel of Section 4.2. -/
def f (x : E) : ℝ := Real.exp (-t * ‖x‖^2) * P (t * ‖x‖^2)

private theorem power_gaussian {a : ℝ} (ha : 0 < a) (n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    (1+r)^n * Real.exp (-a * r^2) ≤ Real.exp (1+1/a) * n.factorial := by
  have hb : 1 + r + -a * r^2 ≤ 1 + 1/a := by
    rcases le_total r (1/a) with h | h
    · linarith [mul_nonneg ha.le (sq_nonneg r)]
    · have h' := mul_le_mul_of_nonneg_right ((div_le_iff₀ ha).mp h) hr
      linarith [show 0 ≤ 1/a by positivity]
  have hp := Real.pow_div_factorial_le_exp (1+r) (by positivity) n
  calc
    _ ≤ (Real.exp (1+r) * n.factorial) * Real.exp (-a * r^2) :=
      mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity)).mp hp) (by positivity)
    _ = Real.exp (1+r + -a * r^2) * n.factorial := by
      rw [Real.exp_add (1+r) (-a*r^2)]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hb) (by positivity)

section
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

private theorem temperate_fderiv {h : E → V} (hh : h.HasTemperateGrowth) :
    (fderiv ℝ h).HasTemperateGrowth := by
  refine ⟨(contDiff_infty_iff_fderiv.mp hh.1).2, fun n => ?_⟩
  obtain ⟨k,C,hb⟩ := hh.2 (n+1)
  exact ⟨k,C,fun x => by rw [norm_iteratedFDeriv_fderiv]; exact hb x⟩

private theorem factor_fderiv {u : E → ℝ} (hu : u.HasTemperateGrowth)
    {h : E → V} (hh : h.HasTemperateGrowth) :
    ∃ H : E → E →L[ℝ] V, H.HasTemperateGrowth ∧
      fderiv ℝ (fun x => Real.exp (u x) • h x) =
        fun x => Real.exp (u x) • H x := by
  let H (x : E) := fderiv ℝ h x + (fderiv ℝ u x).smulRight (h x)
  refine ⟨H, (temperate_fderiv hh).add
    ((StrongDual.smulRightL ℝ E V).bilinear_hasTemperateGrowth (temperate_fderiv hu) hh), ?_⟩
  funext x
  have hu' := ((contDiff_infty_iff_fderiv.mp hu.1).1 x).hasFDerivAt
  have hh' := ((contDiff_infty_iff_fderiv.mp hh.1).1 x).hasFDerivAt
  refine (hu'.exp.smul hh').fderiv.trans ?_
  simp only [H, smul_add]
  congr 1
  ext y
  change (Real.exp (u x) * fderiv ℝ u x y) • h x = Real.exp (u x) • (fderiv ℝ u x y • h x)
  rw [smul_smul]

private theorem gaussian_decay {a : ℝ} (ha : 0 < a)
    {h : E → V} (hh : h.HasTemperateGrowth) (k n : ℕ) :
    ∃ C : ℝ, ∀ x : E, ‖x‖^k *
      ‖iteratedFDeriv ℝ n (fun y => Real.exp (-a * ‖y‖^2) • h y) x‖ ≤ C := by
  induction n generalizing V with
  | zero =>
    obtain ⟨j,C,hC,hb⟩ := hh.norm_iteratedFDeriv_le_uniform 0
    refine ⟨C * (Real.exp (1+1/a) * (k+j).factorial), fun x => ?_⟩
    have hhx := hb 0 le_rfl x
    rw [norm_iteratedFDeriv_zero] at hhx
    rw [norm_iteratedFDeriv_zero, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    calc
      _ ≤ (1+‖x‖)^k * (Real.exp (-a * ‖x‖^2) * (C * (1+‖x‖)^j)) := by
        gcongr
        exact le_add_of_nonneg_left zero_le_one
      _ = C * ((1+‖x‖)^(k+j) * Real.exp (-a * ‖x‖^2)) := by rw [pow_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (power_gaussian ha _ (norm_nonneg x)) hC
  | succ n ih =>
    have hu : HasTemperateGrowth (fun x : E => -a * ‖x‖^2) :=
      (HasTemperateGrowth.const (-a)).mul (hasTemperateGrowth_norm_sq E)
    obtain ⟨H,hh',he⟩ := factor_fderiv hu hh
    obtain ⟨C,hC⟩ := ih hh'
    refine ⟨C, fun x => ?_⟩
    rw [← norm_iteratedFDeriv_fderiv, he]
    exact hC x

/-- A positive-rate Gaussian times a smooth factor of temperate growth
defines a Schwartz function. -/
theorem gaussian_schwartz {a : ℝ} (ha : 0 < a) {h : E → V} (hh : h.HasTemperateGrowth) :
    ∃ g : 𝓢(E, V), ∀ x, g x = Real.exp (-a * ‖x‖^2) • h x := by
  have hu : HasTemperateGrowth (fun x : E => -a * ‖x‖^2) :=
    (HasTemperateGrowth.const (-a)).mul (hasTemperateGrowth_norm_sq E)
  exact ⟨⟨_, hu.1.exp.smul hh.1, gaussian_decay ha hh⟩, fun x => rfl⟩

end

theorem eval_temperate (p : List ℤ) : (eval p).HasTemperateGrowth := by
  induction p with
  | nil => exact HasTemperateGrowth.zero
  | cons c p ih =>
    exact (HasTemperateGrowth.const (c:ℝ)).add (HasTemperateGrowth.id.mul ih)

theorem f_schwartz : ∃ g : 𝓢(E, ℂ), ∀ x, g x = (f x : ℂ) := by
  have hp : P.HasTemperateGrowth := by
    have he : P = fun s => eval nums s * (denom:ℝ)⁻¹ := by
      funext s
      rw [P, div_eq_mul_inv]
      rfl
    rw [he]
    exact (eval_temperate nums).mul (HasTemperateGrowth.const _)
  have hh : HasTemperateGrowth (fun x : E => (P (t * ‖x‖^2) : ℂ)) :=
    Complex.hasTemperateGrowth_ofReal.comp
      (hp.comp ((HasTemperateGrowth.const t).mul (hasTemperateGrowth_norm_sq E)))
  obtain ⟨g,hg⟩ := gaussian_schwartz (by norm_num [t] : 0 < t) hh
  exact ⟨g, fun x => by rw [hg, Complex.real_smul, f, Complex.ofReal_mul]⟩

end ConwaySloane.Paper285
end
end
