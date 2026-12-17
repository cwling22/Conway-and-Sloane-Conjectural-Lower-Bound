module

public import P285Period
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Shifted Poisson summation in three dimensions

The Fourier coefficients of the periodization are precisely the sampled
Fourier transform. Schwartz decay on both lattices permits pointwise
Fourier inversion on the torus. Rescaling gives every positive cubic period.
-/

@[expose] public section
noncomputable section

open MeasureTheory FourierTransform
open scoped SchwartzMap Real RealInnerProductSpace

namespace ConwaySloane.Paper285

theorem phase_eq_char (n : CubicIndex) (x : E) :
    phase n x = (Real.fourierChar ⟪x, lattice n⟫ : ℂ) := by
  simp only [phase, UnitAddTorus.mFourier, ContinuousMap.coe_mk, AddCircle.fourier_coe_apply,
    Real.fourierChar_apply, PiLp.inner_apply, Real.inner_apply, lattice,
    Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum, Finset.sum_mul, Complex.exp_sum]
  refine Finset.prod_congr rfl fun i _ => congrArg Complex.exp ?_
  push_cast
  ring

theorem periodization_coeff (g : 𝓢(E, ℂ)) (G : C(UnitAddTorus (Fin 3), ℂ))
    (hG : ∀ x : Coord, G (toTorus x) = ∑' n, g (WithLp.toLp 2 x + lattice n))
    (n : CubicIndex) :
    UnitAddTorus.mFourierCoeff G n = 𝓕 g (lattice n) := by
  let f (x : E) := Real.fourierChar (-⟪x, lattice n⟫) • g x
  have hf : Integrable f := (Real.fourierIntegral_convergent_iff _).mpr g.integrable
  have hm := PiLp.volume_preserving_toLp (Fin 3)
  have he (x : Coord) (m : CubicIndex) :
      f (WithLp.toLp 2 (x + (lattice m).ofLp)) =
      UnitAddTorus.mFourier (-n) (toTorus x) * g (WithLp.toLp 2 x + lattice m) := by
    have hl : lattice (-n) = -lattice n := by ext; simp [lattice]
    have hh := phase_eq_char (-n) (WithLp.toLp 2 (x + (lattice m).ofLp))
    rw [hl, inner_neg_right] at hh
    change UnitAddTorus.mFourier (-n) (toTorus (x + (lattice m).ofLp)) = _ at hh
    rw [toTorus_shift] at hh
    unfold f
    rw [Circle.smul_def, smul_eq_mul, ← hh]
    rfl
  rw [SchwartzMap.fourier_coe, Real.fourier_eq, ← hm.integral_comp
    (MeasurableEquiv.toLp 2 Coord).measurableEmbedding f,
    UnitAddTorus.mFourierCoeff_eq_integral _ _ (fun _ => -1)]
  refine Eq.trans ?_ (integral_periodization (f ∘ WithLp.toLp 2)
    ((hm.integrable_comp hf.aestronglyMeasurable).mpr hf))
  simp only [neg_add_cancel]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun x => ?_
  change UnitAddTorus.mFourier (-n) (toTorus x) • G (toTorus x) = _
  rw [hG, smul_eq_mul, ← tsum_mul_left]
  exact tsum_congr fun m => (he x m).symm

theorem poisson_unit (g : 𝓢(E, ℂ)) (x : E) :
    HasSum (fun n => 𝓕 g (lattice n) * phase n x) (∑' n, g (x + lattice n)) := by
  obtain ⟨G, hG⟩ := periodization_on_torus g
  have hs : Summable (UnitAddTorus.mFourierCoeff G) := by
    have h := summable_lattice (𝓕 g) 0
    exact h.congr fun n => by rw [zero_add, periodization_coeff g G hG]
  have h := UnitAddTorus.hasSum_mFourier_series_apply_of_summable hs (toTorus x.ofLp)
  rw [hG] at h
  exact h.congr_fun fun n => by rw [periodization_coeff g G hG]; rfl

private def stretch {L : ℝ} (hL : 0 < L) : E ≃L[ℝ] E where
  toFun x := L • x
  invFun x := L⁻¹ • x
  left_inv x := inv_smul_smul₀ hL.ne' x
  right_inv x := smul_inv_smul₀ hL.ne' x
  map_add' x y := smul_add _ _ _
  map_smul' c x := smul_comm L c x
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private theorem fourier_stretch {L : ℝ} (hL : 0 < L) (g : 𝓢(E, ℂ)) (ξ : E) :
    𝓕 (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (stretch hL) g) ξ =
      ((L^3 : ℝ) : ℂ)⁻¹ * 𝓕 g (L⁻¹ • ξ) := by
  rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, Real.fourier_eq, Real.fourier_eq]
  have hi := Measure.integral_comp_smul_of_nonneg volume
    (fun x => Real.fourierChar (-⟪x, L⁻¹ • ξ⟫) • g x) L (hR := hL.le)
  rw [show Module.finrank ℝ E = 3 by simp [E], Complex.real_smul, Complex.ofReal_inv] at hi
  rw [← hi]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun x => ?_
  dsimp only
  rw [real_inner_smul_right, real_inner_smul_left, inv_mul_cancel_left₀ hL.ne']
  rfl

theorem schwartz_poisson {L : ℝ} (hL : 0 < L) {f F : E → ℝ} (g : 𝓢(E, ℂ))
    (hg : ∀ x, g x = (f x : ℂ)) (hF : ∀ ξ, 𝓕 g ξ = (F ξ : ℂ)) :
    ShiftedPoisson L f F := by
  intro x
  let u := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (stretch hL) g
  have he (n : CubicIndex) :
      u (L⁻¹ • x + lattice n) = (f (x + L • lattice n) : ℂ) := by
    unfold u
    rw [SchwartzMap.compCLMOfContinuousLinearEquiv_apply]
    change g (L • (L⁻¹ • x + lattice n)) = _
    rw [smul_add, smul_inv_smul₀ hL.ne', hg]
  refine ⟨Complex.summable_ofReal.mp ((summable_lattice u (L⁻¹ • x)).congr he), ?_⟩
  have hs := (poisson_unit u (L⁻¹ • x)).mul_left ((L^3 : ℝ) : ℂ)
  rw [Complex.ofReal_mul, Complex.ofReal_tsum, ← tsum_congr he]
  refine hs.congr_fun fun n => ?_
  rw [show 𝓕 u (lattice n) = _ from fourier_stretch hL g _, hF]
  rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast (pow_pos hL 3).ne'), one_mul]

end ConwaySloane.Paper285
end
end

