module

public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.Fourier.PoissonSummation
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Weighted Poisson inequality for a cubic period

The signed weights of a finite motif enter through an exact square modulus.
Retaining just the zero frequency then gives the lower bound of §4.2.
The hypothesis `ShiftedPoisson` includes convergence in both lattices.
-/

@[expose] public section
noncomputable section

open scoped ComplexConjugate

namespace ConwaySloane.Paper285

abbrev E := EuclideanSpace ℝ (Fin 3)
abbrev CubicIndex := Fin 3 → ℤ

def lattice (n : CubicIndex) : E := WithLp.toLp 2 (fun i => (n i : ℝ))

@[simp] theorem lattice_zero : lattice 0 = 0 := by ext; simp [lattice]

def phase (n : CubicIndex) (x : E) : ℂ :=
  UnitAddTorus.mFourier n (fun i => (x i : UnitAddCircle))

@[simp] theorem phase_zero (x : E) : phase 0 x = 1 := by
  rw [phase, UnitAddTorus.mFourier_zero]
  rfl

theorem phase_sub (n : CubicIndex) (x y : E) :
    phase n (x-y) = phase n x * conj (phase n y) := by
  simp only [phase, UnitAddTorus.mFourier, ContinuousMap.coe_mk, PiLp.sub_apply,
    AddCircle.coe_sub, AddCircle.fourier_apply, smul_sub]
  simp only [sub_eq_add_neg, AddCircle.toCircle_add,
    AddCircle.toCircle_neg, Circle.coe_mul, Circle.coe_inv_eq_conj, Finset.prod_mul_distrib,
    map_prod]

/-- Poisson summation with the primal period L and dual period L⁻¹. -/
def ShiftedPoisson (L : ℝ) (f F : E → ℝ) : Prop :=
  ∀ x : E, Summable (fun n => f (x + L • lattice n)) ∧
    HasSum (fun n => (F (L⁻¹ • lattice n) : ℂ) * phase n (L⁻¹ • x))
      ((L^3 * ∑' n, f (x + L • lattice n) : ℝ) : ℂ)

variable {ι : Type*} [Fintype ι]

def amplitude (x : ι → E) (w : ι → ℝ) (L : ℝ) (n : CubicIndex) : ℂ :=
  ∑ i, (w i : ℂ) * phase n (L⁻¹ • x i)

theorem weighted_poisson_sum (x : ι → E) (w : ι → ℝ) {L : ℝ} {f F : E → ℝ}
    (hp : ShiftedPoisson L f F) :
    HasSum (fun n => F (L⁻¹ • lattice n) * ‖amplitude x w L n‖^2)
      (L^3 * ∑ i, ∑ j, w i * w j * ∑' n, f (x i - x j + L • lattice n)) := by
  apply Complex.hasSum_ofReal.mp
  have h := hasSum_sum (s := Finset.univ) fun i _ =>
    hasSum_sum (s := Finset.univ) fun j _ =>
      ((hp (x i - x j)).2.mul_left ((w i : ℂ) * w j))
  simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_sum] at h ⊢
  convert h using 1
  · funext n
    rw [← Complex.ofReal_pow, Complex.sq_norm, ← Complex.mul_conj]
    simp only [amplitude, map_sum, map_mul, Complex.conj_ofReal, Finset.sum_mul, Finset.mul_sum,
      smul_sub, phase_sub]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  · simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring

theorem weighted_poisson (x : ι → E) (w : ι → ℝ) {L : ℝ} (hL : 0 < L)
    {f F : E → ℝ} (hp : ShiftedPoisson L f F) (hn : ∀ ξ, 0 ≤ F ξ) :
    F 0 * ((∑ i, w i) / L^3)^2 ≤
      (1/L^3) * ∑ i, ∑ j, w i * w j * ∑' n, f (x i - x j + L • lattice n) := by
  have hs := weighted_poisson_sum x w hp
  have h := hs.summable.le_tsum 0 fun n _ => mul_nonneg (hn _) (sq_nonneg _)
  rw [hs.tsum_eq, lattice_zero, smul_zero] at h
  have he : amplitude x w L 0 = ((∑ i, w i : ℝ) : ℂ) := by simp [amplitude]
  rw [he, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h
  field_simp
  simpa only [mul_comm, mul_left_comm, mul_assoc] using h

end ConwaySloane.Paper285
end
end
