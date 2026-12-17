module

public import P285Omission
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Short rays and excess counts

Equation (2) is a pointwise calculation along one ray, followed by
integration. The result below applies to any finite measure on the
rays and any measurable nonnegative first-hit distances.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
namespace ConwaySloane.Paper285

def shell (d r : ℝ) : ℝ := max (r^3 - d^3) 0

def shortRay (d : ℝ) : ℝ := if d ≤ A then -F d else 0

private lemma shell_zero {d r : ℝ} (hd : r ≤ d) (hr : 0 ≤ r) : shell d r = 0 :=
  max_eq_right (sub_nonpos.mpr (pow_le_pow_left₀ hr hd 3))

private lemma shell_integral_zero {d u : ℝ} (hu : 0 ≤ u) (hd : u ≤ d) :
    (∫ r in (0:ℝ)..u, 2*r*shell d r) = 0 := by
  refine Eq.trans (intervalIntegral.integral_congr (g := fun _ => 0) ?_)
    intervalIntegral.integral_zero
  intro r hr
  rw [Set.uIcc_of_le hu] at hr
  simp [shell_zero (hr.2.trans hd) hr.1]

theorem short_ray_identity {d : ℝ} (hd : 0 ≤ d) :
    (m - A^2) * shell d A + (∫ r in (0:ℝ)..A, 2*r*shell d r) = shortRay d := by
  have ha : 0 ≤ A := by norm_num [A]
  by_cases hda : d ≤ A
  · have hi (a b : ℝ) : IntervalIntegrable (fun r => 2*r*shell d r) volume a b :=
      Continuous.intervalIntegrable (by unfold shell; fun_prop) _ _
    have hr : (∫ r in d..A, 2*r*shell d r) =
        (2*A^5/5 - d^3*A^2) - (2*d^5/5 - d^3*d^2) := by
      have hf (r : ℝ) : HasDerivAt (fun s => 2*s^5/5 - d^3*s^2) (2*r*(r^3-d^3)) r := by
        convert! ((((hasDerivAt_id' r).pow 5).const_mul 2).div_const 5).sub
          (((hasDerivAt_id' r).pow 2).const_mul (d^3)) using 1
        norm_num
        ring
      rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun s => 2*s^5/5 - d^3*s^2) (f' := fun r => 2*r*(r^3-d^3))
        (fun r _ => hf r) (Continuous.intervalIntegrable (by fun_prop) _ _)]
      refine intervalIntegral.integral_congr fun r hr => ?_
      rw [Set.uIcc_of_le hda] at hr
      simp only [shell, max_eq_left (sub_nonneg.mpr (pow_le_pow_left₀ hd hr.1 3))]
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 d) (hi d A),
      shell_integral_zero hd le_rfl, hr, shortRay, ite_eq_left hda,
      shell, max_eq_left (sub_nonneg.mpr (pow_le_pow_left₀ hd hda 3)), F, b]
    ring
  · have h' := (lt_of_not_ge hda).le
    rw [shell_zero h' ha, shell_integral_zero ha h', shortRay, ite_eq_right hda, mul_zero, add_zero]

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]

def shellMean (d : Ω → ℝ) (r : ℝ) := ∫ x, shell (d x) r ∂μ

theorem short_ray_average (d : Ω → ℝ) (hm : Measurable d) (hd : ∀ x, 0 ≤ d x) :
    (m - A^2) * shellMean μ d A +
      (∫ r in (0:ℝ)..A, 2*r*shellMean μ d r) = ∫ x, shortRay (d x) ∂μ := by
  have ha : 0 ≤ A := by norm_num [A]
  have hb (x : Ω) (r : ℝ) (hr : r ∈ Icc 0 A) : shell (d x) r ≤ A^3 :=
    max_le ((sub_le_self _ (pow_nonneg (hd x) 3)).trans
      (pow_le_pow_left₀ hr.1 hr.2 3)) (pow_nonneg ha 3)
  have he : Integrable (fun x => shell (d x) A) μ := by
    refine (integrable_const (A^3)).mono' (by unfold shell; fun_prop) ?_
    exact Filter.Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (show 0 ≤ shell (d x) A from le_max_right _ _)]
      exact hb x A ⟨ha,le_rfl⟩
  let ν := volume.restrict (Ioc (0:ℝ) A)
  let f := fun (r : ℝ) (x : Ω) => 2*r*shell (d x) r
  have hi : Integrable (Function.uncurry f) (ν.prod μ) := by
    refine (integrable_const (2*A*A^3)).mono' (by unfold Function.uncurry f shell; fun_prop) ?_
    have hr : ∀ᵐ r ∂ν, r ∈ Ioc 0 A := ae_restrict_mem measurableSet_Ioc
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hr] with p hp
    change p.1 ∈ Ioc 0 A at hp
    change ‖2*p.1*shell (d p.2) p.1‖ ≤ _
    have hpos : 0 ≤ shell (d p.2) p.1 := le_max_right _ _
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) hp.1.le) hpos)]
    exact mul_le_mul (by linarith [hp.2]) (hb p.2 p.1 ⟨hp.1.le,hp.2⟩) hpos (by positivity)
  have hs := integral_integral_swap hi
  rw [intervalIntegral.integral_of_le ha, shellMean, ← integral_const_mul]
  have hh : (∫ r in Ioc (0:ℝ) A, 2*r*shellMean μ d r) =
      ∫ x, ∫ r in Ioc (0:ℝ) A, 2*r*shell (d x) r ∂volume ∂μ := by
    simpa only [shellMean, ν, f, integral_const_mul] using hs
  have hin : Integrable (fun x => ∫ r in Ioc (0:ℝ) A, 2*r*shell (d x) r) μ :=
    hi.integral_prod_right
  rw [hh, ← integral_add (he.const_mul _) hin]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => by
    dsimp only
    rw [← intervalIntegral.integral_of_le ha]
    exact short_ray_identity (hd x))

end ConwaySloane.Paper285
end
end
