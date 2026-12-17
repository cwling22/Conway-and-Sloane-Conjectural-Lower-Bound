module

public import ThreeFields

/-!
# Integrability of the comparison terms

Both derivative formulas extend continuously across the cutoff on the
positive half line. Restricting them separately keeps any mass at the
cutoff on the lower branch, as specified in `Field.dy`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter
namespace ConwaySloane.Three

variable {μ : Measure ℝ} [IsFiniteMeasure μ]

private theorem integrable_on_support (a b : ℝ) (ha : 0 < a)
    (hs : ∀ᵐ y ∂μ, y ∈ Set.Icc a b) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Ioi 0)) : Integrable g μ := by
  have hc : ContinuousOn g (Set.Icc a b) := hg.mono fun _ hy => ha.trans_le hy.1
  have hi : IntegrableOn g (Set.Icc a b) μ := hc.integrableOn_Icc
  unfold IntegrableOn at hi
  rwa [Measure.restrict_eq_self_of_ae_mem hs] at hi

theorem radius_integrable (a b : ℝ) (ha : 0 < a) (hs : ∀ᵐ y ∂μ, y ∈ Set.Icc a b) :
    Integrable (fun y : ℝ => y) μ :=
  integrable_on_support a b ha hs continuousOn_id

theorem inv_integrable (a b : ℝ) (ha : 0 < a) (hs : ∀ᵐ y ∂μ, y ∈ Set.Icc a b) :
    Integrable (fun y : ℝ => y ^ (-(3/2:ℝ))) μ :=
  integrable_on_support a b ha hs (continuousOn_id.rpow_const (fun _ hy => .inl (ne_of_gt hy)))

theorem field_val_integrable (a b : ℝ) (ha : 0 < a) (hs : ∀ᵐ y ∂μ, y ∈ Set.Icc a b)
    (f : Field) (s : ℝ) : Integrable (fun y => f.val y s) μ :=
  integrable_on_support a b ha hs (f.continuous s)

theorem high_deriv_continuous (d p h s : ℝ) :
    ContinuousOn (deriv (fun z => highField d p h z s)) (Set.Ioi 0) := by
  have hdiv (a : ℝ) : ContinuousOn (fun y : ℝ => a/y) (Set.Ioi 0) :=
    continuousOn_const.div continuousOn_id (fun _ hy => ne_of_gt hy)
  have hr : ContinuousOn (fun y : ℝ => ((3/2 : ℝ)/y)^d) (Set.Ioi 0) :=
    (hdiv (3/2)).rpow_const (fun y hy => .inl (by have hy' : 0 < y := hy; positivity))
  have hg : ContinuousOn (fun y : ℝ => ((3/2 : ℝ)/y)^d / y *
       (-d * (p + (3 / 2 * s / y - 1) * h) - 3 / 2 * s / y * h)) (Set.Ioi 0) :=
    (hr.div continuousOn_id (fun _ hy => ne_of_gt hy)).mul
      ((continuousOn_const.mul (continuousOn_const.add
        (((hdiv (3/2*s)).sub continuousOn_const).mul continuousOn_const))).sub
        ((hdiv (3/2*s)).mul continuousOn_const))
  exact hg.congr fun y hy => (high_deriv hy d p h s).deriv

theorem field_bulk_integrable (a b : ℝ) (ha : 0 < a) (hs : ∀ᵐ y ∂μ, y ∈ Set.Icc a b)
    (f : Field) (s c r : ℝ) :
    Integrable (fun y => f.val y s + c * (y - r) * f.dy y s) μ := by
  apply (field_val_integrable a b ha hs f s).add
  have hl : ContinuousOn (fun y => f.dp y + (s-1)*f.dh y) (Set.Ioi 0) :=
    f.cp.add (continuousOn_const.mul f.ch)
  have hm : ContinuousOn (fun y : ℝ => c*(y-r)) (Set.Ioi 0) :=
    continuousOn_const.mul (continuousOn_id.sub continuousOn_const)
  have hh := high_deriv_continuous f.d (f.p (3/2)) (f.h (3/2)) s
  have hcut : MeasurableSet (Set.Iic (3/2 : ℝ)) := measurableSet_Iic
  have hi₁ := (integrable_on_support a b ha hs (hm.mul hl)).indicator hcut
  have hi₂ := (integrable_on_support a b ha hs (hm.mul hh)).indicator hcut.compl
  refine (hi₁.add hi₂).congr (Eventually.of_forall fun y => ?_)
  by_cases hy : y ≤ 3/2 <;> simp [Field.dy, Set.indicator, hy]

end ConwaySloane.Three
end
end
