module

public import ThreeFields
import ThreeIntegrable
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The scalar cone identity

The squared radius varies quadratically along a ray. The weighted average of
the bulk expression reduces to the field at the endpoint. A nonconstant
ray meets the derivative cutoff at most once in the open unit interval.
-/

@[expose] public section
noncomputable section

open MeasureTheory
namespace ConwaySloane.Three

def ray (r y t : ℝ) : ℝ := r + t^2 * (y-r)

def coneAvg (k : ℕ) (g : ℝ → ℝ) (r y : ℝ) : ℝ :=
  ∫ t in (0:ℝ)..1, ((k:ℝ) * t^(k-1)) * g (ray r y t)

theorem ray_continuous (r y : ℝ) : Continuous (ray r y) :=
  continuous_const.add ((continuous_id.pow 2).mul continuous_const)

theorem ray_mem {r y t : ℝ} (hy : r ≤ y) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ray r y t ∈ Set.Icc r y := by
  have ht' : t^2 ≤ 1 := by nlinarith [ht.1, ht.2]
  unfold ray
  exact ⟨le_add_of_nonneg_right (mul_nonneg (sq_nonneg t) (sub_nonneg.mpr hy)),
    by linarith [mul_le_mul_of_nonneg_right ht' (sub_nonneg.mpr hy)]⟩

private theorem ray_deriv (r y t : ℝ) :
    HasDerivAt (ray r y) (2 * t * (y-r)) t := by
  simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one] using!
    ((((hasDerivAt_id' t).pow 2).mul_const (y-r)).const_add r)

theorem cone_bulk_integrable (f : Field) (s r y : ℝ) (hr : 0 < r) (hy : r ≤ y)
    (k : ℕ) : IntervalIntegrable (fun t => ((k:ℝ) * t^(k-1)) *
      (f.val (ray r y t) s + 2 / (k:ℝ) * (ray r y t - r) * f.dy (ray r y t) s))
        volume 0 1 := by
  have hm := (ray_continuous r y).measurable
  have hs : ∀ᵐ z ∂(volume.restrict (Set.Icc (0:ℝ) 1)).map (ray r y), z ∈ Set.Icc r y := by
    apply (ae_map_iff hm.aemeasurable measurableSet_Icc).mpr
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht using ray_mem hy ht
  have hi := (field_bulk_integrable r y hr hs f s (2 / (k:ℝ)) r).comp_measurable hm
  have hw : Continuous (fun t : ℝ => (k:ℝ) * t^(k-1)) :=
    continuous_const.mul (continuous_id.pow _)
  exact ((intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr hi).continuousOn_mul
    hw.continuousOn

/-- Apply the fundamental theorem separately on both sides of a possible
exceptional point. The derivative value assigned at that point is immaterial. -/
private theorem integral_of_single_exception {F G : ℝ → ℝ}
    (hc : ContinuousOn F (Set.Icc 0 1)) (hi : IntervalIntegrable G volume 0 1)
    (P : ℝ → Prop)
    (hu : ∀ u ∈ Set.Ioo (0:ℝ) 1, ∀ v ∈ Set.Ioo (0:ℝ) 1, u < v → P u → P v → False)
    (hd : ∀ t ∈ Set.Ioo (0:ℝ) 1, ¬ P t → HasDerivAt F (G t) t) :
    (∫ t in (0:ℝ)..1, G t) = F 1 - F 0 := by
  by_cases he : ∃ t ∈ Set.Ioo (0:ℝ) 1, P t
  · obtain ⟨t, ht, hpt⟩ := he
    have hl := Set.Icc_subset_Icc (le_refl (0:ℝ)) ht.2.le
    have hr := Set.Icc_subset_Icc ht.1.le (le_refl (1:ℝ))
    have hil : IntervalIntegrable G volume 0 t :=
      hi.mono_set (by rwa [Set.uIcc_of_le ht.1.le, Set.uIcc_of_le zero_le_one])
    have hir : IntervalIntegrable G volume t 1 :=
      hi.mono_set (by rwa [Set.uIcc_of_le ht.2.le, Set.uIcc_of_le zero_le_one])
    have hdl (u : ℝ) (hu' : u ∈ Set.Ioo (0:ℝ) t) : HasDerivAt F (G u) u := by
      have hm : u ∈ Set.Ioo (0:ℝ) 1 := ⟨hu'.1, hu'.2.trans ht.2⟩
      exact hd u hm fun hp => hu u hm t ht hu'.2 hp hpt
    have hdr (u : ℝ) (hu' : u ∈ Set.Ioo t 1) : HasDerivAt F (G u) u := by
      have hm : u ∈ Set.Ioo (0:ℝ) 1 := ⟨ht.1.trans hu'.1, hu'.2⟩
      exact hd u hm fun hp => hu t ht u hm hu'.1 hpt hp
    rw [← intervalIntegral.integral_add_adjacent_intervals hil hir,
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1.le (hc.mono hl) hdl hil,
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.2.le (hc.mono hr) hdr hir]
    ring
  · exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hc
      (fun t ht => hd t ht fun hp => he ⟨t, ht, hp⟩) hi

/-- The cone transfer applies to both comparison fields and every positive
integer cone dimension. Constant rays are included. -/
theorem cone_bulk (f : Field) (s r y : ℝ) (hr : 0 < r) (hy : r ≤ y)
    {k : ℕ} (hk : 0 < k) :
    coneAvg k (fun z => f.val z s + 2 / (k:ℝ) * (z-r) * f.dy z s) r y = f.val y s := by
  let F (t : ℝ) := t^k * f.val (ray r y t) s
  let G (t : ℝ) := ((k:ℝ) * t^(k-1)) *
    (f.val (ray r y t) s + 2 / (k:ℝ) * (ray r y t - r) * f.dy (ray r y t) s)
  let P (t : ℝ) := r < y ∧ ray r y t = 3/2
  have hp (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : 0 < ray r y t :=
    hr.trans_le (ray_mem hy ht).1
  have hc : ContinuousOn F (Set.Icc (0:ℝ) 1) :=
    (continuous_id.pow k).continuousOn.mul
      ((f.continuous s).comp (ray_continuous r y).continuousOn hp)
  have hu (u : ℝ) (hu' : u ∈ Set.Ioo (0:ℝ) 1) (v : ℝ) (_hv : v ∈ Set.Ioo (0:ℝ) 1)
      (huv : u < v) (pu : P u) (pv : P v) : False := by
    have hs : u^2 < v^2 := by nlinarith [hu'.1]
    have h : ray r y u < ray r y v :=
      add_lt_add_right (mul_lt_mul_of_pos_right hs (sub_pos.mpr pu.1)) r
    rw [pu.2, pv.2] at h
    exact lt_irrefl _ h
  have hd (t : ℝ) (ht : t ∈ Set.Ioo (0:ℝ) 1) (hn : ¬ P t) :
      HasDerivAt F (G t) t := by
    have hg : HasDerivAt (fun z => f.val (ray r y z) s)
        (f.dy (ray r y t) s * (2 * t * (y-r))) t := by
      rcases hy.eq_or_lt with he | h
      · simp only [he, ray, sub_self, mul_zero, add_zero]
        exact hasDerivAt_const t _
      · exact (f.derivative _ s (hp t (Set.mem_Icc_of_Ioo ht))
          (fun he => hn ⟨h, he⟩)).comp t (ray_deriv r y t)
    convert ((hasDerivAt_id' t).pow k).mul hg using 1
    have hk' : (k : ℝ) ≠ 0 := by positivity
    have hpow : t^k = t^(k-1) * t := by rw [← pow_succ, Nat.sub_add_cancel hk]
    simp only [G, Pi.pow_apply, hpow, ray]
    field_simp
    ring
  have h := integral_of_single_exception hc (cone_bulk_integrable f s r y hr hy k) P hu hd
  change (∫ t in (0:ℝ)..1, G t) = f.val y s
  rw [h]
  simp [F, ray, zero_pow hk.ne']

end ConwaySloane.Three
end
end
