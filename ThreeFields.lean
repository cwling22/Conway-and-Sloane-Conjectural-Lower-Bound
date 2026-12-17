module

public import ThreeSecond
public import ThreeHigh

/-!
# A global solution of the scalar comparison system in dimension three

The fields are defined for all real s because the signed deletion identity
can evaluate them at a negative argument. On the cutoff we choose the
lower derivative. Only the two values, not the derivatives, must agree.
-/

@[expose] public section
noncomputable section

namespace ConwaySloane.Three

/-- A class of test fields sufficient for the two transfers in (3).
The lower coefficients are C¹ on the positive half line. -/
structure Field where
  p : ℝ → ℝ
  h : ℝ → ℝ
  dp : ℝ → ℝ
  dh : ℝ → ℝ
  d : ℝ
  pd : ∀ y, 0 < y → HasDerivAt p (dp y) y
  hd : ∀ y, 0 < y → HasDerivAt h (dh y) y
  cp : ContinuousOn dp (Set.Ioi 0)
  ch : ContinuousOn dh (Set.Ioi 0)

def Field.val (f : Field) (y s : ℝ) : ℝ :=
  if y ≤ 3/2 then f.p y + (s - 1) * f.h y
  else highField f.d (f.p (3/2)) (f.h (3/2)) y s

def Field.dy (f : Field) (y s : ℝ) : ℝ :=
  if y ≤ 3/2 then f.dp y + (s - 1) * f.dh y
  else deriv (fun z => highField f.d (f.p (3/2)) (f.h (3/2)) z s) y

/-- Affinity applies even outside the geometric range of s. -/
theorem Field.affine (f : Field) (y : ℝ) :
    ∃ a b : ℝ, ∀ s, f.val y s = a + b * s := by
  refine ⟨f.val y 0, f.val y 1 - f.val y 0, fun s => ?_⟩
  unfold Field.val highField
  split <;> ring

theorem Field.low_derivative (f : Field) (s y : ℝ) (hy : 0 < y) :
    HasDerivAt (fun z => f.p z + (s - 1) * f.h z) (f.dp y + (s - 1) * f.dh y) y :=
  (f.pd y hy).add ((f.hd y hy).const_mul _)

theorem Field.continuous (f : Field) (s : ℝ) :
    ContinuousOn (fun y => f.val y s) (Set.Ioi 0) := by
  have hl : ContinuousOn (fun y => f.p y + (s - 1) * f.h y) (Set.Ioi 0) :=
    fun y hy => (f.low_derivative s y hy).continuousAt.continuousWithinAt
  have hr : ContinuousOn (fun y => highField f.d (f.p (3/2)) (f.h (3/2)) y s) (Set.Ioi 0) :=
    fun _ hy => (high_deriv hy _ _ _ _).continuousAt.continuousWithinAt
  unfold Field.val
  refine ContinuousOn.if (fun x hx => ?_) (hl.mono Set.inter_subset_left)
    (hr.mono Set.inter_subset_left)
  have he : x = 3/2 := frontier_Iic_subset (3/2 : ℝ) hx.2
  rw [he, high_trace]

theorem Field.derivative (f : Field) (y s : ℝ) (hy : 0 < y) (hb : y ≠ 3/2) :
    HasDerivAt (fun z => f.val z s) (f.dy y s) y := by
  rcases hb.lt_or_gt with h | h
  · rw [Field.dy, ite_eq_left h.le]
    refine (f.low_derivative s y hy).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds h] with z hz
    exact ite_eq_left (le_of_lt hz)
  · rw [Field.dy, ite_eq_right (not_le.mpr h)]
    have hd := high_deriv hy f.d (f.p (3/2)) (f.h (3/2)) s
    rw [hd.deriv]
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds h] with z hz
    exact ite_eq_right (not_le.mpr hz)

def exponent : ℝ := dh2 (3/2) / dp2 (3/2) - 1

def edgeField : Field :=
  ⟨p1 F0, h1 F0, dp1 F0, dh1, exponent, fun _ => p1_deriv F0, fun _ => h1_deriv F0,
    dp1_cont, dh1_cont⟩

def triangleField : Field :=
  ⟨p2, h2, dp2, dh2, exponent, p2_deriv, h2_deriv, dp2_cont, dh2_cont⟩

/-- The first comparison of (6) at every admissible edge. -/
theorem edge_comparison {y s : ℝ} (hy : 0 < y) (hs : 0 ≤ s) (hsy : s ≤ y) :
    edgeField.val y s + (y - s) * edgeField.dy y s ≤ phi F0 y := by
  unfold Field.val Field.dy
  by_cases hb : y ≤ 3/2
  · rw [ite_eq_left hb, ite_eq_left hb]
    have h := low_R1_nonneg (s := s) (p1_ode F0 hy) (h1_ode F0 hy) (dh1_pos hy).le
    rw [sub_sub] at h
    exact sub_nonneg.mp h
  · rw [ite_eq_right hb, ite_eq_right hb]
    obtain ⟨hp, hP⟩ := p1_b_bounds F0_bounds
    obtain ⟨hv, hV⟩ := neg_h1_b_bounds F0_bounds
    have h := high_first hp hP hv hV exponent_bounds.1 exponent_bounds.2
      (phi_b_lower F0_bounds.2) (phi_monotone F0 F0_bounds.1) (le_of_not_ge hb) hs hsy
    rw [neg_neg] at h
    exact h.le

private theorem trace_nonneg (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (ht : 4/3 * u + v ≤ 3/2) :
    0 ≤ secondTrace (p1 F0 (3/2)) (h1 F0 (3/2)) (h2 (3/2)) (dp2 (3/2)) (dh2 (3/2)) u v := by
  have h := triangle_low (by norm_num : (0 : ℝ) < 3/2) le_rfl hu hv ht
  rw [p2_zero, zero_add] at h
  exact h

theorem exponent_match : dh2 (3/2) = -(exponent + 1) * h2 (3/2) / (3/2) := by
  rw [h2_tangent, exponent]
  have hp := dp2_b_pos
  field_simp
  ring

/-- The second comparison of (6) at every admissible triangle. -/
theorem triangle_comparison {y s e : ℝ} (hy : 0 < y) (hs : 0 ≤ s) (he : 0 ≤ e)
    (hadm : 4/3 * s + e ≤ y) :
    triangleField.val y s + 2 * (y - 4/3 * s - e) * triangleField.dy y s ≤
      edgeField.val y (s - e / (2/3)) := by
  simp only [Field.val, Field.dy, edgeField, triangleField]
  by_cases hb : y ≤ 3/2
  · simp only [ite_eq_left hb]
    have h := triangle_low hy hb hs he hadm
    rw [sub_sub] at h
    exact sub_nonneg.mp h
  · simp only [ite_eq_right hb, p2_zero]
    have h := high_second h2_tangent exponent_match trace_nonneg (le_of_not_ge hb) hs he hadm
    rw [sub_sub] at h
    exact sub_nonneg.mp h

/-- The last comparison of (6), including the derivative cutoff. -/
theorem tetrahedron_comparison {y s e : ℝ} (hy : 0 < y) (he : 0 ≤ e)
    (hadm : 3/2 * s + e = y) :
    0 ≤ triangleField.val y (s - e / (3/2)) := by
  simp only [Field.val, triangleField]
  by_cases hb : y ≤ 3/2
  · rw [ite_eq_left hb]
    exact low_R3_nonneg he hadm (slope_nonpos hy hb) (terminal_test hy hb)
  · rw [ite_eq_right hb, p2_zero]
    exact high_terminal (slope_nonpos (by norm_num) le_rfl) (le_of_not_ge hb) he hadm

end ConwaySloane.Three
end
end
