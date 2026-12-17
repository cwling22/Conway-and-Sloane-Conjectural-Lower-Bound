module

public import DimensionThree
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Continuation above the cutoff in dimension three

Section 5, page 13 of the revised manuscript. The squared cutoff is 3/2.
The variables p and v in the first comparison denote P₁(3/2) and −H₁(3/2).
All decimal endpoints here denote exact rational numbers.
-/

@[expose] public section

noncomputable section

namespace ConwaySloane.Three

/-- The factor left after removing the power of the scale in level one. -/
def highBracket (p v d w : ℝ) : ℝ :=
  let l := p + v * (1 - w)
  l + (1 - w / (3 / 2)) * (-d * l + v * w)

/-- The two sign cases of the affine trace give a uniform bound. -/
theorem high_bracket_bound {p v d w : ℝ}
    (hp : 0.007 < p) (hP : p < 0.011) (hv : 0.040 < v) (hV : v < 0.045)
    (hd : 0 < d) (hD : d < 30) (hw : 0 ≤ w) (hW : w ≤ 3 / 2) :
    highBracket p v d w < 0.056 := by
  let l := p + v * (1 - w)
  let q := 1 - w / (3 / 2)
  have v0 : 0 < v := by linarith
  have q0 : 0 ≤ q := by unfold q; linarith
  change l + q * (-d * l + v * w) < 0.056
  rcases le_or_gt 0 l with hl | hl
  · have hq : q ≤ 1 := by unfold q; linarith
    have hu := mul_le_of_le_one_left (mul_nonneg v0.le hw) hq
    have hdl := mul_nonneg q0 (mul_nonneg hd.le hl)
    unfold l at *
    linarith
  · have hroot : -l < v * (w - 1.15) := by unfold l; linarith
    have ht : 0 ≤ w - 1.15 := by
      exact nonneg_of_mul_nonneg_right (by linarith : 0 ≤ v * (w - 1.15)) v0
    have hr : -d * l + v * w ≤ 30 * (0.045 * (w - 1.15)) + 0.045 * w := by
      rw [neg_mul, ← mul_neg]
      exact add_le_add (mul_le_mul hD.le
        (hroot.le.trans (mul_le_mul_of_nonneg_right hV.le ht)) (neg_nonneg.mpr hl.le)
        (by norm_num)) (mul_le_mul_of_nonneg_right hV.le hw)
    have ht' : q * (w - 1.15) ≤ 49 / 2400 := by
      unfold q
      nlinarith [sq_nonneg (w - 53 / 40)]
    have hw' : q * w ≤ 3 / 8 := by
      unfold q
      nlinarith [sq_nonneg (w - 3 / 4)]
    have hu := mul_le_mul_of_nonneg_left hr q0
    have hsmall : l + q * (-d * l + v * w) < 0.045 := by
      linarith only [hu, ht', hw', hl]
    exact hsmall.trans (by norm_num)

/-- A negative value of the bracket is allowed. Only its upper bound
is used when applying the scaling factor. -/
theorem high_bracket_lt {p v d w y : ℝ}
    (hp : 0.007 < p) (hP : p < 0.011) (hv : 0.040 < v) (hV : v < 0.045)
    (hd : 0 < d) (hD : d < 30) (hw : 0 ≤ w) (hW : w ≤ 3 / 2) (hy : 3 / 2 ≤ y) :
    ((3 / 2 : ℝ) / y) ^ d * highBracket p v d w < 0.06 := by
  have hy0 : 0 < y := by linarith
  have hn : 0 ≤ (3 / 2 : ℝ) / y := by positivity
  have hs := Real.rpow_le_one hn ((div_le_one hy0).mpr hy) hd.le
  calc
    _ ≤ ((3 / 2 : ℝ) / y) ^ d * 0.056 := mul_le_mul_of_nonneg_left
      (high_bracket_bound hp hP hv hV hd hD hw hW).le (by positivity)
    _ ≤ 0.056 := mul_le_of_le_one_left (by norm_num) hs
    _ < 0.06 := by norm_num

/-- Continuation of a trace with constant p at s = 1 and slope h. -/
def highField (d p h y s : ℝ) : ℝ :=
  ((3 / 2 : ℝ) / y) ^ d * (p + (3 / 2 * s / y - 1) * h)

theorem high_trace (d p h s : ℝ) : highField d p h (3 / 2) s = p + (s - 1) * h := by
  unfold highField
  rw [div_self (by norm_num : (3 / 2 : ℝ) ≠ 0), Real.one_rpow]
  ring

theorem high_deriv {y : ℝ} (hy : 0 < y) (d p h s : ℝ) :
    HasDerivAt (fun z => highField d p h z s)
      (((3 / 2 : ℝ) / y) ^ d / y *
       (-d * (p + (3 / 2 * s / y - 1) * h) - 3 / 2 * s / y * h)) y := by
  have hdiv (a : ℝ) : HasDerivAt (fun z => a / z) (a * (-(y ^ 2)⁻¹)) y := by
    simpa only [div_eq_mul_inv] using (hasDerivAt_inv hy.ne').const_mul a
  have hp := (hdiv (3/2)).rpow_const (p := d) (Or.inl (by positivity))
  have hl := (((hdiv (3/2*s)).sub_const 1).mul_const h).const_add p
  convert! hp.mul hl using 1
  rw [Real.rpow_sub_one (by positivity : (3 / 2 : ℝ) / y ≠ 0)]
  field_simp
  ring

/-- The bracket identity on the upper branch. -/
theorem high_first_eq {y : ℝ} (hy : 0 < y) (d p v s : ℝ) :
    highField d p (-v) y s + (y - s) * deriv (fun z => highField d p (-v) z s) y =
      ((3 / 2 : ℝ) / y) ^ d * highBracket p v d (3 / 2 * s / y) := by
  rw [(high_deriv hy d p (-v) s).deriv]
  unfold highField highBracket
  field_simp
  ring

/-- Level one for the high-range field, using only the two trace
bounds, the exponent bounds and the lower bound on Φ above the cutoff. -/
theorem high_first {p v d y s : ℝ} {Φ : ℝ → ℝ}
    (hp : 0.007 < p) (hP : p < 0.011) (hv : 0.040 < v) (hV : v < 0.045)
    (hd : 0 < d) (hD : d < 30) (hΦ : 0.06 < Φ (3 / 2))
    (hmono : MonotoneOn Φ (Set.Ici (3 / 2)))
    (hy : 3 / 2 ≤ y) (hs : 0 ≤ s) (hsy : s ≤ y) :
    highField d p (-v) y s + (y - s) * deriv (fun z => highField d p (-v) z s) y < Φ y := by
  have hy0 : 0 < y := by linarith
  rw [high_first_eq hy0]
  have hw : 3 / 2 * s / y ≤ 3 / 2 :=
    (div_le_iff₀ hy0).mpr (mul_le_mul_of_nonneg_left hsy (by norm_num))
  exact (high_bracket_lt hp hP hv hV hd hD (by positivity) hw hy).trans
    (hΦ.trans_le (hmono le_rfl hy hy))

/-- The level-two residual at y = 3/2 for P₂(3/2) = 0.
The variables r and t denote P₂′(3/2) and H₂′(3/2), respectively. -/
def secondTrace (p h k r t s e : ℝ) : ℝ :=
  p + (s - e / (2 / 3) - 1) * h - (s - 1) * k -
    2 * (3 / 2 - 4 / 3 * s - e) * (r + (s - 1) * t)

/-- The cutoff slope identities force the derivatives to match. -/
theorem high_second_deriv {d k r t y : ℝ} (hy : 0 < y)
    (hk : k = -(3 / 2) * r) (ht : t = -(d + 1) * k / (3 / 2)) (s : ℝ) :
    deriv (fun z => highField d 0 k z s) y =
      ((3 / 2 : ℝ) / y) ^ d * ((3 / 2) / y) * (r + (3 / 2 * s / y - 1) * t) := by
  rw [(high_deriv hy d 0 k s).deriv, ht, hk]
  field_simp
  ring

theorem high_second_eq {d k r t y : ℝ} (hy : 0 < y)
    (hk : k = -(3 / 2) * r) (ht : t = -(d + 1) * k / (3 / 2)) (p h s e : ℝ) :
    highField d p h y (s - e / (2 / 3)) - highField d 0 k y s -
      2 * (y - 4 / 3 * s - e) * deriv (fun z => highField d 0 k z s) y =
      ((3 / 2 : ℝ) / y) ^ d * secondTrace p h k r t (3 / 2 * s / y) (3 / 2 * e / y) := by
  rw [high_second_deriv hy hk ht s]
  unfold highField secondTrace
  field_simp
  ring

/-- Positivity of the second residual transfers from the cutoff triangle
to every admissible pair in the upper range. -/
theorem high_second {d p h k r t y s e : ℝ}
    (hk : k = -(3 / 2) * r) (ht : t = -(d + 1) * k / (3 / 2))
    (htrace : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → 4 / 3 * u + v ≤ 3 / 2 →
      0 ≤ secondTrace p h k r t u v)
    (hy : 3 / 2 ≤ y) (hs : 0 ≤ s) (he : 0 ≤ e) (hadm : 4 / 3 * s + e ≤ y) :
    0 ≤ highField d p h y (s - e / (2 / 3)) - highField d 0 k y s -
      2 * (y - 4 / 3 * s - e) * deriv (fun z => highField d 0 k z s) y := by
  have hy0 : 0 < y := by linarith
  rw [high_second_eq hy0 hk ht]
  apply mul_nonneg (by positivity)
  refine htrace _ _ (by positivity) (by positivity) ?_
  field_simp
  linarith

/-- At the terminal level only the scaled slope remains. -/
theorem high_terminal {d k y s e : ℝ} (hk : k ≤ 0)
    (hy : 3 / 2 ≤ y) (he : 0 ≤ e) (hadm : 3 / 2 * s + e = y) :
    0 ≤ highField d 0 k y (s - e / (3 / 2)) := by
  have hy0 : 0 < y := by linarith
  unfold highField
  rw [zero_add]
  apply mul_nonneg (by positivity)
  refine mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr ?_) hk
  rw [div_le_iff₀ hy0]
  linarith

end ConwaySloane.Three

end

end
