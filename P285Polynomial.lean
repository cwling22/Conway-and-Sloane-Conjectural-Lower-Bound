module

public import P285PolyTest

/-!
# The polynomial half-lines of Section 5

The Fourier polynomial is tested on [0,64] and on the translated
half-line. For the other polynomial we use 11 as a slightly smaller
rational lower endpoint than t(2T)^2. The resulting integer checks
therefore prove a slightly stronger inequality.
-/

@[expose] public section

namespace ConwaySloane.Paper285

namespace Poly

def scale (c : ℤ) (p : List ℤ) := p.map (fun u => c*u)

def plus : List ℤ → List ℤ → List ℤ
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a+b) :: plus p q

/-- Add one step of Horner's rule in the variable a + b*x. -/
def horner (a b c : ℤ) : List ℤ → List ℤ
  | [] => [c]
  | d :: ds => (c+a*d) :: horner a b (b*d) ds

def subst (a b : ℤ) : List ℤ → List ℤ
  | [] => []
  | c :: cs => horner a b c (subst a b cs)

/-- Mix the scaled rows of the Gaussian recurrence with a common power
of two, so all coefficients remain integers. -/
def mix (k : ℕ) : List ℤ → List ℤ
  | [] => []
  | c :: cs => plus (scale (c * 2^cs.length) (qPoly k)) (mix (k+1) cs)

theorem eval_scale (c : ℤ) (p : List ℤ) (x : ℝ) :
    eval (scale c p) x = c * eval p x := by
  induction p with
  | nil => simp [scale]
  | cons a p ih =>
    change eval (c*a :: scale c p) x = _
    rw [eval_cons, ih, eval_cons, Int.cast_mul]
    ring

theorem eval_plus (p q : List ℤ) (x : ℝ) :
    eval (plus p q) x = eval p x + eval q x := by
  induction p generalizing q with
  | nil => simp [plus]
  | cons a p ih =>
    cases q with
    | nil => simp [plus]
    | cons b q =>
      rw [plus, eval_cons, ih, eval_cons, eval_cons, Int.cast_add]
      ring

theorem eval_horner (a b c : ℤ) (p : List ℤ) (x : ℝ) :
    eval (horner a b c p) x = c + (a+b*x) * eval p x := by
  induction p generalizing c with
  | nil => simp [horner]
  | cons d p ih =>
    rw [horner, eval_cons, ih, eval_cons]
    push_cast
    ring

theorem eval_subst (a b : ℤ) (p : List ℤ) (x : ℝ) :
    eval (subst a b p) x = eval p (a+b*x) := by
  induction p with
  | nil => rfl
  | cons c p ih => rw [subst, eval_horner, ih, eval_cons]

theorem eval_mix (k : ℕ) (p : List ℤ) (x : ℝ) :
    2 * eval (mix k p) x = (2:ℝ)^(k + p.length) * qLinear k x p := by
  induction p generalizing k with
  | nil => simp [mix, qLinear]
  | cons c p ih =>
    rw [mix, eval_plus, mul_add, eval_scale, ih, List.length_cons, qLinear]
    push_cast
    have hh : (2:ℝ)^k * Qk k x = eval (qPoly k) x := by
      rw [Qk, mul_div_cancel₀ _ (by positivity)]
    rw [← hh]
    simp only [pow_add, pow_one]
    ring

def fourier : List ℤ := subst 0 64 (mix 0 nums)
def radial : List ℤ := subst 11 32 (scale (-1) nums)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem fourier_check :
    check 17 fourier = true ∧ coeffPos (tr fourier) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem radial_check :
    check 15 radial = true ∧ coeffPos (tr radial) = true := by decide +kernel

theorem fourier_pos {x : ℝ} (hx : 0 ≤ x) : 0 < eval fourier x :=
  ray_pos 17 fourier fourier_check.1 fourier_check.2 hx

theorem radial_pos {x : ℝ} (hx : 0 ≤ x) : 0 < eval radial x :=
  ray_pos 15 radial radial_check.1 radial_check.2 hx

end Poly

/-- Positive Fourier polynomial on the whole nonnegative half-line. -/
theorem Q_pos {s : ℝ} (hs : 0 ≤ s) : 0 < Q s := by
  have he := Poly.fourier_pos (show 0 ≤ s/64 by positivity)
  rw [Poly.fourier, Poly.eval_subst] at he
  norm_num only [Int.cast_zero, Int.cast_ofNat, zero_add] at he
  rw [mul_div_cancel₀ _ (by norm_num : (64:ℝ) ≠ 0)] at he
  have hh := mul_pos (by norm_num : (0:ℝ) < 2) he
  rw [Poly.eval_mix] at hh
  exact div_pos (pos_of_mul_pos_right hh (by positivity)) (by norm_num [denom])

/-- Strict negativity on a slightly enlarged tail. -/
theorem P_neg_of_eleven {z : ℝ} (hz : 11 ≤ z) : P z < 0 := by
  have he := Poly.radial_pos (div_nonneg (sub_nonneg.mpr hz) (by norm_num : (0:ℝ) ≤ 32))
  rw [Poly.radial, Poly.eval_subst, Poly.eval_scale] at he
  norm_num only [Int.cast_ofNat, Int.cast_neg, Int.cast_one] at he
  rw [mul_div_cancel₀ _ (by norm_num : (32:ℝ) ≠ 0), add_sub_cancel, neg_one_mul] at he
  exact div_neg_of_neg_of_pos (neg_pos.mp he) (by norm_num [denom])

theorem P_neg {z : ℝ} (hz : t * (2 * T)^2 ≤ z) : P z < 0 :=
  P_neg_of_eleven (le_trans (by norm_num [t, T]) hz)

end ConwaySloane.Paper285
end
