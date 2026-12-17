module

public import P285Data
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Tactic.Ring

/-!
# Exact polynomial recurrence for the Gaussian transform

The integer list at level k represents 2^k times the polynomial Qₖ.
In coefficient j the next row is obtained from the current coefficient
and the preceding one. The derivative identity below checks that this
integer recurrence agrees with the differential recurrence in Section 4.
-/

@[expose] public section

namespace ConwaySloane.Paper285

/-- Evaluation in ascending order of the coefficients. -/
noncomputable def eval (p : List ℤ) (x : ℝ) : ℝ :=
  p.foldr (fun a b => (a:ℝ) + x*b) 0

@[simp] theorem eval_nil (x : ℝ) : eval [] x = 0 := rfl
@[simp] theorem eval_cons (c : ℤ) (p : List ℤ) (x : ℝ) :
    eval (c :: p) x = c + x * eval p x := rfl

def qStep (k j : ℕ) (prev : ℤ) : List ℤ → List ℤ
  | [] => [-2*prev]
  | a :: as => ((2*((k:ℤ)+j)+3)*a - 2*prev) :: qStep k (j+1) a as

def qPoly : ℕ → List ℤ
  | 0 => [1]
  | k+1 => qStep k 0 0 (qPoly k)

noncomputable section

def Qk (k : ℕ) (s : ℝ) : ℝ := eval (qPoly k) s / (2:ℝ)^k

def qLinear (k : ℕ) (s : ℝ) : List ℤ → ℝ
  | [] => 0
  | a :: as => (a:ℝ) * Qk k s + qLinear (k+1) s as

def Q (s : ℝ) : ℝ := qLinear 0 s nums / (denom:ℝ)

private def dval (s : ℝ) : List ℤ → ℝ
  | [] => 0
  | _ :: p => eval p s + s * dval s p

private theorem eval_hasDerivAt (p : List ℤ) (s : ℝ) :
    HasDerivAt (eval p) (dval s p) s := by
  induction p with
  | nil => exact hasDerivAt_const _ _
  | cons c p ih =>
    simpa only [one_mul, id_eq] using! ((hasDerivAt_id' s).mul ih).const_add (c:ℝ)

private theorem eval_qStep (k j : ℕ) (b : ℤ) (p : List ℤ) (s : ℝ) :
    eval (qStep k j b p) s =
      (2*((k:ℝ)+j)+3-2*s) * eval p s + 2*s*dval s p - 2*b := by
  induction p generalizing j b with
  | nil => simp [qStep, dval]
  | cons a p ih =>
    rw [qStep, eval_cons, ih, eval_cons, dval]
    push_cast
    ring

private theorem Qk_derivative (k : ℕ) (s : ℝ) :
    HasDerivAt (Qk k) (dval s (qPoly k) / 2^k) s :=
  (eval_hasDerivAt (qPoly k) s).div_const _

@[simp] theorem Qk_zero (s : ℝ) : Qk 0 s = 1 := by simp [Qk, qPoly]

theorem hasDerivAt_Qk (k : ℕ) (s : ℝ) :
    HasDerivAt (Qk k) (deriv (Qk k) s) s :=
  (Qk_derivative k s).differentiableAt.hasDerivAt

theorem Qk_succ (k : ℕ) (s : ℝ) :
    Qk (k+1) s = ((k:ℝ) + 3/2 - s)*Qk k s + s*deriv (Qk k) s := by
  rw [(Qk_derivative k s).deriv, Qk, qPoly, eval_qStep, Qk, pow_succ]
  push_cast
  ring

end
end ConwaySloane.Paper285
end
