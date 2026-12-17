module

public import P285Q

/-!
# An integer positivity test for univariate polynomials

Positive prefix sums suffice on the unit interval. If this test is
inconclusive, check both halves after substitution and clearing a positive
power of two. This variant clears one extra factor of two, so the empty
list and constants use the same recursion as higher degrees.
-/

@[expose] public section

namespace ConwaySloane.Paper285.Poly

/-- Coefficients of c + (1 + x) p(x). -/
def add1 (c : ℤ) : List ℤ → List ℤ
  | [] => [c]
  | d :: ds => (c+d) :: add1 d ds

/-- Translate the variable by one. -/
def tr : List ℤ → List ℤ
  | [] => []
  | c :: cs => add1 c (tr cs)

/-- Substitute x/2 and clear denominators. -/
def half : List ℤ → List ℤ
  | [] => []
  | c :: cs => c * 2^(cs.length + 1) :: half cs

def goodTail (s : ℤ) : List ℤ → Bool
  | [] => true
  | c :: cs => decide (0 < s+c) && goodTail (s+c) cs

def good : List ℤ → Bool
  | [] => false
  | c :: cs => decide (0 < c) && goodTail c cs

/-- Check positive prefix sums on a dyadic subdivision of depth at most d. -/
def check : ℕ → List ℤ → Bool
  | 0, l => good l
  | d+1, l => good l || (check d (half l) && check d (tr (half l)))

/-- Strictly positive constant and nonnegative higher coefficients. -/
def coeffPos : List ℤ → Bool
  | [] => false
  | c :: cs => decide (0 < c) && cs.all (fun a => decide (0 ≤ a))

theorem eval_add1 (c : ℤ) (p : List ℤ) (x : ℝ) :
    eval (add1 c p) x = c + (1+x) * eval p x := by
  induction p generalizing c with
  | nil => simp [add1]
  | cons d p ih =>
    rw [add1, eval_cons, ih, eval_cons, Int.cast_add]
    ring

theorem eval_tr (p : List ℤ) (x : ℝ) : eval (tr p) x = eval p (1+x) := by
  induction p with
  | nil => rfl
  | cons c p ih => rw [tr, eval_add1, ih, eval_cons]

theorem eval_half (p : List ℤ) (x : ℝ) :
    eval (half p) x = (2:ℝ)^p.length * eval p (x/2) := by
  induction p with
  | nil => simp [half]
  | cons c p ih =>
    rw [half, eval_cons, ih, eval_cons, List.length_cons]
    push_cast
    rw [pow_succ]
    ring

private theorem prefix_pos {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) (p : List ℤ) (s : ℤ)
    (hs : 0 < s) (h : goodTail s p = true) : 0 < (s:ℝ) + x * eval p x := by
  have hs' : 0 < (s:ℝ) := by exact_mod_cast hs
  induction p generalizing s with
  | nil => simpa only [eval_nil, mul_zero, add_zero] using hs'
  | cons c p ih =>
    simp only [goodTail, Bool.and_eq_true, decide_eq_true_eq] at h
    have hc : 0 < ((s+c:ℤ):ℝ) := by exact_mod_cast h.1
    have hh := ih (s+c) h.1 h.2 hc
    rcases h0.eq_or_lt with he | hx
    · simpa only [← he, zero_mul, add_zero] using hs'
    · have hp := add_pos_of_nonneg_of_pos
        (mul_nonneg (sub_nonneg.mpr h1) hs'.le) (mul_pos hx hh)
      rw [eval_cons]
      rw [Int.cast_add] at hp
      linarith only [hp]

private theorem good_pos (p : List ℤ) (h : good p = true)
    {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : 0 < eval p x := by
  cases p with
  | nil => contradiction
  | cons c p =>
    simp only [good, Bool.and_eq_true, decide_eq_true_eq] at h
    exact prefix_pos h0 h1 p c h.1 h.2

theorem check_pos (d : ℕ) (l : List ℤ) (hc : check d l = true)
    {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : 0 < eval l x := by
  induction d generalizing l x with
  | zero => exact good_pos l hc h0 h1
  | succ d ih =>
    simp only [check, Bool.or_eq_true, Bool.and_eq_true] at hc
    rcases hc with h | ⟨hl,hr⟩
    · exact good_pos l h h0 h1
    suffices h : 0 < eval (half l) (2*x) by
      rw [eval_half, mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] at h
      exact pos_of_mul_pos_right h (by positivity)
    rcases le_total (2*x) 1 with h | h
    · exact ih _ hl (by positivity) h
    · have hh := ih _ hr (sub_nonneg.mpr h) (by linarith)
      rwa [eval_tr, add_sub_cancel] at hh

private theorem eval_nonneg (p : List ℤ) (h : ∀ a ∈ p, (0:ℤ) ≤ a)
    {x : ℝ} (hx : 0 ≤ x) : 0 ≤ eval p x := by
  induction p with
  | nil => exact le_rfl
  | cons a p ih =>
    rw [eval_cons]
    exact add_nonneg (Int.cast_nonneg (h a (by simp)))
      (mul_nonneg hx (ih fun b hb => h b (List.mem_cons_of_mem _ hb)))

theorem coeffPos_pos (l : List ℤ) (hc : coeffPos l = true)
    {x : ℝ} (hx : 0 ≤ x) : 0 < eval l x := by
  cases l with
  | nil => contradiction
  | cons c p =>
    simp only [coeffPos, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hc
    exact add_pos_of_pos_of_nonneg (Int.cast_pos.mpr hc.1) (mul_nonneg hx (eval_nonneg p hc.2 hx))

/-- The two tests together cover the positive half-line including zero. -/
theorem ray_pos (d : ℕ) (l : List ℤ) (hc : check d l = true)
    (ht : coeffPos (tr l) = true) {x : ℝ} (hx : 0 ≤ x) : 0 < eval l x := by
  rcases le_total x 1 with h | h
  · exact check_pos d l hc hx h
  · have hh := coeffPos_pos _ ht (sub_nonneg.mpr h)
    rwa [eval_tr, add_sub_cancel] at hh

end ConwaySloane.Paper285.Poly
end
