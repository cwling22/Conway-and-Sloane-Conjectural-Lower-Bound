module

public import P285Polynomial
public import P285Packing
public import P285Regions
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# From interval certificates to the radial comparison

Section 5 of Paper 28.5. The analytic error and the passage from integer
prefix sums to the pointwise inequality are proved here. The exact grid
data, polynomial expansions and their finite sign tests are the explicit
hypothesis `RadialGrid`. The tail uses the checked sign of `P`.
-/

@[expose] public section
noncomputable section

namespace ConwaySloane.Paper285

def markWeight (a : Bool) : ℝ := if a then rho else 1

theorem markWeight_pos (a : Bool) : 0 < markWeight a := by
  cases a <;> norm_num [markWeight, rho]

def radialKernel (d : ℝ) : ℝ := Real.exp (-(t*d^2)) * P (t*d^2)

namespace Radial

/-- Antiderivative of the lens term r L(r,d) / v above r = d/2. -/
def J (d r : ℝ) : ℝ := r^5/5 - 3*d*r^4/16 + d^3*r^2/32

def band (k : ℕ) (l z d : ℝ) : ℝ :=
  if d < 2*z then pairWeight k z d * (J d z - J d (max l (d/2))) else 0

def short (d : ℝ) : ℝ :=
  (m - A^2)/2 * pairWeight 6 A d * (max (A-d/2) 0)^2 * (A+d/4) +
  band 2 (h/2) (0.57735*h) d + band 3 (0.57735*h) (0.61237*h) d +
  band 4 (0.61237*h) (0.70710*h) d + band 6 (0.70710*h) A d

def Rstar (r : ℝ) : ℝ := -(C+b)/r + m*r^2/2 - 3*r^4/20

def reward (d : ℝ) : ℝ :=
  if d < 2*T then C/2 * max (1 - d/(2*A)) 0 +
    d/4 * (Rstar T - Rstar (max A (d/2))) else 0

def Gr (d : ℝ) : ℝ := short d - reward d

end Radial

/-- Symmetric radial charge using the primitive formulas of Section 5. -/
def W (q : Bool → ℝ → ℝ) (a c : Bool) (d : ℝ) : ℝ :=
  v * Radial.Gr d + (pe q a d + pe q c d)/2

theorem W_tail (q : Bool → ℝ → ℝ) (a c : Bool) {d : ℝ} (hd : 2*T ≤ d) :
    W q a c d = 0 := by
  have ha : 2*A ≤ d := (by norm_num [A, T] : 2*A ≤ 2*T).trans hd
  have hs : S < d := lt_of_lt_of_le (by norm_num [S, T]) hd
  have h1 : 2*(0.57735*h) ≤ d := (by norm_num [h, T] : 2*(0.57735*h) ≤ 2*T).trans hd
  have h2 : 2*(0.61237*h) ≤ d := (by norm_num [h, T] : 2*(0.61237*h) ≤ 2*T).trans hd
  have h3 : 2*(0.70710*h) ≤ d := (by norm_num [h, T] : 2*(0.70710*h) ≤ 2*T).trans hd
  have hb : A - d/2 ≤ 0 := by linarith only [ha]
  simp [W, Radial.Gr, Radial.short, Radial.band, Radial.reward, pe, max_eq_right hb,
    not_lt.mpr ha, not_lt.mpr hd, not_lt.mpr h1, not_lt.mpr h2, not_lt.mpr h3, not_le.mpr hs]

theorem radial_tail (q : Bool → ℝ → ℝ) (a c : Bool) {d : ℝ} (hd : 2*T ≤ d) :
    markWeight a * markWeight c * radialKernel d < W q a c d := by
  have hz := P_neg (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by norm_num [T]) hd 2) (by norm_num [t]))
  rw [W_tail q a c hd]
  exact mul_neg_of_pos_of_neg (mul_pos (markWeight_pos a) (markWeight_pos c))
    (mul_neg_of_pos_of_neg (Real.exp_pos _) hz)

namespace Radial

/-- Truncation of exp(-w) through degree n. -/
def E (n : ℕ) (w : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (n+1), (-w)^j / (j.factorial : ℝ)

/-- The Lagrange remainder has no additional exponential factor on this half-line. -/
theorem taylor_error (n : ℕ) {w : ℝ} (hw : 0 ≤ w) :
    |Real.exp (-w) - E n w| ≤ w^(n+1) / ((n+1).factorial : ℝ) := by
  rcases hw.eq_or_lt with he | hp
  · subst w
    simp [E, zero_pow_eq, ite_div]
  have hne : (0:ℝ) ≠ -w := (neg_lt_zero.mpr hp).ne'
  obtain ⟨z, hz, he⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := n) hne
    Real.contDiff_exp.contDiffOn
  have hpoly : taylorWithinEval Real.exp n (Set.uIcc 0 (-w)) 0 (-w) = E n w := by
    rw [taylor_within_apply, E]
    apply Finset.sum_congr rfl
    intro j _
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hne)
      Real.contDiff_exp.contDiffAt Set.left_mem_uIcc, iteratedDeriv_eq_iterate,
      Real.iter_deriv_exp, Real.exp_zero, sub_zero, smul_eq_mul, mul_one, div_eq_inv_mul]
  rw [Set.uIoo_of_ge (neg_nonpos.mpr hp.le)] at hz
  rw [hpoly, iteratedDeriv_eq_iterate, Real.iter_deriv_exp, sub_zero] at he
  rw [he, abs_div, abs_mul, abs_pow, abs_neg, abs_of_pos hp, abs_of_pos (Real.exp_pos _),
    abs_of_nonneg (Nat.cast_nonneg _)]
  exact div_le_div_of_nonneg_right
    (mul_le_of_le_one_left (by positivity) (Real.exp_le_one_iff.mpr hz.2.le)) (by positivity)

def scale : ℝ := 10^36

theorem scale_pos : 0 < scale := by norm_num [scale]

def e0 (z : ℝ) : ℝ := ⌊scale * E 96 z⌋

private theorem scale_factorial : scale * 12^97 ≤ (Nat.factorial 97 : ℝ) := by
  unfold scale
  exact_mod_cast (show (10:ℕ)^36 * 12^97 ≤ Nat.factorial 97 by decide +kernel)

theorem e0_error {z : ℝ} (hz : 0 ≤ z) (hu : z ≤ 12) :
    |scale * Real.exp (-z) - e0 z| ≤ 2 := by
  have h1 : |scale * Real.exp (-z) - scale * E 96 z| ≤ 1 := by
    rw [← mul_sub, abs_mul, abs_of_pos scale_pos]
    refine (mul_le_mul_of_nonneg_left (taylor_error 96 hz) scale_pos.le).trans ?_
    rw [← mul_div_assoc, div_le_iff₀ (by positivity), one_mul]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz hu 97) scale_pos.le).trans
      scale_factorial
  have h2 : |scale * E 96 z - e0 z| ≤ 1 := by
    rw [e0, abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
    exact (Int.fract_lt_one _).le
  exact (abs_sub_le _ (scale * E 96 z) _).trans ((add_le_add h1 h2).trans (by norm_num))

/-- All grid endpoints satisfy this bound because t h² exceeds one. -/
theorem e0_mem {z : ℝ} (hz : 1 ≤ z) (hu : z ≤ 12) : e0 z ∈ Set.Icc (0:ℝ) scale := by
  have he := abs_sub_le_iff.mp (e0_error (zero_le_one.trans hz) hu)
  have hlo : 2 ≤ scale * Real.exp (-z) := by
    rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
    have hb : Real.exp z ≤ (3:ℝ)^12 := by
      refine (Real.exp_le_exp.mpr hu).trans ?_
      rw [show (12:ℝ) = ↑(12:ℕ) * 1 by norm_num, Real.exp_natCast_mul]
      exact pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le 12
    unfold scale
    linarith only [hb]
  have hhi : scale * Real.exp (-z) ≤ scale / 2 := by
    rw [Real.exp_neg, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left scale_pos.le (by norm_num)
      (by linarith only [hz, Real.add_one_le_exp z])
  have hs : 4 ≤ scale := by norm_num [scale]
  constructor <;> linarith only [hlo, hhi, hs, he.1, he.2]

def eps (D : ℝ) : ℝ := 2 + scale * (D^23 / (Nat.factorial 23 : ℝ))

theorem split_error {z d D : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 12) (hd : 0 ≤ d)
    (hd' : d ≤ D) (he : e0 z ∈ Set.Icc (0:ℝ) scale) :
    |scale * Real.exp (-(z+d)) - e0 z * E 22 d| ≤ eps D := by
  rw [neg_add, Real.exp_add, ← mul_assoc]
  refine (abs_sub_le _ (e0 z * Real.exp (-d)) _).trans (add_le_add ?_ ?_)
  · rw [← sub_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr hd))).trans (e0_error hz hz')
  · rw [← mul_sub, abs_mul, abs_of_nonneg he.1]
    exact mul_le_mul he.2 ((taylor_error 22 hd).trans
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ hd hd' 23) (by positivity)))
        (abs_nonneg _) scale_pos.le

/-- Horner evaluation for real coefficient lists in ascending order. -/
def val : List ℝ → ℝ → ℝ
  | [], _ => 0
  | c :: p, u => c + u * val p u

def l1 : List ℝ → ℝ
  | [] => 0
  | c :: p => |c| + l1 p

def floors (p : List ℝ) : List ℤ := p.map (fun x => ⌊x⌋)

theorem val_bound (p : List ℝ) {u : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) :
    |val p u| ≤ l1 p := by
  induction p with
  | nil => simp [val, l1]
  | cons c p ih =>
    rw [val, l1]
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [abs_mul, abs_of_nonneg hu.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hu.2).trans ih

theorem floor_le (p : List ℝ) {u : ℝ} (hu : 0 ≤ u) :
    eval (floors p) u ≤ val p u := by
  induction p with
  | nil => exact le_rfl
  | cons c p ih =>
    change (⌊c⌋ : ℝ) + u * eval (floors p) u ≤ c + u * val p u
    exact add_le_add (Int.floor_le _) (mul_le_mul_of_nonneg_left ih hu)

theorem floor_error (p : List ℝ) {u : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) :
    val p u - eval (floors p) u ≤ (p.length : ℝ) := by
  induction p with
  | nil => simp [floors, val]
  | cons c p ih =>
    change (c + u * val p u) - ((⌊c⌋ : ℝ) + u * eval (floors p) u) ≤ _
    have h := (mul_le_mul_of_nonneg_left ih hu.1).trans
      (mul_le_of_le_one_left (Nat.cast_nonneg _) hu.2)
    rw [List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith only [h, Int.lt_floor_add_one c]

theorem val_scale (p : List ℝ) (s u : ℝ) :
    val (p.map (s * ·)) u = s * val p u := by
  induction p with
  | nil => simp [val]
  | cons c p ih => rw [List.map_cons, val, ih, val]; ring

theorem val_weight (p : List ℤ) (s u : ℝ) :
    val (p.map (fun a : ℤ => s * (a:ℝ))) u = s * eval p u := by
  induction p with
  | nil => simp [val]
  | cons c p ih => rw [List.map_cons, val, ih, eval_cons]; ring

/-- Coefficientwise lower enclosure of v times a polynomial. -/
def enclose (p : List ℝ) (vl vh : ℝ) : List ℝ :=
  p.map fun c => min (vl*c) (vh*c)

theorem enclose_le (p : List ℝ) {vl vh u : ℝ} (hl : vl ≤ v) (hh : v ≤ vh)
    (hu : 0 ≤ u) : val (enclose p vl vh) u ≤ v * val p u := by
  induction p with
  | nil => simp [val, enclose]
  | cons c p ih =>
    change min (vl*c) (vh*c) + u * val (enclose p vl vh) u ≤ v * (c + u * val p u)
    rw [mul_add, mul_left_comm v u]
    refine add_le_add ?_ (mul_le_mul_of_nonneg_left ih hu)
    rcases le_total 0 c with hc | hc
    · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_right hl hc)
    · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_right hh hc)

/-- Coefficients on a grid interval [x,y]. The list p represents P(z),
f represents the unrounded product, gr the short-range difference and
base the lower enclosure of the full charge including the two profiles. -/
structure Piece where
  x : ℝ
  y : ℝ
  p : List ℝ
  f : List ℝ
  gr : List ℝ
  base : List ℝ

namespace Piece

def atU (I : Piece) (u : ℝ) : ℝ := I.x + (I.y - I.x)*u
def z0 (I : Piece) : ℝ := t * I.x^2
def delta (I : Piece) (u : ℝ) : ℝ := t * (I.atU u)^2 - I.z0
def D (I : Piece) : ℝ := t * I.y^2 - I.z0
def error (I : Piece) : ℝ := eps I.D * l1 I.p + 87

/-- The integer polynomial used for the prefix-sum test. -/
def lower (I : Piece) (w : ℝ) : List ℤ :=
  Poly.plus (floors (I.base.map (scale * ·)))
    (Poly.plus (floors ((floors I.f).map (fun c : ℤ => -w * (c:ℝ)))) [⌊-w * I.error⌋])

/-- The left interval gives the actual value at S. The polynomial on
the right of S extends the zero charge back to that endpoint. -/
def uses (I : Piece) (u : ℝ) : Prop := u ∈ Set.Icc (0:ℝ) 1 ∧ (I.x = S → 0 < u)

/-- Exact algebraic identities for a piece and the finite checks on it.
All identities use polynomial expressions without exponentials. -/
structure Valid (I : Piece) (q : Bool → ℝ → ℝ) (a c : Bool) (vl vh : ℝ) : Prop where
  left : h ≤ I.x
  ordered : I.x < I.y
  right : I.y ≤ 2*T
  degree : I.f.length ≤ 87
  kernelPoly : ∀ u, I.uses u → val I.p u = P (t * (I.atU u)^2)
  productPoly : ∀ u, I.uses u → val I.f u = e0 I.z0 * E 22 (I.delta u) * val I.p u
  shapePoly : ∀ u, I.uses u → val I.gr u = Gr (I.atU u)
  chargePoly : ∀ u, I.uses u → val I.base u =
    val (enclose I.gr vl vh) u + (pe q a (I.atU u) + pe q c (I.atU u))/2
  sign : Poly.check 0 (I.lower (markWeight a * markWeight c)) = true

variable {I : Piece} {q : Bool → ℝ → ℝ} {a c : Bool} {vl vh u : ℝ}

theorem approx_upper (H : I.Valid q a c vl vh) (hu : I.uses u) :
    scale * radialKernel (I.atU u) ≤ eval (floors I.f) u + I.error := by
  have ht : 0 < t := by norm_num [t]
  have hx : 0 ≤ I.x := le_trans (by norm_num [h]) H.left
  have hxy := sub_nonneg.mpr H.ordered.le
  have hxu : I.x ≤ I.atU u := le_add_of_nonneg_right (mul_nonneg hxy hu.1.1)
  have huy : I.atU u ≤ I.y := by
    unfold atU
    linarith only [mul_le_of_le_one_right hxy hu.1.2]
  have hz : 0 ≤ I.z0 := mul_nonneg ht.le (sq_nonneg _)
  have hz' : I.z0 ≤ 12 := (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hx (H.ordered.le.trans H.right) 2) ht.le).trans (by norm_num [t, T])
  have hd : 0 ≤ I.delta u := sub_nonneg.mpr
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxu 2) ht.le)
  have hd' : I.delta u ≤ I.D := sub_le_sub
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hx.trans hxu) huy 2) ht.le) (le_refl I.z0)
  have h1 : 1 ≤ I.z0 :=
    (by norm_num [t, h] : 1 ≤ t*h^2).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num [h]) H.left 2) ht.le)
  have hs := split_error hz hz' hd hd' (e0_mem h1 hz')
  rw [show I.z0 + I.delta u = t * (I.atU u)^2 from add_sub_cancel _ _] at hs
  have hm := mul_le_mul hs (val_bound I.p hu.1) (abs_nonneg _) ((abs_nonneg _).trans hs)
  rw [← abs_mul, sub_mul, H.kernelPoly u hu] at hm
  have hf : scale * radialKernel (I.atU u) - val I.f u ≤ eps I.D * l1 I.p := by
    rw [H.productPoly u hu, H.kernelPoly u hu, radialKernel, ← mul_assoc]
    exact (le_abs_self _).trans hm
  have hl : (I.f.length : ℝ) ≤ 87 := by exact_mod_cast H.degree
  unfold error
  linarith only [hf, (floor_error I.f hu.1).trans hl]

theorem valid_comparison (H : I.Valid q a c vl vh) (hl : vl ≤ v) (hh : v ≤ vh)
    (hu : I.uses u) :
    markWeight a * markWeight c * radialKernel (I.atU u) < W q a c (I.atU u) := by
  let w := markWeight a * markWeight c
  have hw : 0 < w := mul_pos (markWeight_pos a) (markWeight_pos c)
  have hbase : val I.base u ≤ W q a c (I.atU u) := by
    rw [H.chargePoly u hu, W, ← H.shapePoly u hu]
    exact add_le_add (enclose_le _ hl hh hu.1.1) le_rfl
  have hb : eval (floors (I.base.map (scale * ·))) u ≤ scale * W q a c (I.atU u) := by
    refine (floor_le _ hu.1.1).trans ?_
    rw [val_scale]
    exact mul_le_mul_of_nonneg_left hbase scale_pos.le
  have hf : eval (floors ((floors I.f).map (fun r : ℤ => -w * (r:ℝ)))) u ≤
      -w * eval (floors I.f) u := by
    refine (floor_le _ hu.1.1).trans ?_
    rw [val_weight]
  have hp : 0 < eval (I.lower w) u := Poly.check_pos 0 _ H.sign hu.1.1 hu.1.2
  rw [lower, Poly.eval_plus, Poly.eval_plus, eval_cons, eval_nil, mul_zero, add_zero] at hp
  have hs := hp.trans_le (add_le_add hb (add_le_add hf (Int.floor_le (-w * I.error))))
  have he := mul_le_mul_of_nonneg_left (approx_upper H hu) hw.le
  apply lt_of_mul_lt_mul_left _ scale_pos.le
  change scale * (w * radialKernel (I.atU u)) < _
  linarith only [hs, he]

end Piece

/-- Finite data for one unordered pair of marks. -/
structure Strip (q : Bool → ℝ → ℝ) (a c : Bool) where
  vl : ℝ
  vh : ℝ
  low : vl ≤ v
  high : v ≤ vh
  piece : Fin 413 → Piece
  start : (piece 0).x = h
  finish : (piece (Fin.last 412)).y = 2*T
  join : ∀ i : Fin 412, (piece i.castSucc).y = (piece i.succ).x
  valid : ∀ i, (piece i).Valid q a c vl vh

/-- Choosing the first interval with upper endpoint at least d gives
precedence to the charged side of S. -/
theorem Strip.comparison {q : Bool → ℝ → ℝ} {a c : Bool} (s : Strip q a c)
    {d : ℝ} (hd : h ≤ d) (hd' : d ≤ 2*T) :
    markWeight a * markWeight c * radialKernel d < W q a c d := by
  let J := Finset.univ.filter (fun i => d ≤ (s.piece i).y)
  have hn : J.Nonempty := ⟨Fin.last 412, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, hd'.trans_eq s.finish.symm⟩⟩
  let i := J.min' hn
  have hi : d ≤ (s.piece i).y := (Finset.mem_filter.mp (J.min'_mem hn)).2
  have hmin : ∀ j, d ≤ (s.piece j).y → i ≤ j :=
    fun j hj => Finset.min'_le J j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
  have hs : (s.piece i).x = h ∨ (s.piece i).x < d := by
    suffices ∀ j : Fin 413, i = j → (s.piece j).x = h ∨ (s.piece j).x < d from this i rfl
    intro j
    refine Fin.cases (fun _ => Or.inl s.start) ?_ j
    intro k hk
    right
    rw [← s.join k]
    apply lt_of_not_ge
    intro hge
    have hh := hmin k.castSucc hge
    rw [hk] at hh
    exact (not_le_of_gt Fin.castSucc_lt_succ) hh
  let I := s.piece i
  have hx : I.x ≤ d := hs.elim (fun h0 => h0.trans_le hd) (fun h0 => h0.le)
  have hxy : 0 < I.y - I.x := sub_pos.mpr (s.valid i).ordered
  let u := (d - I.x) / (I.y - I.x)
  have hu : I.uses u := by
    refine ⟨⟨div_nonneg (sub_nonneg.mpr hx) hxy.le, (div_le_one hxy).mpr
      (sub_le_sub hi (le_refl _))⟩, ?_⟩
    intro he
    have hlt : I.x < d := hs.resolve_left fun he' =>
      (by norm_num [S, h] : S ≠ h) (he.symm.trans he')
    exact div_pos (sub_pos.mpr hlt) hxy
  have he : I.atU u = d := by
    unfold Piece.atU u
    rw [mul_div_cancel₀ _ hxy.ne', add_sub_cancel]
  exact he ▸ Piece.valid_comparison (s.valid i) s.low s.high hu

end Radial

/-- Three pairs of marks, each requiring 413 interval checks.
The profiles are parameters so that the same functions can be used
in the angular estimate and in the radial comparison. -/
def RadialGrid (q : Bool → ℝ → ℝ) : Prop :=
  ∀ a c : Bool, a ≤ c → Nonempty (Radial.Strip q a c)

/-- Section 5, conditional on the three finite grids of algebraic certificates. -/
theorem radial_comparison (q : Bool → ℝ → ℝ) (cert : RadialGrid q)
    (a c : Bool) {d : ℝ} (hd : h ≤ d) :
    markWeight a * markWeight c * radialKernel d ≤ W q a c d := by
  rcases le_total (2*T) d with ht | ht
  · exact (radial_tail q a c ht).le
  rcases le_total a c with hac | hca
  · obtain ⟨s⟩ := cert a c hac
    exact (s.comparison hd ht).le
  · obtain ⟨s⟩ := cert c a hca
    rw [mul_comm (markWeight a), W, add_comm (pe q a d)]
    exact (s.comparison hd ht).le

end ConwaySloane.Paper285
end
end
