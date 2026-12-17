module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# The Conway–Sloane lower bound for vector quantization

J. H. Conway and N. J. A. Sloane, *A Lower Bound on the Average Error of
Vector Quantizers*, IEEE Trans. Information Theory 31 (1985), 106–109.
DOI 10.1109/TIT.1985.1056993. See equations (1), (4), (5) and Section II.

The source is uniform on the unit cube. The density factor in (1) is one.
Every finite nonempty subset of ℝⁿ is allowed as a codebook. Cells may
have different shapes and volumes. No optimizer is assumed to exist.

`ConwaySloane.Conjecture` is the proposed inequality, left open.
`conjecture_iff_codebooks` reduces it to a bound for one arbitrary codebook.
`tendsto_scaledOptimal` identifies the infimum with the limit in (1).
`conjecture_iff_limit` restates the target using this limit.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter
open scoped Topology Real

namespace ConwaySloane

/-! ## The constant on the right of (4) -/

/-- Equation (5), with H₀ = 0. -/
def H (m : ℕ) : ℝ := ∑ i ∈ Finset.range m, 1 / ((i : ℝ) + 1)

/-- Schläfli's function in the convention of Section II, p. 108.
For x ≥ 1 we write arcsec x as arccos (1 / x).
The unused index 0 is assigned zero. -/
def schlafli : ℕ → ℝ → ℝ
  | 0 => fun _ => 0
  | 1 => fun _ => 1
  | 2 => fun x => Real.arccos (1 / x) / π
  | k + 3 => fun x =>
      (∫ t in ((k : ℝ) + 2)..x,
        schlafli (k + 1) (t - 2) / (t * Real.sqrt (t ^ 2 - 1))) / π

/-- The right-hand side of (4), p. 107. All fractional powers are real. -/
def lowerBound (n : ℕ) : ℝ :=
  let d : ℝ := n
  (d + 3 - 2 * H (n + 2)) / (4 * d * (d + 1)) *
    (d + 1) ^ (1 / d) * (n.factorial : ℝ) ^ (4 / d) *
    (schlafli n d) ^ (2 / d)

/-! ## Quantization for the uniform source in (1) -/

/-- Coordinates with product Lebesgue measure. Squared distance is Euclidean. -/
abbrev Point (n : ℕ) := Fin n → ℝ

def cube (n : ℕ) : Set (Point n) := Set.Icc 0 (fun _ => 1)

def sqDist {n : ℕ} (x y : Point n) : ℝ := ∑ j, (x j - y j) ^ 2

/-- Distinct reconstruction points anywhere in ℝⁿ, including outside the cube. -/
structure Codebook (n : ℕ) where
  sites : Finset (Point n)
  nonempty : sites.Nonempty

variable {n : ℕ}

instance : Nonempty (Codebook n) := ⟨⟨{0}, Finset.singleton_nonempty _⟩⟩

/-- The closest squared distance. Ties give the same cost. -/
def error (C : Codebook n) (x : Point n) : ℝ :=
  C.sites.inf' C.nonempty (fun y => sqDist x y)

/-- Mean-squared error per coordinate for the uniform input. -/
def mse (C : Codebook n) : ℝ :=
  (∫ x in cube n, error C x) / (n : ℝ)

/-- Fixed-rate normalization for a cube of volume one. -/
def nsm (C : Codebook n) : ℝ :=
  (C.sites.card : ℝ) ^ (2 / (n : ℝ)) * mse C

/-- Infimum over *all* finite codebooks in dimension n. -/
def G (n : ℕ) : ℝ := ⨅ C : Codebook n, nsm C

/-- The optimal per-coordinate MSE at budget M ≥ 1.
Repeated labels can be discarded. The value at M = 0 is immaterial at infinity. -/
def optimalMSE (n M : ℕ) : ℝ :=
  ⨅ C : {C : Codebook n // C.sites.card ≤ M}, mse C.val

def scaledOptimal (n M : ℕ) : ℝ :=
  (M : ℝ) ^ (2 / (n : ℝ)) * optimalMSE n M

/-- Equation (1) specialized to the unit cube, with proposed limit g. -/
def IsQuantizationConstant (n : ℕ) (g : ℝ) : Prop :=
  Tendsto (scaledOptimal n) atTop (𝓝 g)

/-- The proposed inequality (4) in every positive dimension.
This is a proposition to prove. No axiom asserts it. -/
def Conjecture : Prop :=
  ∀ n : ℕ, 0 < n → lowerBound n ≤ G n

/-! ## Basic checks and reduction to a bound for one arbitrary codebook -/

theorem measurableSet_cube (n : ℕ) : MeasurableSet (cube n) := measurableSet_Icc

theorem volume_cube (n : ℕ) : volume (cube n) = 1 := by
  simp [cube, Real.volume_Icc_pi]

theorem sqDist_nonneg (x y : Point n) : 0 ≤ sqDist x y :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem error_nonneg (C : Codebook n) (x : Point n) : 0 ≤ error C x :=
  Finset.le_inf' _ _ fun y _ => sqDist_nonneg x y

theorem error_le (C : Codebook n) (x : Point n) {y : Point n} (hy : y ∈ C.sites) :
    error C x ≤ sqDist x y :=
  Finset.inf'_le _ hy

theorem continuous_error (C : Codebook n) : Continuous (error C) := by
  apply Continuous.finset_inf'_apply (f := fun y x => sqDist x y)
  intro y _
  exact continuous_finsetSum _ fun j _ => ((continuous_apply j).sub continuous_const).pow 2

theorem integrable_error (C : Codebook n) : IntegrableOn (error C) (cube n) :=
  (continuous_error C).integrableOn_Icc

theorem mse_nonneg (C : Codebook n) : 0 ≤ mse C :=
  div_nonneg (integral_nonneg (error_nonneg C)) (Nat.cast_nonneg n)

theorem nsm_nonneg (C : Codebook n) : 0 ≤ nsm C :=
  mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (mse_nonneg C)

theorem G_le_nsm (C : Codebook n) : G n ≤ nsm C :=
  ciInf_le ⟨0, by rintro _ ⟨D, rfl⟩; exact nsm_nonneg D⟩ C

theorem le_G_iff (b : ℝ) : b ≤ G n ↔ ∀ C : Codebook n, b ≤ nsm C :=
  ⟨fun h C => h.trans (G_le_nsm C), fun h => le_ciInf h⟩

/-- A proof may work with a single completely arbitrary finite codebook. -/
theorem conjecture_iff_codebooks :
    Conjecture ↔ ∀ n : ℕ, 0 < n → ∀ C : Codebook n, lowerBound n ≤ nsm C := by
  simp only [Conjecture, le_G_iff]

/-! ## General finite-output assignments -/

/-- Nearest-neighbor coding costs no more than any measurable assignment
to the given sites, even if the assignment is only valid almost everywhere. -/
theorem mse_le_assignment (C : Codebook n) (q : Point n → Point n)
    (hq : Measurable q)
    (hC : ∀ᵐ x ∂volume.restrict (cube n), q x ∈ C.sites) :
    mse C ≤ (∫ x in cube n, sqDist x (q x)) / (n : ℝ) := by
  have hmaj : IntegrableOn (fun x => ∑ y ∈ C.sites, sqDist x y) (cube n) := by
    refine Continuous.integrableOn_Icc ?_
    exact continuous_finsetSum _ fun y _ =>
      continuous_finsetSum _ fun j _ => ((continuous_apply j).sub continuous_const).pow 2
  have hmeas : Measurable (fun x => sqDist x (q x)) := by
    exact Finset.measurable_sum _ fun j _ =>
      ((measurable_pi_apply j).sub ((measurable_pi_apply j).comp hq)).pow_const 2
  have hint : IntegrableOn (fun x => sqDist x (q x)) (cube n) := by
    apply Integrable.mono' hmaj hmeas.aestronglyMeasurable
    filter_upwards [hC] with x hx
    rw [Real.norm_of_nonneg (sqDist_nonneg x (q x))]
    exact Finset.single_le_sum (f := sqDist x) (fun y _ => sqDist_nonneg x y) hx
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
  exact integral_mono_ae (integrable_error C) hint
    (hC.mono fun x hx => error_le C x hx)

/-- A measurable nearest-site map exists. The first minimum in an
enumeration of the sites breaks ties, even on cell boundaries. -/
theorem exists_measurable_nearest (C : Codebook n) :
    ∃ q : Point n → Point n, Measurable q ∧ (∀ x, q x ∈ C.sites) ∧
      ∀ x, sqDist x (q x) = error C x := by
  classical
  have : Nonempty C.sites := C.nonempty.to_subtype
  obtain ⟨y, hy⟩ := exists_surjective_nat C.sites
  let p (x : Point n) (i : ℕ) := sqDist x (y i).val = error C x
  have hp (x : Point n) : ∃ i, p x i := by
    obtain ⟨z, hz, he⟩ := Finset.exists_mem_eq_inf' C.nonempty (sqDist x)
    obtain ⟨i, hi⟩ := hy ⟨z, hz⟩
    exact ⟨i, by unfold p; rw [hi]; exact he.symm⟩
  have hm (i : ℕ) : MeasurableSet {x | p x i} := by
    have hc : Continuous (fun x => sqDist x (y i).val) :=
      continuous_finsetSum _ fun j _ => ((continuous_apply j).sub continuous_const).pow 2
    exact measurableSet_eq_fun hc.measurable (continuous_error C).measurable
  refine ⟨fun x => (y (Nat.find (hp x))).val, ?_, fun x => (y _).property,
    fun x => Nat.find_spec (hp x)⟩
  exact (measurable_of_countable (fun i => (y i).val)).comp (measurable_find hp hm)

/-- Equivalently, one can quantify over all measurable encoders with
a finite output set, without first imposing a nearest-neighbor rule. -/
theorem conjecture_iff_assignments :
    Conjecture ↔ ∀ n : ℕ, 0 < n → ∀ (C : Codebook n) (q : Point n → Point n),
      Measurable q → (∀ᵐ x ∂volume.restrict (cube n), q x ∈ C.sites) →
      lowerBound n ≤ (C.sites.card : ℝ) ^ (2 / (n : ℝ)) *
        ((∫ x in cube n, sqDist x (q x)) / (n : ℝ)) := by
  rw [conjecture_iff_codebooks]
  constructor
  · intro h n hn C q hq hC
    exact (h n hn C).trans (mul_le_mul_of_nonneg_left (mse_le_assignment C q hq hC)
      (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  · intro h n hn C
    obtain ⟨q, hq, hC, he⟩ := exists_measurable_nearest C
    specialize h n hn C q hq (Eventually.of_forall hC)
    simp_rw [he] at h
    exact h

/-! ## Comparing a codebook with copies on a grid

Each of the kⁿ small cubes gets a scaled copy of C. The nearest point
in the combined codebook can only improve on using the local copy.
Using a sum of nonnegative costs lets us include all cube boundaries.
-/

namespace Grid

variable {k : ℕ}

abbrev Index (n k : ℕ) := Fin n → Fin k

def offset (i : Index n k) : Point n := fun j => (i j : ℕ)

def place (i : Index n k) (y : Point n) : Point n :=
  (k : ℝ)⁻¹ • (offset i + y)

def copies (hk : 0 < k) (C : Codebook n) : Codebook n where
  sites := (Finset.univ ×ˢ C.sites).image
    (fun p : Index n k × Point n => place p.1 p.2)
  nonempty := by
    have hi : (Finset.univ : Finset (Index n k)).Nonempty :=
      ⟨fun _ => ⟨0, hk⟩, Finset.mem_univ _⟩
    exact (hi.product C.nonempty).image _

theorem copies_card (hk : 0 < k) (C : Codebook n) :
    (copies hk C).sites.card ≤ k ^ n * C.sites.card := by
  refine Finset.card_image_le.trans ?_
  simp [Index]

theorem place_mem (hk : 0 < k) (C : Codebook n) (i : Index n k)
    {y : Point n} (hy : y ∈ C.sites) : place i y ∈ (copies hk C).sites :=
  Finset.mem_image.mpr ⟨(i, y), Finset.mem_product.mpr ⟨Finset.mem_univ _, hy⟩, rfl⟩

private theorem exists_digit (hk : 0 < k) (z : ℝ) (hz : 0 ≤ z) (hu : z ≤ k) :
    ∃ i : Fin k, 0 ≤ z - (i.val : ℝ) ∧ z - (i.val : ℝ) ≤ 1 := by
  rcases hu.eq_or_lt with he | hl
  · refine ⟨⟨k - 1, by omega⟩, ?_⟩
    simp only [he, Nat.cast_sub hk, Nat.cast_one]
    constructor <;> linarith
  · refine ⟨⟨⌊z⌋₊, (Nat.floor_lt hz).mpr hl⟩, sub_nonneg.mpr (Nat.floor_le hz), ?_⟩
    exact sub_le_iff_le_add'.mpr (Nat.lt_floor_add_one z).le

theorem cover (hk : 0 < k) (x : Point n) (hx : x ∈ cube n) :
    ∃ i : Index n k, (k : ℝ) • x - offset i ∈ cube n := by
  have ha (j : Fin n) : 0 ≤ x j := hx.1 j
  have hb (j : Fin n) : x j ≤ 1 := hx.2 j
  have hc (j : Fin n) := exists_digit hk ((k : ℝ) * x j)
    (mul_nonneg (Nat.cast_nonneg _) (ha j))
    (mul_le_of_le_one_right (Nat.cast_nonneg _) (hb j))
  choose i hi using hc
  exact ⟨i, fun j => (hi j).1, fun j => (hi j).2⟩

theorem sqDist_place (hk : 0 < k) (x y : Point n) (i : Index n k) :
    (k : ℝ) ^ 2 * sqDist x (place i y) = sqDist ((k : ℝ) • x - offset i) y := by
  have hk' : (k : ℝ) ≠ 0 := by positivity
  unfold sqDist
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← mul_pow]
  congr 1
  simp only [place, Pi.smul_apply, smul_eq_mul, Pi.add_apply, Pi.sub_apply]
  field_simp
  ring

def localCost (C : Codebook n) (i : Index n k) (x : Point n) : ℝ :=
  (cube n).indicator (error C) ((k : ℝ) • x - offset i)

theorem localCost_nonneg (C : Codebook n) (i : Index n k) (x : Point n) :
    0 ≤ localCost C i x :=
  Set.indicator_nonneg (fun z _ => error_nonneg C z) _

theorem error_copies (hk : 0 < k) (C : Codebook n) (x : Point n) :
    (k : ℝ) ^ 2 * (cube n).indicator (error (copies hk C)) x ≤
      ∑ i : Index n k, localCost C i x := by
  by_cases hx : x ∈ cube n
  · obtain ⟨i, hi⟩ := cover hk x hx
    refine le_trans ?_ (Finset.single_le_sum (f := fun j => localCost C j x)
      (fun j _ => localCost_nonneg C j x) (Finset.mem_univ i))
    rw [Set.indicator_of_mem hx, localCost, Set.indicator_of_mem hi]
    obtain ⟨y, hy, he⟩ := Finset.exists_mem_eq_inf' C.nonempty
      (fun y => sqDist ((k : ℝ) • x - offset i) y)
    exact (mul_le_mul_of_nonneg_left (error_le _ x (place_mem hk C i hy)) (sq_nonneg _)).trans
      ((sqDist_place hk x y i).trans he.symm).le
  · rw [Set.indicator_of_notMem hx, mul_zero]
    exact Finset.sum_nonneg fun i _ => localCost_nonneg C i x

theorem integrable_localCost (hk : 0 < k) (C : Codebook n) (i : Index n k) :
    Integrable (localCost C i) volume :=
  (((integrable_error C).integrable_indicator (measurableSet_cube n)).comp_sub_right
    (offset i)).comp_smul (by positivity : (k : ℝ) ≠ 0)

theorem integral_localCost (C : Codebook n) (i : Index n k) :
    (∫ x, localCost C i x) = ((k : ℝ) ^ n)⁻¹ * ∫ x in cube n, error C x := by
  unfold localCost
  rw [Measure.integral_comp_smul_of_nonneg volume
    (fun z => (cube n).indicator (error C) (z - offset i)) (k : ℝ)
    (hR := Nat.cast_nonneg _), integral_sub_right_eq_self, integral_indicator (measurableSet_cube n)]
  simp [Point, smul_eq_mul]

/-- A grid of copies reduces the per-coordinate distortion by at least k². -/
theorem mse_copies (hk : 0 < k) (C : Codebook n) :
    (k : ℝ) ^ 2 * mse (copies hk C) ≤ mse C := by
  have hi := integrable_finsetSum (Finset.univ : Finset (Index n k))
    (f := localCost C) (fun i _ => integrable_localCost hk C i)
  have he := integral_mono_of_nonneg
    (Eventually.of_forall (fun x => mul_nonneg (sq_nonneg (k : ℝ))
      (Set.indicator_nonneg (s := cube n) (fun z _ => error_nonneg (copies hk C) z) x)))
    hi (Eventually.of_forall (error_copies hk C))
  rw [integral_const_mul, integral_indicator (measurableSet_cube n),
    integral_finsetSum _ (f := localCost C) (fun i _ => integrable_localCost hk C i)] at he
  simp only [integral_localCost, Finset.sum_const, Finset.card_univ, Index,
    Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow] at he
  rw [← mul_assoc, mul_inv_cancel₀ (by positivity : (k : ℝ) ^ n ≠ 0), one_mul] at he
  unfold mse
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right he (Nat.cast_nonneg _)

end Grid

/-! ## The infimum agrees with the high-rate limit

An arbitrary codebook C gives an upper estimate at every sufficiently large
budget M by using the largest grid of copies that fits. The scaled error is
at most (1 + 1/k)² times the NSM of C. The grid parameter k tends to infinity.
-/

private theorem budget_nonempty (n : ℕ) {M : ℕ} (hM : 0 < M) :
    Nonempty {C : Codebook n // C.sites.card ≤ M} :=
  ⟨⟨⟨{0}, Finset.singleton_nonempty _⟩, by simpa using (Nat.succ_le_of_lt hM)⟩⟩

theorem optimalMSE_le {M : ℕ} (C : Codebook n) (hC : C.sites.card ≤ M) :
    optimalMSE n M ≤ mse C := by
  unfold optimalMSE
  exact ciInf_le (f := fun D : {D : Codebook n // D.sites.card ≤ M} => mse D.val)
    ⟨0, by rintro _ ⟨D, rfl⟩; exact mse_nonneg D.val⟩ ⟨C, hC⟩

theorem G_le_scaledOptimal (n : ℕ) {M : ℕ} (hM : 0 < M) :
    G n ≤ scaledOptimal n M := by
  have : Nonempty {C : Codebook n // C.sites.card ≤ M} := budget_nonempty n hM
  apply (div_le_iff₀' (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hM) (2 / (n : ℝ)))).mp
  apply le_ciInf
  intro C
  apply (div_le_iff₀' (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hM) _)).mpr
  exact (G_le_nsm C.val).trans (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr C.property) (by positivity))
    (mse_nonneg _))

private theorem exists_grid (hn : 0 < n) {m K M : ℕ} (hm : 0 < m)
    (hM : K ^ n * m ≤ M) :
    ∃ k : ℕ, K ≤ k ∧ k ^ n * m ≤ M ∧ M < (k + 1) ^ n * m := by
  have hex : ∃ t : ℕ, M < (t + 1) ^ n * m :=
    ⟨M, (Nat.lt_succ_self M).trans_le ((Nat.le_self_pow hn.ne' _).trans
      (Nat.le_mul_of_pos_right _ hm))⟩
  let k := Nat.find hex
  have hu : M < (k + 1) ^ n * m := Nat.find_spec hex
  refine ⟨k, ?_, ?_, hu⟩
  · by_contra! h
    exact (hu.not_ge ((Nat.mul_le_mul_right m (Nat.pow_le_pow_left h n)).trans hM))
  · have hlo (j : ℕ) (hj : j < k) : (j + 1) ^ n * m ≤ M :=
      le_of_not_gt (Nat.find_min hex hj)
    cases ek : k with
    | zero => simp [zero_pow hn.ne']
    | succ j => exact hlo j (by rw [ek]; exact Nat.lt_succ_self j)

theorem scaledOptimal_le_grid (hn : 0 < n) (C : Codebook n) {M k : ℕ}
    (hk : 0 < k) (hl : k ^ n * C.sites.card ≤ M)
    (hu : M < (k + 1) ^ n * C.sites.card) :
    scaledOptimal n M ≤ (1 + 1 / (k : ℝ)) ^ 2 * nsm C := by
  have hk' : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hD : optimalMSE n M ≤ mse C / (k : ℝ) ^ 2 :=
    (optimalMSE_le (Grid.copies hk C) ((Grid.copies_card hk C).trans hl)).trans
      ((le_div_iff₀' (by positivity)).mpr (Grid.mse_copies hk C))
  have hscale : (M : ℝ) ^ (2 / (n : ℝ)) ≤
      ((k : ℝ) + 1) ^ 2 * (C.sites.card : ℝ) ^ (2 / (n : ℝ)) := by
    refine (Real.rpow_le_rpow (Nat.cast_nonneg M) (Nat.cast_le.mpr hu.le)
      (by positivity : 0 ≤ 2 / (n : ℝ))).trans ?_
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one,
      Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast_mul (by positivity),
      show (n : ℝ) * (2 / (n : ℝ)) = 2 by field_simp, Real.rpow_two]
  unfold scaledOptimal nsm
  refine (mul_le_mul_of_nonneg_left hD (Real.rpow_nonneg (Nat.cast_nonneg _) _)).trans ?_
  refine (mul_le_mul_of_nonneg_right hscale
    (div_nonneg (mse_nonneg C) (sq_nonneg _))).trans_eq ?_
  field_simp

/-- The uniform-cube case of (1). In particular there is no hypothesis
asserting existence of a limit and no assumption on a limiting cell shape. -/
theorem tendsto_scaledOptimal (hn : 0 < n) : IsQuantizationConstant n (G n) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    filter_upwards [eventually_gt_atTop 0] with M hM
    exact ha.trans_le (G_le_scaledOptimal n hM)
  · intro b hb
    obtain ⟨C, hC⟩ : ∃ C : Codebook n, nsm C < b := exists_lt_of_ciInf_lt hb
    have ht : Tendsto (fun k : ℕ => (1 + 1 / (k : ℝ)) ^ 2 * nsm C) atTop (𝓝 (nsm C)) := by
      simpa using (((tendsto_const_nhds (x := (1 : ℝ))).add
        tendsto_one_div_atTop_nhds_zero_nat).pow 2).mul_const (nsm C)
    obtain ⟨K, hK⟩ := eventually_atTop.1
      ((ht.eventually (gt_mem_nhds hC)).and (eventually_gt_atTop 0))
    filter_upwards [eventually_ge_atTop (K ^ n * C.sites.card)] with M hM
    obtain ⟨k, hk, hl, hu⟩ := exists_grid hn (Finset.card_pos.mpr C.nonempty) hM
    exact (scaledOptimal_le_grid hn C (hK k hk).2 hl hu).trans_lt (hK k hk).1

theorem isQuantizationConstant_iff (hn : 0 < n) (g : ℝ) :
    IsQuantizationConstant n g ↔ g = G n := by
  exact ⟨fun h => tendsto_nhds_unique h (tendsto_scaledOptimal hn),
    fun e => e.symm ▸ tendsto_scaledOptimal hn⟩

/-! ## Exactly M distinct outputs give the same optimum -/

/-- Adding sites cannot increase the error. -/
theorem mse_antitone {C D : Codebook n} (h : C.sites ⊆ D.sites) :
    mse D ≤ mse C := by
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
  apply integral_mono (integrable_error D) (integrable_error C)
  exact fun x => Finset.le_inf' _ _ fun _ hy => error_le D x (h hy)

/-- Allowing at most M sites gives precisely the infimum for M distinct
reconstruction points. Additional sites need not carry positive probability. -/
theorem optimalMSE_eq_exact (hn : 0 < n) {M : ℕ} (hM : 0 < M) :
    optimalMSE n M = ⨅ D : {D : Codebook n // D.sites.card = M}, mse D.val := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have : Nonempty {D : Codebook n // D.sites.card = M} := by
    obtain ⟨s, hs⟩ := Infinite.exists_subset_card_eq (Point n) M
    exact ⟨⟨⟨s, Finset.card_pos.mp (hs.symm ▸ hM)⟩, hs⟩⟩
  have : Nonempty {C : Codebook n // C.sites.card ≤ M} := budget_nonempty n hM
  refine le_antisymm (le_ciInf fun D => optimalMSE_le D.val D.property.le) ?_
  apply le_ciInf
  intro C
  obtain ⟨s, hs, hc⟩ := Infinite.exists_superset_card_eq C.val.sites M C.property
  let D : Codebook n := ⟨s, C.val.nonempty.mono hs⟩
  exact ciInf_le_of_le
    (f := fun A : {A : Codebook n // A.sites.card = M} => mse A.val)
    ⟨0, by rintro _ ⟨A, rfl⟩; exact mse_nonneg A.val⟩ ⟨D, hc⟩ (mse_antitone hs)

/-- The equivalent statement expressed entirely using the large-M limit. -/
theorem conjecture_iff_limit :
    Conjecture ↔ ∀ n : ℕ, 0 < n →
      ∃ g : ℝ, IsQuantizationConstant n g ∧ lowerBound n ≤ g := by
  constructor
  · exact fun h n hn => ⟨G n, tendsto_scaledOptimal hn, h n hn⟩
  · intro h n hn
    obtain ⟨g, hg, hb⟩ := h n hn
    exact hb.trans_eq ((isQuantizationConstant_iff hn g).mp hg)

/-! ## Validity of the recursive integrals used at x = n -/

/-- The interval needed to evaluate fₙ₊₁ at n+1 and in later integrals. -/
private def Regular (n : ℕ) : Prop :=
  ContinuousOn (schlafli (n + 1)) (Set.Icc (n : ℝ) (n + 1 : ℝ)) ∧
  ∀ x ∈ Set.Ioc (n : ℝ) (n + 1 : ℝ), 0 < schlafli (n + 1) x

private theorem regular_step (k : ℕ) (ih : Regular k) : Regular (k + 2) := by
  let a := (k : ℝ) + 2
  let F (t : ℝ) := schlafli (k + 1) (t - 2) / (t * Real.sqrt (t ^ 2 - 1))
  have ha : 2 ≤ a := by unfold a; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hd (t : ℝ) (ht : a ≤ t) : 0 < t * Real.sqrt (t ^ 2 - 1) := by
    exact mul_pos (by linarith) (Real.sqrt_pos.mpr (by nlinarith))
  have hc : ContinuousOn F (Set.Icc a (a + 1)) := by
    refine (ih.1.comp (continuous_id.sub continuous_const).continuousOn ?_).div
      (continuous_id.mul ((continuous_id.pow 2).sub continuous_const).sqrt).continuousOn
      (fun t ht => (hd t ht.1).ne')
    intro t ht
    change (k : ℝ) ≤ t - 2 ∧ t - 2 ≤ (k : ℝ) + 1
    unfold a at ht
    constructor <;> linarith [ht.1, ht.2]
  have hp (t : ℝ) (ht : t ∈ Set.Ioc a (a + 1)) : 0 < F t := by
    apply div_pos _ (hd t ht.1.le)
    apply ih.2
    unfold a at ht
    constructor <;> linarith [ht.1, ht.2]
  unfold Regular
  rw [Nat.cast_add, Nat.cast_ofNat]
  change ContinuousOn (fun x => (∫ t in a..x, F t) / π) (Set.Icc a (a + 1)) ∧
    ∀ x ∈ Set.Ioc a (a + 1), 0 < (∫ t in a..x, F t) / π
  constructor
  · have hi : IntegrableOn F (Set.uIcc a (a + 1)) volume := by
      rw [Set.uIcc_of_le (by linarith : a ≤ a + 1)]
      exact hc.integrableOn_Icc
    have hc' := intervalIntegral.continuousOn_primitive_interval hi
    rw [Set.uIcc_of_le (by linarith : a ≤ a + 1)] at hc'
    exact hc'.div_const _
  · intro x hx
    apply div_pos _ Real.pi_pos
    exact intervalIntegral.integral_pos hx.1 (hc.mono (Set.Icc_subset_Icc le_rfl hx.2))
      (fun t ht => (hp t ⟨ht.1, ht.2.trans hx.2⟩).le) ⟨x, ⟨hx.1.le, le_rfl⟩, hp x hx⟩

private theorem regular : ∀ k : ℕ, Regular k
  | 0 => by
    simp only [Regular, schlafli]
    exact ⟨continuousOn_const, fun _ _ => zero_lt_one⟩
  | 1 => by
    norm_num only [Regular, Nat.cast_one, schlafli]
    constructor
    · have hdiv : ContinuousOn (fun x : ℝ => 1 / x) (Set.Icc (1 : ℝ) 2) := by
        refine continuousOn_const.div continuousOn_id ?_
        exact fun x hx => (zero_lt_one.trans_le hx.1).ne'
      exact (Real.continuous_arccos.comp_continuousOn hdiv).div_const _
    · intro x hx
      exact div_pos (Real.arccos_pos.mpr ((div_lt_one (zero_lt_one.trans hx.1)).mpr hx.1))
        Real.pi_pos
  | k + 2 => regular_step k (regular k)

/-- In every positive dimension the Schläfli factor in (4) is strictly positive. -/
theorem schlafli_diag_pos (hn : 0 < n) : 0 < schlafli n n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [Nat.cast_succ]
  exact (regular k).2 _ ⟨by linarith, le_rfl⟩

theorem H_succ (m : ℕ) : H (m + 1) = H m + 1 / ((m : ℝ) + 1) :=
  Finset.sum_range_succ _ _

private theorem numerator_step (m : ℕ) :
    (m : ℝ) + 3 - 2 * H (m + 2) < ((m + 1 : ℕ) : ℝ) + 3 - 2 * H ((m + 1) + 2) := by
  have ha : 2 * (1 / ((m : ℝ) + 2 + 1)) < 1 := by
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) m]
  rw [show (m + 1) + 2 = (m + 2) + 1 by omega, H_succ (m + 2)]
  push_cast
  linarith

theorem lowerBound_pos (hn : 0 < n) : 0 < lowerBound n := by
  have hbase (m : ℕ) : 0 ≤ (m : ℝ) + 3 - 2 * H (m + 2) := by
    induction m with
    | zero => norm_num [H, Finset.sum_range_succ]
    | succ m ih => exact ih.trans (numerator_step m).le
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hnum := (hbase k).trans_lt (numerator_step k)
  have hf := schlafli_diag_pos hn
  have hfact := Nat.factorial_pos (k + 1)
  unfold lowerBound
  dsimp only
  positivity

/-! ## Exact evaluations of the proposed constant -/

theorem lowerBound_one : lowerBound 1 = 1 / 12 := by
  norm_num [lowerBound, H, Finset.sum_range_succ, schlafli, Nat.factorial]

theorem schlafli_two : schlafli 2 2 = 1 / 3 := by
  have hp := Real.pi_pos
  simp only [schlafli]
  rw [← Real.cos_pi_div_three, Real.arccos_cos (by positivity) (by linarith)]
  field_simp

theorem lowerBound_two : lowerBound 2 = 5 * Real.sqrt 3 / 108 := by
  have hs : (3 : ℝ) ^ (1 / (2 : ℝ)) = Real.sqrt 3 := (Real.sqrt_eq_rpow _).symm
  norm_num [lowerBound, H, Finset.sum_range_succ, Nat.factorial, schlafli_two,
    hs, Real.rpow_two]
  ring

end ConwaySloane

end

end
