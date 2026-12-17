module

public import P285Data
public import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Interpolation between knots in the angular bound

Paper 28.5, Section 3.2. The correction at a knot uses the larger
adjacent spacing. The pointwise estimate gives the missing-axis test
and, after taking the positive part and integrating, equation (7).
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped Real

namespace ConwaySloane.Paper285

/-- Curvature input on one interval. The derivative need only exist
in the interior, and no second derivative is required. -/
structure KnotRegular (f : ℝ → ℝ) (x y : ℝ) : Prop where
  cont : ContinuousOn f (Icc x y)
  diff : DifferentiableOn ℝ f (Ioo x y)
  lip : ∀ u ∈ Ioo x y, ∀ v ∈ Ioo x y,
    |deriv f u - deriv f v| ≤ (3/5)*|u-v|

/-- Interpolation correction for an adjacent knot spacing. -/
def allowance (δ : ℝ) := 3 * δ^2 / 40

variable {x y a b δ₀ δ₁ : ℝ} {f : ℝ → ℝ}

theorem KnotRegular.neg (hf : KnotRegular f x y) : KnotRegular (-f) x y := by
  refine ⟨hf.cont.neg, hf.diff.neg, fun u hu v hv => ?_⟩
  rw [deriv.neg, deriv.neg, neg_sub_neg, abs_sub_comm (deriv f v)]
  exact hf.lip u hu v hv

private theorem KnotRegular.corrected (hf : KnotRegular f x y) :
    ConvexOn ℝ (Icc x y) (f + fun t => (3/10)*t^2) := by
  let g : ℝ → ℝ := f + fun t => (3/10)*t^2
  have hg (u : ℝ) (hu : u ∈ Ioo x y) :
      HasDerivAt g (deriv f u + (3/5)*u) u := by
    have hu' := hf.diff.differentiableAt (isOpen_Ioo.mem_nhds hu)
    have hq : HasDerivAt (fun t : ℝ => (3/10)*t^2) ((3/5)*u) u := by
      convert (hasDerivAt_pow 2 u).const_mul (3/10 : ℝ) using 1
      norm_num
      ring
    exact hu'.hasDerivAt.add hq
  apply MonotoneOn.convexOn_of_deriv (convex_Icc x y) (hf.cont.add (by fun_prop))
  · rw [interior_Icc]
    exact fun u hu => (hg u hu).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro u hu v hv huv
    change deriv g u ≤ deriv g v
    rw [(hg u hu).deriv, (hg v hv).deriv]
    have h := hf.lip u hu v hv
    rw [abs_of_nonpos (sub_nonpos.mpr huv)] at h
    linarith only [(abs_le.mp h).2]

private theorem KnotRegular.above (hf : KnotRegular f x y) (hxy : x ≤ y)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b = 1) :
    f (a*x + b*y) - (a*f x + b*f y) ≤ allowance (y-x) := by
  have hc := hf.corrected.2 (left_mem_Icc.mpr hxy) (right_mem_Icc.mpr hxy) ha hb hab
  simp only [smul_eq_mul, Pi.add_apply] at hc
  calc
    _ ≤ (3/10) * (a*x^2 + b*y^2 - (a*x + b*y)^2) := by linarith only [hc]
    _ = (3/10) * (a*b) * (y-x)^2 := by rw [show b = 1-a by linarith]; ring
    _ ≤ _ := by
      have ht : a*b ≤ 1/4 := by nlinarith only [sq_nonneg (a-b), congrArg (· ^ 2) hab]
      unfold allowance
      linarith only [mul_le_mul_of_nonneg_right ht (sq_nonneg (y-x))]

/-- Sharp interpolation error for a function with 3/5-Lipschitz derivative. -/
theorem KnotRegular.interpolation (hf : KnotRegular f x y) (hxy : x ≤ y)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b = 1) :
    |f (a*x + b*y) - (a*f x + b*f y)| ≤ 3*(y-x)^2/40 := by
  refine abs_le.mpr ⟨?_, hf.above hxy ha hb hab⟩
  have h := hf.neg.above hxy ha hb hab
  simp only [Pi.neg_apply, allowance] at h
  linarith only [h]

private theorem allowance_mono {δ : ℝ} (hxy : x ≤ y) (hδ : y-x ≤ δ) :
    allowance (y-x) ≤ allowance δ := by
  unfold allowance
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sub_nonneg.mpr hxy) hδ _) (by norm_num))
    (by norm_num)

/-- A spacing chosen separately at each end may be larger than the interval. -/
theorem KnotRegular.chord (hf : KnotRegular f x y) (hxy : x ≤ y)
    (h₀ : y-x ≤ δ₀) (h₁ : y-x ≤ δ₁) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b = 1) :
    a*f x + b*f y - f (a*x + b*y) ≤ a*allowance δ₀ + b*allowance δ₁ := by
  calc
    _ ≤ allowance (y-x) := by
      have h := (abs_le.mp (hf.interpolation hxy ha hb hab)).1
      unfold allowance
      linarith only [h]
    _ = a*allowance (y-x) + b*allowance (y-x) := by rw [← add_mul, hab, one_mul]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (allowance_mono hxy h₀) ha)
      (mul_le_mul_of_nonneg_left (allowance_mono hxy h₁) hb)

/-- Interpolation commutes with the upper estimate after taking positive parts. -/
theorem KnotRegular.positive_part (hf : KnotRegular f x y) (hxy : x ≤ y)
    (h₀ : y-x ≤ δ₀) (h₁ : y-x ≤ δ₁) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b = 1)
    (p q r : ℝ) :
    max (a*p + b*q + r - f (a*x + b*y)) 0 ≤
      a*max (p + allowance δ₀ + r - f x) 0 +
      b*max (q + allowance δ₁ + r - f y) 0 := by
  apply max_le
  · have h := hf.chord hxy h₀ h₁ ha hb hab
    refine le_trans ?_ (add_le_add
      (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hb))
    linarith only [h, congrArg (· * r) hab]
  · exact add_nonneg (mul_nonneg ha (le_max_right _ _)) (mul_nonneg hb (le_max_right _ _))

/-- A target linear in distance between these two knots. -/
def OnChord (w : ℝ → ℝ) (x y : ℝ) : Prop :=
  ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a+b = 1 → w (a*x + b*y) = a*w x + b*w y

theorem onChord_affine (x y m c : ℝ) : OnChord (fun z => m*z + c) x y := by
  intro a b _ _ hab
  linarith only [congrArg (· * c) hab]

/-- Each of the two targets in Section 3.2 differs from q by a fixed fee. -/
theorem OnChord.add_const {w : ℝ → ℝ} (hw : OnChord w x y) (c : ℝ) :
    OnChord (fun z => w z + c) x y := by
  intro a b ha hb hab
  simp only [hw a b ha hb hab]
  linarith only [congrArg (· * c) hab]

/-- The same correction works in the missing-axis test with a factor η ≤ 1. -/
theorem KnotRegular.missing_axis (hf : KnotRegular f x y)
    (h₀ : y-x ≤ δ₀) (h₁ : y-x ≤ δ₁) {η : ℝ} (hη : η ∈ Icc (0:ℝ) 1)
    {q : ℝ → ℝ} (hq : OnChord q x y)
    (hx : q x + allowance δ₀ ≤ η*f x) (hy : q y + allowance δ₁ ≤ η*f y)
    {d : ℝ} (hd : d ∈ Icc x y) : q d ≤ η*f d := by
  have hxy := hd.1.trans hd.2
  rw [← segment_eq_Icc hxy] at hd
  obtain ⟨a,b,ha,hb,hab,rfl⟩ := hd
  simp only [smul_eq_mul, hq a b ha hb hab]
  have hc := hf.chord hxy h₀ h₁ ha hb hab
  have hpos : 0 ≤ a*allowance δ₀ + b*allowance δ₁ := by unfold allowance; positivity
  have ht := (mul_le_mul_of_nonneg_left hc hη.1).trans
    (mul_le_of_le_one_left hpos hη.2)
  linarith only [ht, mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb]

/-- Cosine at the endpoint of a side on the indicated bearing. -/
def sideCos (s θ : ℝ) : ℝ :=
  s * Real.cos θ / Real.sqrt (1 - s^2 * Real.sin θ ^ 2)

private theorem sideCos_denom_pos {s : ℝ} (hs : s ∈ Ico (0:ℝ) 1) (θ : ℝ) :
    0 < Real.sqrt (1 - s^2 * Real.sin θ ^ 2) := by
  have h : s^2 < 1 := by nlinarith only [hs.1, hs.2]
  exact Real.sqrt_pos.mpr (sub_pos.mpr ((mul_le_of_le_one_right
    (sq_nonneg _) (Real.sin_sq_le_one θ)).trans_lt h))

theorem sideCos_mem {s θ : ℝ} (hs : s ∈ Ico (0:ℝ) 1) (hθ : θ ∈ Icc (0:ℝ) (π/2)) :
    sideCos s θ ∈ Icc (0:ℝ) 1 := by
  have hc : 0 ≤ Real.cos θ :=
    Real.cos_nonneg_of_mem_Icc ⟨(neg_nonpos.mpr (by positivity)).trans hθ.1, hθ.2⟩
  refine ⟨div_nonneg (mul_nonneg hs.1 hc) (sideCos_denom_pos hs θ).le, ?_⟩
  rw [sideCos, div_le_iff₀ (sideCos_denom_pos hs θ), one_mul]
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow]
  nlinarith only [pow_le_one₀ (n := 2) hs.1 hs.2.le,
    congrArg (s^2 * ·) (Real.sin_sq_add_cos_sq θ)]

theorem continuous_sideCos {s : ℝ} (hs : s ∈ Ico (0:ℝ) 1) :
    Continuous (sideCos s) :=
  (continuous_const.mul Real.continuous_cos).div
    (continuous_const.sub (continuous_const.mul (Real.continuous_sin.pow 2))).sqrt
    (fun θ => (sideCos_denom_pos hs θ).ne')

/-- Positive part in equation (7). -/
def sideDeficit (D : ℝ → ℝ → ℝ) (γ s d w θ : ℝ) : ℝ :=
  max (w + (-γ + γ*sideCos s θ) - D d (sideCos s θ)) 0

/-- Equation (7) for a single distance and target, uniformly in orientation. -/
def SideBound (D : ℝ → ℝ → ℝ) (γ j d w : ℝ) : Prop :=
  ∀ s ∈ Ico (0:ℝ) 1, (∫ θ in (0:ℝ)..π/2, sideDeficit D γ s d w θ) ≤ 2*π*j

private theorem side_integrable {D : ℝ → ℝ → ℝ} {d s : ℝ}
    (hD : ContinuousOn (D d) (Icc 0 1)) (hs : s ∈ Ico (0:ℝ) 1) (γ w : ℝ) :
    IntervalIntegrable (sideDeficit D γ s d w) volume 0 (π/2) := by
  have hc := continuous_sideCos hs
  have hu : ContinuousOn (fun θ => D d (sideCos s θ)) (Icc 0 (π/2)) :=
    hD.comp hc.continuousOn (fun _ hθ => sideCos_mem hs hθ)
  apply ContinuousOn.intervalIntegrable_of_Icc (by positivity)
  have ht : Continuous (fun θ => w + (-γ + γ*sideCos s θ)) :=
    continuous_const.add (continuous_const.add (continuous_const.mul hc))
  exact (ht.continuousOn.sub hu).sup continuousOn_const

/-- If the corrected endpoint tests pass for every orientation, (7) holds
with the uncorrected target everywhere between the two knots. -/
theorem interpolate_side_bound {D : ℝ → ℝ → ℝ} {w : ℝ → ℝ} {γ j : ℝ}
    (hD : ∀ c ∈ Icc (0:ℝ) 1, KnotRegular (fun d => D d c) x y)
    (hc : ∀ d ∈ Icc x y, ContinuousOn (D d) (Icc 0 1))
    (hw : OnChord w x y) (h₀ : y-x ≤ δ₀) (h₁ : y-x ≤ δ₁)
    (hx : SideBound D γ j x (w x + allowance δ₀))
    (hy : SideBound D γ j y (w y + allowance δ₁))
    {d : ℝ} (hd : d ∈ Icc x y) : SideBound D γ j d (w d) := by
  intro s hs
  have hxy := hd.1.trans hd.2
  have hx' := side_integrable (hc x (left_mem_Icc.mpr hxy)) hs γ (w x + allowance δ₀)
  have hy' := side_integrable (hc y (right_mem_Icc.mpr hxy)) hs γ (w y + allowance δ₁)
  have hd' := side_integrable (hc d hd) hs γ (w d)
  rw [← segment_eq_Icc hxy] at hd
  obtain ⟨a,b,ha,hb,hab,rfl⟩ := hd
  refine (intervalIntegral.integral_mono_on (by positivity) hd'
    ((hx'.const_mul a).add (hy'.const_mul b)) ?_).trans ?_
  · intro θ hθ
    simp only [smul_eq_mul, hw a b ha hb hab]
    exact (hD _ (sideCos_mem hs hθ)).positive_part hxy h₀ h₁ ha hb hab
      (w x) (w y) (-γ + γ*sideCos s θ)
  · rw [intervalIntegral.integral_add (hx'.const_mul a) (hy'.const_mul b),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    refine (add_le_add (mul_le_mul_of_nonneg_left (hx s hs) ha)
      (mul_le_mul_of_nonneg_left (hy s hs) hb)).trans_eq ?_
    rw [← add_mul, hab, one_mul]

end ConwaySloane.Paper285
end
end
