module

public import ThreeFirst
import Mathlib.Tactic.GCongr

/-!
# Scalar endpoint checks in dimension three

The estimates from Section 5 use the radial endpoints a = 4/3 and b = 3/2.
Squaring checks the radical enclosures. Substitution then gives entirely
rational comparisons, including the inverse power in the potential at b.
-/

@[expose] public section

noncomputable section

namespace ConwaySloane.Three

private theorem sqrt_a :
    1.15470 ≤ Real.sqrt (4/3) ∧ Real.sqrt (4/3) ≤ 1.15471 :=
  ⟨(Real.lt_sqrt_of_sq_lt (by norm_num)).le, ((Real.sqrt_lt' (by norm_num)).mpr (by norm_num)).le⟩

private theorem sqrt_b :
    1.22474 ≤ Real.sqrt (3/2) ∧ Real.sqrt (3/2) ≤ 1.22475 :=
  ⟨(Real.lt_sqrt_of_sq_lt (by norm_num)).le, ((Real.sqrt_lt' (by norm_num)).mpr (by norm_num)).le⟩

variable {F : ℝ}

theorem dp1_a_lower (hF : 0.7789 < F) : 0.024 ≤ dp1 F (4/3) := by
  obtain ⟨hl, hu⟩ := sqrt_a
  dsimp only [dp1]
  calc
    _ ≤ (3 : ℝ) * 0.7789 / (2 * (43/36)) / 2 -
        (1 + 2 * 1.15471) / (1.15470 ^ 3 * (1 + 1.15470) ^ 2) := by norm_num
    _ ≤ _ := by gcongr

theorem dp1_b_upper (hF : F < 0.7811) : dp1 F (3/2) ≤ 0.113 := by
  obtain ⟨hl, hu⟩ := sqrt_b
  dsimp only [dp1]
  calc
    _ ≤ (3 : ℝ) * 0.7811 / (2 * (43/36)) / 2 -
        (1 + 2 * 1.22474) / (1.22475 ^ 3 * (1 + 1.22475) ^ 2) := by gcongr
    _ ≤ _ := by norm_num

theorem dp1_b_lower (hF : 0.7789 < F) : 0.108 ≤ dp1 F (3/2) := by
  obtain ⟨hl, hu⟩ := sqrt_b
  dsimp only [dp1]
  calc
    _ ≤ (3 : ℝ) * 0.7789 / (2 * (43/36)) / 2 -
        (1 + 2 * 1.22475) / (1.22474 ^ 3 * (1 + 1.22474) ^ 2) := by norm_num
    _ ≤ _ := by gcongr

theorem dh1_a_upper : dh1 (4/3) ≤ 0.38 := by
  obtain ⟨hl, hu⟩ := sqrt_a
  dsimp only [dh1]
  calc
    _ ≤ ((1.15471 : ℝ) ^ 2 + 3 * 1.15471 + 1) / (1.15470 ^ 3 * (1 + 1.15470) ^ 3) := by gcongr
    _ ≤ _ := by norm_num

theorem dh1_b_lower : 0.30 ≤ dh1 (3/2) := by
  obtain ⟨hl, hu⟩ := sqrt_b
  dsimp only [dh1]
  calc
    _ ≤ ((1.22474 : ℝ) ^ 2 + 3 * 1.22474 + 1) / (1.22475 ^ 3 * (1 + 1.22475) ^ 3) := by norm_num
    _ ≤ _ := by gcongr

theorem ddp1_a_upper : ddp1 (4/3) ≤ 0.59 := by
  obtain ⟨hl, hu⟩ := sqrt_a
  dsimp only [ddp1]
  calc
    _ ≤ ((3 : ℝ) + 9 * 1.15471 + 8 * 1.15471 ^ 2) /
        (2 * 1.15470 ^ 5 * (1 + 1.15470) ^ 3) := by gcongr
    _ ≤ _ := by norm_num

/-- Combine both occurrences of F before applying the radical bounds. -/
theorem p1_b_bounds (hF : 0.7789 < F ∧ F < 0.7811) :
    0.007 < p1 F (3/2) ∧ p1 F (3/2) < 0.011 := by
  obtain ⟨hl, hu⟩ := sqrt_b
  obtain ⟨hfl, hfu⟩ := hF
  rw [show p1 F (3/2) = 2 / (Real.sqrt (3/2) * (1 + Real.sqrt (3/2))) - 40 * F / 43 by
    dsimp only [p1]; ring]
  constructor
  · calc
      _ < (2 : ℝ) / (1.22475 * (1 + 1.22475)) - 40 * 0.7811 / 43 := by norm_num
      _ ≤ _ := by gcongr
  · calc
      _ ≤ (2 : ℝ) / (1.22474 * (1 + 1.22474)) - 40 * 0.7789 / 43 := by gcongr
      _ < _ := by norm_num

theorem neg_h1_b_bounds (hF : 0.7789 < F ∧ F < 0.7811) :
    0.040 < -h1 F (3/2) ∧ -h1 F (3/2) < 0.045 := by
  obtain ⟨hl, hu⟩ := sqrt_b
  obtain ⟨hfl, hfu⟩ := hF
  dsimp only [h1]
  rw [neg_sub]
  constructor
  · calc
      _ < ((1.22474 : ℝ) + 2) / (1.22475 * (1 + 1.22475) ^ 2) -
          3 * 0.7811 / (2 * (43/36)) / 2 := by norm_num
      _ ≤ _ := by gcongr
  · calc
      _ ≤ ((1.22475 : ℝ) + 2) / (1.22474 * (1 + 1.22474) ^ 2) -
          3 * 0.7789 / (2 * (43/36)) / 2 := by gcongr
      _ < _ := by norm_num

theorem phi_b_lower (hF : F < 0.7811) : 0.06 < phi F (3/2) := by
  obtain ⟨_, hu⟩ := sqrt_b
  have he : (3/2 : ℝ) ^ (-(3/2 : ℝ)) = 1 / Real.sqrt (3/2) ^ 3 := by
    rw [Real.rpow_neg (by norm_num), one_div, Real.sqrt_eq_rpow,
      ← Real.rpow_mul_natCast (by norm_num)]
    norm_num
  rw [show phi F (3/2) = 1 / Real.sqrt (3/2) ^ 3 - 53 * F / 86 by
    rw [phi, he]; ring]
  calc
    _ < (1 : ℝ) / 1.22475 ^ 3 - 53 * 0.7811 / 86 := by norm_num
    _ ≤ _ := by gcongr

end ConwaySloane.Three

end

end
