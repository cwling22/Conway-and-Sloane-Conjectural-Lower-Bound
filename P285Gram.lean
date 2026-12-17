module

public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.QuadraticForm.Dual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Euclidean packing estimates for Section 2.3

For the cubic packing polynomial we use coordinate moments. The sums of
the first and third powers of the Gram entries are nonnegative, and the
second moment on the unit sphere is at least the squared count divided
by three. These bounds suffice without a spherical harmonic expansion.
-/

@[expose] public section
noncomputable section

open Finset
namespace ConwaySloane.Paper285

local notation "ℰ" => EuclideanSpace ℝ (Fin 3)

variable {ι : Type*} [Fintype ι]

/-- After omitting one vector, all the other vectors lie in the open
halfspace opposite it. Serre's lemma then gives linear independence. -/
theorem card_le_four_of_obtuse (x : ι → ℰ)
    (ho : ∀ i j, i ≠ j → inner ℝ (x i) (x j) < 0) : Fintype.card ι ≤ 4 := by
  classical
  rcases isEmpty_or_nonempty ι with he | hn
  · simp
  obtain ⟨i⟩ := hn
  let J := univ.erase i
  have hlin : LinearIndependent ℝ (fun j : ↥J => x j) := by
    refine LinearMap.BilinForm.linearIndependent_of_pairwise_le_zero (innerₗ ℰ)
      (fun _ hx => real_inner_self_pos.mpr hx) (-(innerₗ ℰ (x i))) _ ?_ ?_
    · intro j
      exact neg_pos.mpr (ho i j (mem_erase.mp j.property).1.symm)
    · intro j k hjk
      exact (ho _ _ (fun h => hjk (Subtype.ext h))).le
  have hcard := hlin.fintype_card_le_finrank
  simp [J] at hcard
  omega

private def moment (x : ι → ℰ) (w : ι → ℝ) (n : ℕ) : ℝ :=
  ∑ i, ∑ j, w i * w j * inner ℝ (x i) (x j) ^ n

private theorem moment_zero (x : ι → ℰ) (w : ι → ℝ) :
    moment x w 0 = (∑ i, w i) ^ 2 := by
  simp only [moment, pow_zero, mul_one, ← mul_sum, ← sum_mul, sq]

private theorem moment_succ (x : ι → ℰ) (w : ι → ℝ) (n : ℕ) :
    moment x w (n + 1) = ∑ a, moment x (fun i => w i * x i a) n := by
  unfold moment
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [pow_succ, ← mul_assoc, show inner ℝ (x i) (x j) = ∑ a, x i a * x j a by
    simp only [PiLp.inner_apply, Real.inner_apply], mul_sum]
  refine sum_congr rfl fun a _ => ?_
  ring

private theorem moment_nonneg (x : ι → ℰ) (w : ι → ℝ) (n : ℕ) : 0 ≤ moment x w n := by
  induction n generalizing w with
  | zero => rw [moment_zero]; exact sq_nonneg _
  | succ n ih =>
    rw [moment_succ]
    exact sum_nonneg fun _ _ => ih _

theorem gram_power_sum_nonneg (x : ι → ℰ) (n : ℕ) :
    0 ≤ ∑ i, ∑ j, inner ℝ (x i) (x j) ^ n := by
  simpa only [moment, one_mul] using moment_nonneg x (fun _ => 1) n

theorem gram_square_sum_lower (x : ι → ℰ) (hx : ∀ i, ‖x i‖ = 1) :
    (Fintype.card ι : ℝ) ^ 2 / 3 ≤ ∑ i, ∑ j, inner ℝ (x i) (x j) ^ 2 := by
  let D (a : Fin 3) := ∑ i, x i a * x i a
  have ht : ∑ a, D a = (Fintype.card ι : ℝ) := by
    unfold D
    rw [sum_comm]
    have hi (i : ι) : ∑ a, x i a * x i a = 1 := by
      simpa only [PiLp.inner_apply, Real.inner_apply, hx, one_pow] using
        real_inner_self_eq_norm_sq (x i)
    simp [hi]
  have hc := sum_mul_sq_le_sq_mul_sq univ D (fun _ => (1 : ℝ))
  simp only [one_pow, mul_one, ht, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_ofNat] at hc
  refine ((div_le_iff₀ (by norm_num : (0 : ℝ) < 3)).mpr hc).trans ?_
  have hm : (∑ i, ∑ j, inner ℝ (x i) (x j) ^ 2) = moment x (fun _ => 1) 2 := by
    simp only [moment, one_mul]
  rw [hm, moment_succ]
  refine sum_le_sum fun a _ => ?_
  rw [moment_succ]
  simp only [moment_zero, one_mul]
  exact single_le_sum (f := fun b => (∑ i, x i a * x i b) ^ 2)
    (fun _ _ => sq_nonneg _) (mem_univ a)

/-- Cubic polynomial test on the sphere. Its linear coefficient is
positive for the constants of Section 2.3 even before converting the
cubic to the Legendre basis. -/
theorem sphere_card_le_six (x : ι → ℰ) (hx : ∀ i, ‖x i‖ = 1) {c z : ℝ}
    (hpair : ∀ i j, i ≠ j → inner ℝ (x i) (x j) ≤ c)
    (h₁ : 0 ≤ z ^ 2 - 2 * z * c) (h₂ : 0 ≤ 2 * z - c)
    (h₀ : 0 ≤ (2 * z - c) / 3 - c * z ^ 2)
    (h₇ : (1 - c) * (1 + z) ^ 2 < 7 * ((2 * z - c) / 3 - c * z ^ 2)) :
    Fintype.card ι ≤ 6 := by
  classical
  let n : ℝ := Fintype.card ι
  let P (s : ℝ) := (s - c) * (s + z) ^ 2
  have hup : (∑ i, ∑ j, P (inner ℝ (x i) (x j))) ≤ n * P 1 := by
    have hu (i : ι) : (∑ j, P (inner ℝ (x i) (x j))) ≤ P 1 := by
      rw [← sum_erase_add _ _ (mem_univ i), real_inner_self_eq_norm_sq, hx, one_pow]
      exact add_le_of_nonpos_left (sum_nonpos fun j hj =>
        mul_nonpos_of_nonpos_of_nonneg
          (sub_nonpos.mpr (hpair i j (mem_erase.mp hj).1.symm)) (sq_nonneg _))
    simpa only [n, sum_const, card_univ, nsmul_eq_mul] using sum_le_sum (s := univ) (fun i _ => hu i)
  have he (s : ℝ) : P s = s ^ 3 + (2 * z - c) * s ^ 2 + (z ^ 2 - 2 * z * c) * s -
      c * z ^ 2 := by unfold P; ring
  have hlo : n ^ 2 * ((2 * z - c) / 3 - c * z ^ 2) ≤ ∑ i, ∑ j, P (inner ℝ (x i) (x j)) := by
    have hm := gram_power_sum_nonneg x 1
    simp only [pow_one] at hm
    have hlin := mul_nonneg h₁ hm
    have hquad := mul_le_mul_of_nonneg_left (gram_square_sum_lower x hx) h₂
    simp only [he, sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_const, card_univ,
      nsmul_eq_mul, n]
    linarith only [gram_power_sum_nonneg x 3, hlin, hquad]
  by_contra! h
  have hn : (7 : ℝ) ≤ n := by
    unfold n
    exact_mod_cast (show 7 ≤ Fintype.card ι by omega)
  have hn' : 0 < n := by linarith
  have hl := (mul_le_mul_of_nonneg_right hn h₀)
  exact (mul_lt_mul_of_pos_left (h₇.trans_le hl) hn').not_ge
    (by unfold P at hup; nlinarith only [hlo.trans hup])

end ConwaySloane.Paper285
end
end
