module

public import P285Data
public import P285Gram

/-!
# Short-ball occupancies and pair charges in Section 2.3

The vectors are displacements from the query point, with one index for
each retained site in the ball. Pair sums count ordered pairs, so the
unordered charge is half the sum. All four band endpoints are included.
-/

@[expose] public section
noncomputable section

open Finset
open scoped Classical
namespace ConwaySloane.Paper285

local notation "ℰ" => EuclideanSpace ℝ (Fin 3)
variable {ι : Type*} [Fintype ι]

/-- Sum over ordered pairs of distinct indices. -/
def pairTotal (x : ι → ℰ) (f : ℝ → ℝ) : ℝ :=
  ∑ i, ∑ j ∈ univ.erase i, f (dist (x i) (x j))

theorem pairTotal_affine (x : ι → ℰ) (a b : ℝ) :
    pairTotal x (fun d => a + b * d ^ 2) =
      Fintype.card ι * ((Fintype.card ι : ℝ) - 1) * a +
        b * ∑ i, ∑ j, dist (x i) (x j) ^ 2 := by
  have he (i : ι) :
      ∑ j ∈ univ.erase i, (a + b * dist (x i) (x j) ^ 2) =
        ((Fintype.card ι : ℝ) - 1) * a + b * ∑ j, dist (x i) (x j) ^ 2 := by
    rw [sum_erase_eq_sub (mem_univ i), dist_self, sum_add_distrib, ← mul_sum,
      sum_const, card_univ, nsmul_eq_mul]
    ring
  simp only [pairTotal, he, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum]
  ring

/-- Twice the centered squared-distance bound, counting ordered pairs. -/
theorem centered_dist_sq (x : ι → ℰ) {r : ℝ} (hx : ∀ i, ‖x i‖ ≤ r) :
    (∑ i, ∑ j, dist (x i) (x j) ^ 2) ≤ 2 * (Fintype.card ι : ℝ) ^ 2 * r ^ 2 := by
  have he : (∑ i, ∑ j, dist (x i) (x j) ^ 2) =
      2 * Fintype.card ι * ∑ i, ‖x i‖ ^ 2 - 2 * ∑ i, ∑ j, inner ℝ (x i) (x j) := by
    simp only [dist_eq_norm, norm_sub_sq_real, sum_add_distrib, sum_sub_distrib,
      sum_const, card_univ, nsmul_eq_mul, ← mul_sum]
    ring
  have hn := gram_power_sum_nonneg x 1
  simp only [pow_one] at hn
  have hh : ∑ i, ‖x i‖ ^ 2 ≤ Fintype.card ι * r ^ 2 := by
    simpa only [sum_const, card_univ, nsmul_eq_mul] using
      sum_le_sum (s := univ) (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hx i) 2)
  rw [he]
  linarith only [hn, mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) (Fintype.card ι))]

/-- The lower estimate counts all ordered pairs at least distance h apart. -/
theorem separated_count (x : ι → ℰ) {r : ℝ} (hx : ∀ i, ‖x i‖ ≤ r)
    (hs : ∀ i j, i ≠ j → h ≤ dist (x i) (x j)) :
    Fintype.card ι * ((Fintype.card ι : ℝ) - 1) * h ^ 2 ≤
      2 * (Fintype.card ι : ℝ) ^ 2 * r ^ 2 := by
  have hl : pairTotal x (fun d => h ^ 2 + 0 * d ^ 2) ≤ pairTotal x (fun d => 0 + 1 * d ^ 2) := by
    refine sum_le_sum fun i _ => sum_le_sum fun j hj => ?_
    simp only [zero_mul, add_zero, one_mul, zero_add]
    exact pow_le_pow_left₀ (by norm_num [h]) (hs i j (mem_erase.mp hj).1.symm) 2
  rw [pairTotal_affine, pairTotal_affine] at hl
  simp only [zero_mul, add_zero, mul_zero, one_mul, zero_add] at hl
  exact hl.trans (centered_dist_sq x hx)

theorem packing_one (x : ι → ℰ) {r : ℝ} (hr : r < h / 2) (hx : ∀ i, ‖x i‖ ≤ r)
    (hs : ∀ i j, i ≠ j → h ≤ dist (x i) (x j)) : Fintype.card ι ≤ 1 := by
  refine Fintype.card_le_one_iff_subsingleton.mpr ⟨fun i j => ?_⟩
  by_contra hij
  linarith [hs i j hij, dist_le_norm_add_norm (x i) (x j), hx i, hx j]

private theorem count_small (x : ι → ℰ) {r : ℝ} {K : ℕ} (hx : ∀ i, ‖x i‖ ≤ r)
    (hs : ∀ i j, i ≠ j → h ≤ dist (x i) (x j))
    (hr : h ^ 2 < ((K : ℝ) + 1) * (h ^ 2 - 2 * r ^ 2)) : Fintype.card ι ≤ K := by
  by_contra! hK
  have hn : (K : ℝ) + 1 ≤ Fintype.card ι :=
    by exact_mod_cast (show K + 1 ≤ Fintype.card ι by omega)
  have hc : 0 < (Fintype.card ι : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) K]
  have hp : 0 < h ^ 2 - 2 * r ^ 2 :=
    pos_of_mul_pos_right (lt_of_le_of_lt (sq_nonneg h) hr) (by positivity)
  have hu := hr.trans_le (mul_le_mul_of_nonneg_right hn hp.le)
  linarith only [separated_count x hx hs, mul_lt_mul_of_pos_left hu hc]

theorem packing_two (x : ι → ℰ) (hx : ∀ i, ‖x i‖ ≤ 0.57735 * h)
    (hs : ∀ i j, i ≠ j → h ≤ dist (x i) (x j)) : Fintype.card ι ≤ 2 :=
  count_small x hx hs (by norm_num [h])

theorem packing_three (x : ι → ℰ) (hx : ∀ i, ‖x i‖ ≤ 0.61237 * h)
    (hs : ∀ i j, i ≠ j → h ≤ dist (x i) (x j)) : Fintype.card ι ≤ 3 :=
  count_small x hx hs (by norm_num [h])

theorem packing_four (x : ι → ℰ) (hx : ∀ i, ‖x i‖ ≤ 0.70710 * h)
    (hs : ∀ i j, i ≠ j → h ≤ dist (x i) (x j)) : Fintype.card ι ≤ 4 := by
  refine card_le_four_of_obtuse x fun i j hij => ?_
  have hd := pow_le_pow_left₀ (by norm_num [h] : 0 ≤ h) (hs i j hij) 2
  rw [dist_eq_norm, norm_sub_sq_real] at hd
  have hu (k) := pow_le_pow_left₀ (norm_nonneg _) (hx k) 2
  linarith only [hd, hu i, hu j, show 2 * (0.70710 * h) ^ 2 < h ^ 2 by norm_num [h]]

private theorem two_cosine_bound {a b c : ℝ} (hc : c ≤ 1 / 2)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (ha' : a ≤ A) (hb' : b ≤ A) :
    a ^ 2 + b ^ 2 - 2 * a * b * c ≤ 2 * A ^ 2 * (1 - c) := by
  have ht (x y : ℝ) (hy : 0 ≤ y) (hyx : y ≤ x) (hx : x ≤ A) :
      x ^ 2 + y ^ 2 - 2 * x * y * c ≤ 2 * A ^ 2 * (1 - c) := by
    have hu := mul_nonneg (sub_nonneg.mpr hyx)
      (add_nonneg (mul_nonneg (show 0 ≤ 1 - 2*c by linarith) (hy.trans hyx)) hy)
    have hv := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hy.trans hyx) hx 2)
      (show 0 ≤ 1 - c by linarith)
    linarith only [hu, hv]
  rcases le_total b a with hba | hab
  · exact ht a b hb hba ha'
  · linarith only [ht b a ha hab hb']

/-- Radial projection preserves the angular separation needed for the
last row. A point at the origin is incompatible with a second point. -/
theorem packing_six (x : ι → ℰ) (hx : ∀ i, ‖x i‖ ≤ A)
    (hs : ∀ i j, i ≠ j → h ≤ dist (x i) (x j)) : Fintype.card ι ≤ 6 := by
  by_cases hn : Fintype.card ι ≤ 1
  · omega
  have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp (lt_of_not_ge hn)
  have hp (i : ι) : 0 < ‖x i‖ := by
    obtain ⟨j, hj⟩ := exists_ne i
    linarith only [dist_le_norm_add_norm (x j) (x i), hs j i hj, hx j,
      show A < h by norm_num [A, h]]
  let u (i : ι) := ‖x i‖⁻¹ • x i
  have hu (i : ι) : ‖u i‖ = 1 := by
    rw [show u i = ‖x i‖⁻¹ • x i from rfl, norm_smul, Real.norm_of_nonneg
      (inv_nonneg.mpr (hp i).le), inv_mul_cancel₀ (hp i).ne']
  let c := 1 - h ^ 2 / (2 * A ^ 2)
  have hc : c ≤ 1 / 2 := by norm_num [c, h, A]
  have he : 2 * A ^ 2 * (1 - c) = h ^ 2 := by norm_num [c, h, A]
  have hu' (i j) (hij : i ≠ j) : inner ℝ (u i) (u j) ≤ c := by
    have hd := pow_le_pow_left₀ (by norm_num [h] : 0 ≤ h) (hs i j hij) 2
    rw [dist_eq_norm, norm_sub_sq_real] at hd
    have hh := two_cosine_bound hc (hp i).le (hp j).le (hx i) (hx j)
    rw [he] at hh
    unfold u
    rw [real_inner_smul_left, real_inner_smul_right,
      inv_mul_le_iff₀ (hp i), inv_mul_le_iff₀ (hp j)]
    linarith only [hd, hh]
  exact sphere_card_le_six u hu (z := 0.73) hu' (by norm_num [c, h, A])
    (by norm_num [c, h, A]) (by norm_num [c, h, A]) (by norm_num [c, h, A])

/-- The charge p_{K,z} from Section 2.3. -/
def pairWeight (K : ℕ) (z d : ℝ) : ℝ :=
  if K = 2 then 1 else
    2 * (1 - kappa) / K + kappa * (1 - ((K : ℝ) - 1) / (2 * K) * (4 - d ^ 2 / z ^ 2))

private theorem pairTotal_vanish (x : ι → ℰ) (f : ℝ → ℝ) (hn : Fintype.card ι ≤ 1) :
    pairTotal x f = 0 := by
  have : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.mp hn
  refine sum_eq_zero fun i _ => sum_eq_zero fun j hj => ?_
  exact ((mem_erase.mp hj).1 (Subsingleton.elim _ _)).elim

private theorem pairTotal_two (x : ι → ℰ) (z : ℝ) (hn : Fintype.card ι = 2) :
    pairTotal x (pairWeight 2 z) = 2 := by
  have he : pairWeight 2 z = (fun d => 1 + 0 * d ^ 2) := by
    funext d
    simp [pairWeight]
  rw [he, pairTotal_affine, hn]
  norm_num

/-- A scalar form of the slack estimate, with the factor two from
counting both orientations of each pair. -/
private theorem charge_le_excess {n K z κ : ℝ}
    (hn : 2 ≤ n) (hnK : n ≤ K) (hz : 0 < z) (hk : κ ∈ Set.Icc (0 : ℝ) 1) :
    n * (n - 1) * (2 * (1 - κ) / K + κ * (1 - 2 * (K - 1) / K)) +
      κ * (K - 1) / (2 * K * z ^ 2) * (2 * n ^ 2 * z ^ 2) ≤ 2 * (n - 1) := by
  have hK : 0 < K := by linarith
  have hc : 2 * n * (n - 1) ≤ 2 * K * (n - 1) := by
    linarith only [mul_nonneg (sub_nonneg.mpr hnK) (show 0 ≤ n - 1 by linarith)]
  have hb : n * (n + K - 2) ≤ 2 * K * (n - 1) := by
    linarith only [mul_nonneg (sub_nonneg.mpr hn) (sub_nonneg.mpr hnK)]
  have hw := add_le_add (mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr hk.2))
    (mul_le_mul_of_nonneg_left hb hk.1)
  have he : n * (n - 1) * (2 * (1 - κ) / K + κ * (1 - 2 * (K - 1) / K)) +
      κ * (K - 1) / (2 * K * z ^ 2) * (2 * n ^ 2 * z ^ 2) =
      ((1 - κ) * (2 * n * (n - 1)) + κ * (n * (n + K - 2))) / K := by
    field_simp
    ring
  rw [he, div_le_iff₀ hK]
  linarith only [hw]

/-- At each query, half the ordered sum of the pair weights is at most
the excess count. The weights may be negative. -/
theorem pair_weight_bound (x : ι → ℰ) {K : ℕ} {z : ℝ} (hK : 2 ≤ K) (hz : 0 < z)
    (hx : ∀ i, ‖x i‖ ≤ z) (hnK : Fintype.card ι ≤ K) :
    pairTotal x (pairWeight K z) / 2 ≤ max ((Fintype.card ι : ℝ) - 1) 0 := by
  by_cases hn : Fintype.card ι ≤ 1
  · rw [pairTotal_vanish x _ hn, zero_div]
    exact le_max_right _ _
  have hn' : 2 ≤ (Fintype.card ι : ℝ) := by
    exact_mod_cast (show 2 ≤ Fintype.card ι by omega)
  rw [max_eq_left (by linarith)]
  by_cases h2 : K = 2
  · have hc : Fintype.card ι = 2 := by omega
    rw [h2, pairTotal_two x z hc, hc]
    norm_num
  have hk : kappa ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> norm_num [kappa]
  have hk' : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hb : 0 ≤ kappa * ((K : ℝ) - 1) / (2 * K * z ^ 2) :=
    div_nonneg (mul_nonneg hk.1 (by linarith)) (by positivity)
  have he : pairWeight K z = fun d =>
      (2 * (1 - kappa) / K + kappa * (1 - 2 * (K - 1 : ℝ) / K)) +
      kappa * ((K : ℝ) - 1) / (2 * K * z ^ 2) * d ^ 2 := by
    funext d
    rw [pairWeight, ite_eq_right h2]
    have hpos : (0 : ℝ) < K := by linarith
    field_simp
    ring
  rw [he, pairTotal_affine, div_le_iff₀ (by norm_num : (0 : ℝ) < 2), mul_comm _ 2]
  exact (add_le_add_right (mul_le_mul_of_nonneg_left (centered_dist_sq x hx) hb) _).trans
    (charge_le_excess hn' (Nat.cast_le.mpr hnK) hz hk)

/-- The four rows (K,l,z) in Section 2.3. -/
inductive ShortBand : ℕ → ℝ → ℝ → Prop
  | two : ShortBand 2 (h / 2) (0.57735 * h)
  | three : ShortBand 3 (0.57735 * h) (0.61237 * h)
  | four : ShortBand 4 (0.61237 * h) (0.70710 * h)
  | six : ShortBand 6 (0.70710 * h) A

variable {K : ℕ} {l z r : ℝ}

theorem ShortBand.occupancy (b : ShortBand K l z) (x : ι → ℰ) (hx : ∀ i, ‖x i‖ ≤ z)
    (hs : ∀ i j, i ≠ j → h ≤ dist (x i) (x j)) : Fintype.card ι ≤ K := by
  cases b with
  | two => exact packing_two x hx hs
  | three => exact packing_three x hx hs
  | four => exact packing_four x hx hs
  | six => exact packing_six x hx hs

/-- At every center and every radius of a band, the count is at most K
and the unordered pair charge is at most the excess count. -/
theorem ShortBand.pair_bound (b : ShortBand K l z) (hr : r ∈ Set.Icc l z)
    (x : ι → ℰ) (center : ℰ) (hx : ∀ i, dist (x i) center ≤ r)
    (hs : ∀ i j, i ≠ j → h ≤ dist (x i) (x j)) :
    Fintype.card ι ≤ K ∧
      pairTotal x (pairWeight K z) / 2 ≤ max ((Fintype.card ι : ℝ) - 1) 0 := by
  let y (i : ι) := x i - center
  have he (i j) : dist (y i) (y j) = dist (x i) (x j) := by
    rw [dist_eq_norm, dist_eq_norm, show y i - y j = x i - x j from
      sub_sub_sub_cancel_right _ _ _]
  have hy (i) : ‖y i‖ ≤ z := by rw [← dist_eq_norm]; exact (hx i).trans hr.2
  have hn := b.occupancy y hy (fun i j hij => (hs i j hij).trans_eq (he i j).symm)
  have hc : 2 ≤ K := by cases b <;> decide
  have hz : 0 < z := by cases b <;> norm_num [h, A]
  refine ⟨hn, ?_⟩
  simpa only [pairTotal, he] using pair_weight_bound y hc hz hy hn

end ConwaySloane.Paper285
end
end
