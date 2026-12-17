module

public import ThreeCells

/-!
# Finite codebooks and the cubic periodic infimum

A nearest periodic point to any point of the unit cube has shift in
{-1,0,1}³. When we tile k³ subcubes with scaled copies of these points,
the overlapping boundary layers merge into at most (k+2)³ translated
motifs. This gives a finite-codebook upper bound with factor (1+2/k)².
Together with periodization it proves the cubic case of §6.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace ConwaySloane.Paper285

open Three

def shifts (k : ℕ) : Finset (Fin 3 → ℤ) :=
  Finset.Icc (fun _ => -1) (fun _ => (k : ℤ))

private theorem shifts_card (k : ℕ) : (shifts k).card = (k+2)^3 := by
  rw [shifts, Pi.card_Icc]
  simp only [Int.card_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1

/-- All representatives in the central cube and its immediate neighbors. -/
def padded (M : UnitMotif) : Codebook 3 where
  sites := (Finset.univ ×ˢ shifts 1).image M.site
  nonempty := by
    obtain ⟨y, hy⟩ := M.nonempty
    have hz : (0 : Fin 3 → ℤ) ∈ shifts 1 := by
      simp [shifts, Pi.le_def]
    exact ⟨M.site (⟨y, hy⟩, 0), Finset.mem_image_of_mem _
      (Finset.mem_product.mpr ⟨Finset.mem_univ _, hz⟩)⟩

theorem error_padded (M : UnitMotif) (x : Point 3) (hx : x ∈ cube 3) :
    error (padded M) x = periodicError M x := by
  obtain ⟨p, hp⟩ := periodicError_attained M x
  have hs : p.2 ∈ shifts 1 := by
    have he (j : Fin 3) : -1 ≤ p.2 j ∧ p.2 j ≤ 1 := by
      have h₀ : 0 ≤ x j := hx.1 j
      have h₁ : x j ≤ 1 := hx.2 j
      obtain ⟨hy, hy'⟩ := M.inCube _ p.1.property j
      obtain ⟨hu, hv⟩ := abs_le.mp (cell_coord_bound (M := M) (p := p) (x := x) hp.symm j)
      simp only [UnitMotif.site] at hu hv
      have ha : -2 < p.2 j := by exact_mod_cast (show -2 < (p.2 j : ℝ) by linarith)
      have hb : p.2 j < 2 := by exact_mod_cast (show (p.2 j : ℝ) < 2 by linarith)
      omega
    exact Finset.mem_Icc.mpr ⟨fun j => (he j).1, fun j => by simpa using (he j).2⟩
  apply le_antisymm
  · rw [hp]
    exact error_le _ _ (Finset.mem_image_of_mem _
      (Finset.mem_product.mpr ⟨Finset.mem_univ _, hs⟩))
  · apply Finset.le_inf'
    intro y hy
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hy
    exact periodicError_le M x q

/-- The extra sites occupy only one layer around the entire grid. -/
theorem padded_copies_card (M : UnitMotif) {k : ℕ} (hk : 0 < k) :
    (Grid.copies hk (padded M)).sites.card ≤ (k+2)^3 * M.sites.card := by
  let box : Finset M.Index := Finset.univ ×ˢ shifts k
  let scaled := fun p : M.Index => (k : ℝ)⁻¹ • M.site p
  have hsub : (Grid.copies hk (padded M)).sites ⊆ box.image scaled := by
    intro x hx
    obtain ⟨⟨i, y⟩, hiy, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp (Finset.mem_product.mp hiy).2
    have hshift := Finset.mem_Icc.mp (Finset.mem_product.mp hp).2
    let z : Fin 3 → ℤ := fun j => ((i j : ℕ) : ℤ) + p.2 j
    have hz : z ∈ shifts k := by
      rw [shifts, Finset.mem_Icc]
      have h (j : Fin 3) : -1 ≤ z j ∧ z j ≤ k := by
        have ha : -1 ≤ p.2 j := hshift.1 j
        have hb : p.2 j ≤ 1 := by simpa using hshift.2 j
        have hc := (i j).isLt
        unfold z
        omega
      exact ⟨fun j => (h j).1, fun j => (h j).2⟩
    refine Finset.mem_image.mpr ⟨(p.1, z), Finset.mem_product.mpr ⟨Finset.mem_univ _, hz⟩, ?_⟩
    ext j
    simp [scaled, Grid.place, Grid.offset, UnitMotif.site, z, hk.ne']
    ring
  refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
  simp [box, shifts_card, mul_comm]

theorem padded_copies_bound (M : UnitMotif) {k : ℕ} (hk : 0 < k) :
    3 * nsm (Grid.copies hk (padded M)) ≤ (1 + 2 / (k : ℝ))^2 * periodicQ M := by
  let D := Grid.copies hk (padded M)
  have he : mse (padded M) = spatialJ M / 3 := by
    rw [mse, Nat.cast_ofNat, spatialJ]
    exact congrArg (· / 3) (setIntegral_congr_fun (measurableSet_cube _) (error_padded M))
  have hs : (D.sites.card : ℝ) ^ (2 / (3 : ℝ)) ≤
      ((k : ℝ)+2)^2 * (M.sites.card : ℝ) ^ (2 / (3 : ℝ)) := by
    refine (Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr (padded_copies_card M hk))
      (by norm_num : (0 : ℝ) ≤ 2 / 3)).trans ?_
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat,
      Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast_mul (by positivity),
      show ((3 : ℕ) : ℝ) * (2 / 3) = 2 by norm_num, Real.rpow_two]
  have hm : mse D ≤ (spatialJ M / 3) / (k : ℝ)^2 :=
    (le_div_iff₀' (by positivity)).mpr ((Grid.mse_copies hk _).trans_eq he)
  rw [nsm, Nat.cast_ofNat]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul hs hm (mse_nonneg D) (by positivity))
    (by norm_num : (0:ℝ) ≤ 3)).trans_eq ?_
  unfold periodicQ spatialJ
  field_simp

theorem G_le_periodicQ (M : UnitMotif) : 3 * G 3 ≤ periodicQ M := by
  have ht : Tendsto (fun k : ℕ => (1 + 2 / (k : ℝ))^2 * periodicQ M)
      atTop (𝓝 (periodicQ M)) := by
    simpa [div_eq_mul_inv] using (((tendsto_const_nhds (x := (1 : ℝ))).add
      (tendsto_one_div_atTop_nhds_zero_nat.const_mul 2)).pow 2).mul_const (periodicQ M)
  apply ge_of_tendsto ht
  filter_upwards [eventually_gt_atTop 0] with k hk
  exact (mul_le_mul_of_nonneg_left (G_le_nsm _) (by norm_num : (0:ℝ) ≤ 3)).trans
    (padded_copies_bound M hk)

theorem G_eq_iInf_periodicQ : 3 * G 3 = ⨅ M : UnitMotif, periodicQ M := by
  have : Nonempty UnitMotif := ⟨periodize (Classical.arbitrary (Codebook 3))⟩
  exact le_antisymm (le_ciInf G_le_periodicQ)
    (G_bound_of_periodic (fun M => ciInf_le
      ⟨3 * G 3, by rintro _ ⟨P, rfl⟩; exact G_le_periodicQ P⟩ M))

end ConwaySloane.Paper285
end
end
