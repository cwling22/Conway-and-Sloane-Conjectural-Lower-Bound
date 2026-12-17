module

public import P285Densities
public import P285Energy
public import P285Support
public import P285Symmetry
public import P285Interpolation
public import P285Lens
public import P285Knots

/-!
# From local geometry to the two-weight inequality

The regional data and the geometric lower estimate are explicit inputs.
The sums below use a symmetric finite window of translates. Only the
central self-pairs are removed. A second copy of a site counts as a
competitor if its translated position is in the selected distance band.
-/

@[expose] public section
noncomputable section

open Finset
namespace ConwaySloane.Paper285

variable {N : ℕ} (x : Fin N → E) (L : ℝ) (U : Finset CubicIndex)

def labelDist (i : Fin N) (p : Fin N × CubicIndex) : ℝ :=
  sepDist x L i p.1 p.2

def competitors (i : Fin N) : Finset (Fin N × CubicIndex) :=
  (univ ×ˢ U).filter fun p => h ≤ labelDist x L i p ∧ labelDist x L i p ≤ S

/-- The outstanding regional estimates for a single retained site.
All areas are fractions of the unit sphere. -/
structure RegionalData (q : Bool → ℝ → ℝ) (i : Fin N) where
  area : Fin N × CubicIndex → ℝ
  saving : Fin N × CubicIndex → ℝ
  sides : Fin N × CubicIndex → ℕ
  nonneg : ∀ p ∈ competitors x L U i, 0 ≤ saving p
  total : 3 ≤ (competitors x L U i).card → ∑ p ∈ competitors x L U i, area p ≤ 1
  edges : 3 ≤ (competitors x L U i).card →
    ∑ p ∈ competitors x L U i, sides p ≤ 6*(competitors x L U i).card - 12
  regional : 3 ≤ (competitors x L U i).card → ∀ p ∈ competitors x L U i,
    q (siteMark (competitors x L U i).card) (labelDist x L i p) / 2 -
      (sides p : ℝ) * profileFee (competitors x L U i).card ≤
        saving p + profileGamma (competitors x L U i).card * area p

def mark (i : Fin N) : Bool := siteMark (competitors x L U i).card

/-- The sum of projected savings plus the short-range contribution,
with the full angular charges already subtracted. -/
def localTerm (q : Bool → ℝ → ℝ) (i : Fin N) (D : RegionalData x L U q i) : ℝ :=
  v*C + (∑ j, ∑ n ∈ U, base (sepDist x L i j n)) +
    ∑ p ∈ competitors x L U i, D.saving p

theorem row_bound (i : Fin N) (D : RegionalData x L U paperProfile i) :
    (v*C - (if mark x L U i then M2 else M1)) +
      (∑ j, ∑ n ∈ U, (base (sepDist x L i j n) +
        pe paperProfile (mark x L U i) (sepDist x L i j n))) ≤ localTerm x L U paperProfile i D := by
  have H := shifted_region_saving_pe (competitors x L U i) paperProfile (labelDist x L i)
    D.area D.saving D.sides (fun _ hp => (mem_filter.mp hp).2)
    (fun p _ => (profile_bounds _ _).2.le) D.nonneg D.total D.edges D.regional
  have hm : (if mark x L U i then M2 else M1) = siteCost (competitors x L U i).card := by
    unfold siteCost mark siteMark
    split_ifs <;> first | rfl | simp_all only [decide_eq_true_eq]; omega
  have he : (∑ p ∈ competitors x L U i, pe paperProfile (siteMark (competitors x L U i).card)
      (labelDist x L i p)) = ∑ j, ∑ n ∈ U, pe paperProfile (mark x L U i) (sepDist x L i j n) := by
    rw [competitors, sum_filter, sum_product]
    refine sum_congr rfl fun j _ => sum_congr rfl fun n _ => ?_
    change (if h ≤ labelDist x L i (j,n) ∧ labelDist x L i (j,n) ≤ S
      then pe paperProfile (mark x L U i) (labelDist x L i (j,n)) else 0) =
      pe paperProfile (mark x L U i) (labelDist x L i (j,n))
    by_cases hsel : h ≤ labelDist x L i (j,n) ∧ labelDist x L i (j,n) ≤ S
    · rw [ite_eq_left hsel]
    · rw [ite_eq_right hsel, pe, ite_eq_right hsel]
  rw [he] at H
  rw [hm, localTerm]
  simp only [sum_add_distrib]
  linarith only [H]

/-- The Fourier term controls all radial interactions in a window
containing every translate strictly closer than 2T. -/
theorem window_energy (q : Bool → ℝ → ℝ) (cert : RadialGrid q) (a : Fin N → Bool)
    (hL : 0 < L)
    (hx : ∀ i j n, (i ≠ j ∨ n ≠ 0) → h ≤ sepDist x L i j n)
    (hc : ∀ i j n, sepDist x L i j n < 2*T → n ∈ U) :
    fhat0 * ((∑ i, markWeight (a i)) / L^3)^2 -
        P 0 * ((∑ i, (markWeight (a i))^2) / L^3) ≤
      (1/L^3) * ∑ i, ∑ j, ∑ n ∈ U, Wcut q (a i) (a j) (sepDist x L i j n) := by
  let V := fun i j n => Wcut q (a i) (a j) (sepDist x L i j n)
  have ht (i j n) (hd : 2*T ≤ sepDist x L i j n) : V i j n = 0 := by
    simp [V, Wcut, W_tail q (a i) (a j) hd]
  have hs (i j) : Summable (V i j) :=
    summable_compact hL (x i - x j) (2*T) (V i j) (ht i j)
  have he (i j) : ∑' n, V i j n = ∑ n ∈ U, V i j n :=
    tsum_eq_sum fun n hn => ht i j n (le_of_not_gt fun hlt => hn (hc i j n hlt))
  have hd (i) : V i i 0 = 0 := by norm_num [V, Wcut, sepDist, h]
  have hv (i j n) (hn : i ≠ j ∨ n ≠ 0) :
      markWeight (a i) * markWeight (a j) * f (x i - x j + L • lattice n) ≤ V i j n := by
    unfold V Wcut
    rw [ite_eq_left (hx i j n hn)]
    simpa only [f, radialKernel, sepDist, neg_mul] using
      radial_comparison q cert (a i) (a j) (hx i j n hn)
  have H := kernel_energy x (fun i => markWeight (a i)) hL V hs hd hv
  simp_rw [he] at H
  exact H

theorem local_to_uniform (cert : RadialGrid paperProfile)
    (hL : 0 < L) (hN : (N : ℝ) ≤ L^3)
    (hx : ∀ i j n, (i ≠ j ∨ n ≠ 0) → h ≤ sepDist x L i j n)
    (hu : ∀ n, n ∈ U ↔ -n ∈ U)
    (hc : ∀ i j n, sepDist x L i j n < 2*T → n ∈ U)
    (D : ∀ i, RegionalData x L U paperProfile i) (J : ℝ)
    (hgeom : m + v*b + (1 - (N:ℝ)/L^3)*g +
        (1/L^3) * ∑ i, localTerm x L U paperProfile i (D i) ≤ J) :
    0.233641430047290206 ≤ J := by
  have hp := window_energy x L U paperProfile cert (mark x L U) hL hx hc
  rw [symmetrize x L paperProfile _ U hu] at hp
  refine density_bound (mark x L U) hL hN ?_ hp
  have hr := sum_le_sum (s := univ) fun i _ => row_bound x L U i (D i)
  rw [sum_add_distrib] at hr
  rw [add_assoc, ← mul_add]
  exact le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hr (by positivity))) hgeom

end ConwaySloane.Paper285
end
end
