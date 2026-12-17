module

public import P285Data
public import P285Scalar

/-!
# From regional inequalities to the saving at one site

Section 3.4 and the shift in Section 4.1 of Paper 28.5. The hypotheses
are local. The geometric inputs for three or more labels are the
regional bounds with their area charges, the total area bound and the
total side bound. For zero, one or two labels no such inputs are needed.
-/

@[expose] public section
noncomputable section

namespace ConwaySloane.Paper285

/-- The two choices of target and side fee from Section 3.2 imply (6).
The split works because there is no integer strictly between five and six. -/
theorem region_of_two_fees {q j jm jp c : ℝ} (n : ℕ) (hm : jm ≤ j) (hp : j ≤ jp)
    (hsmall : n ≤ 5 → (q + 10*(jp-j))/2 - (n:ℝ)*jp ≤ c)
    (hlarge : 6 ≤ n → (q + 12*(jm-j))/2 - (n:ℝ)*jm ≤ c) :
    q/2 - (n:ℝ)*j ≤ c := by
  by_cases hn : n ≤ 5
  · have hn' : (n:ℝ) ≤ 5 := by exact_mod_cast hn
    linarith only [hsmall hn, mul_nonneg (sub_nonneg.mpr hn') (sub_nonneg.mpr hp)]
  · have hl : 6 ≤ n := by omega
    have hn' : (6:ℝ) ≤ n := by exact_mod_cast hl
    linarith only [hlarge hl, mul_nonneg (sub_nonneg.mpr hn') (sub_nonneg.mpr hm)]

variable {ι : Type*}

/-- Proposition 3.1 with the geometric hypotheses isolated.
Here q i is the ordinate of the chosen profile, area i is the normalized
area of the region and saving i is the actual saving for label i. -/
theorem region_saving (s : Finset ι) (q area saving : ι → ℝ) (sides : ι → ℕ)
    {γ j : ℝ} (hj : 0 ≤ j) (hγ : 12*j ≤ γ)
    (hq : ∀ i ∈ s, q i ≤ γ)
    (hs : ∀ i ∈ s, 0 ≤ saving i)
    (ha : 3 ≤ s.card → ∑ i ∈ s, area i ≤ 1)
    (hn : 3 ≤ s.card → ∑ i ∈ s, sides i ≤ 6*s.card - 12)
    (hr : 3 ≤ s.card → ∀ i ∈ s,
      q i / 2 - (sides i : ℝ)*j ≤ saving i + γ*area i) :
    (∑ i ∈ s, (q i / 2 - 6*j)) - (γ - 12*j) ≤ ∑ i ∈ s, saving i := by
  by_cases hc : 3 ≤ s.card
  · have ht : (∑ i ∈ s, (sides i : ℝ)) + 12 ≤ 6*(s.card:ℝ) := by
      have h : (∑ i ∈ s, sides i) + 12 ≤ 6*s.card := by
        have := hn hc
        omega
      exact_mod_cast h
    have hγ0 : 0 ≤ γ := (mul_nonneg (by norm_num) hj).trans hγ
    have hsum := Finset.sum_le_sum (hr hc)
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum] at hsum
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    linarith only [hsum, mul_le_mul_of_nonneg_right ht hj,
      mul_le_mul_of_nonneg_left (ha hc) hγ0]
  · have hc' : (s.card:ℝ) ≤ 2 := by exact_mod_cast (show s.card ≤ 2 by omega)
    have hsum : (∑ i ∈ s, (q i / 2 - 6*j)) ≤ ∑ _i ∈ s, (γ - 12*j)/2 :=
      Finset.sum_le_sum fun i hi => by linarith only [hq i hi]
    rw [Finset.sum_const, nsmul_eq_mul] at hsum
    refine le_trans ?_ (Finset.sum_nonneg hs)
    linarith only [hsum, mul_le_mul_of_nonneg_right hc' (sub_nonneg.mpr hγ)]

/-- The profile is selected by the number of retained competitors. -/
def profileFee (n : ℕ) : ℝ := if n ≤ 13 then fee1 else fee2

def profileGamma (n : ℕ) : ℝ := if n ≤ 13 then gamma1 else gamma2

/-- Shifted reward for one selected competitor, evaluated at ordinate q. -/
def shiftedReward (n : ℕ) (q : ℝ) : ℝ :=
  q/2 - 6*profileFee n + (if n ≤ 13 then alpha else -nu)

/-- The site charge after shifting the selected rewards. -/
def siteCost (n : ℕ) : ℝ := if n ≤ 13 then M1 else M2

/-- Changing the pair rewards and site cost together can only lower the
saving estimate. The two cases use the thresholds 13 and 14 respectively. -/
theorem shift_region_rewards (s : Finset ι) (q : ι → ℝ) :
    (∑ i ∈ s, shiftedReward s.card (q i)) - siteCost s.card ≤
      (∑ i ∈ s, (q i/2 - 6*profileFee s.card)) -
        (profileGamma s.card - 12*profileFee s.card) := by
  unfold shiftedReward
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  by_cases hn : s.card ≤ 13
  · have hc : (s.card:ℝ) ≤ 13 := by exact_mod_cast hn
    simp only [profileFee, profileGamma, siteCost, ite_eq_left hn, M1]
    linarith only [mul_le_mul_of_nonneg_right hc (by norm_num [alpha] : 0 ≤ alpha)]
  · have hc : (14:ℝ) ≤ s.card := by exact_mod_cast (show 14 ≤ s.card by omega)
    simp only [profileFee, profileGamma, siteCost, ite_eq_right hn, M2]
    linarith only [mul_le_mul_of_nonneg_right hc (by norm_num [nu] : 0 ≤ nu)]

/-- The shifted estimate at one site, as used in Section 4.1. -/
theorem shifted_region_saving (s : Finset ι) (q area saving : ι → ℝ) (sides : ι → ℕ)
    (hq : ∀ i ∈ s, q i ≤ profileGamma s.card)
    (hs : ∀ i ∈ s, 0 ≤ saving i)
    (ha : 3 ≤ s.card → ∑ i ∈ s, area i ≤ 1)
    (hn : 3 ≤ s.card → ∑ i ∈ s, sides i ≤ 6*s.card - 12)
    (hr : 3 ≤ s.card → ∀ i ∈ s,
      q i / 2 - (sides i : ℝ)*profileFee s.card ≤ saving i + profileGamma s.card*area i) :
    (∑ i ∈ s, shiftedReward s.card (q i)) - siteCost s.card ≤ ∑ i ∈ s, saving i := by
  refine (shift_region_rewards s q).trans (region_saving s q area saving sides ?_ ?_ hq hs ha hn hr)
  · unfold profileFee
    split <;> norm_num [fee1, fee2]
  · unfold profileFee profileGamma
    split <;> norm_num [fee1, fee2, gamma1, gamma2]

/-- False denotes profile one, true denotes profile two. -/
def siteMark (n : ℕ) : Bool := decide (14 ≤ n)

/-- Directed shifted saving, extended by zero off the selected distance band. -/
def pe (q : Bool → ℝ → ℝ) (a : Bool) (d : ℝ) : ℝ :=
  if h ≤ d ∧ d ≤ S then
    q a d / 2 - 6*(if a then fee2 else fee1) + (if a then -nu else alpha)
  else 0

theorem pe_eq_shiftedReward (q : Bool → ℝ → ℝ) (n : ℕ) {d : ℝ} (hd : h ≤ d ∧ d ≤ S) :
    pe q (siteMark n) d = shiftedReward n (q (siteMark n) d) := by
  by_cases hn : n ≤ 13
  · have hh : ¬ 14 ≤ n := by omega
    simp [pe, hd, siteMark, shiftedReward, profileFee, hn, hh]
  · have hh : 14 ≤ n := by omega
    simp [pe, hd, siteMark, shiftedReward, profileFee, hn, hh]

/-- Saving in the notation of the directed kernel on the selected distances. -/
theorem shifted_region_saving_pe (s : Finset ι) (q : Bool → ℝ → ℝ) (dist area saving : ι → ℝ)
    (sides : ι → ℕ) (hd : ∀ i ∈ s, h ≤ dist i ∧ dist i ≤ S)
    (hq : ∀ i ∈ s, q (siteMark s.card) (dist i) ≤ profileGamma s.card)
    (hs : ∀ i ∈ s, 0 ≤ saving i)
    (ha : 3 ≤ s.card → ∑ i ∈ s, area i ≤ 1)
    (hn : 3 ≤ s.card → ∑ i ∈ s, sides i ≤ 6*s.card - 12)
    (hr : 3 ≤ s.card → ∀ i ∈ s,
      q (siteMark s.card) (dist i) / 2 - (sides i : ℝ)*profileFee s.card ≤
        saving i + profileGamma s.card*area i) :
    (∑ i ∈ s, pe q (siteMark s.card) (dist i)) - siteCost s.card ≤ ∑ i ∈ s, saving i := by
  refine le_trans (le_of_eq ?_) (shifted_region_saving s
    (fun i => q (siteMark s.card) (dist i)) area saving sides hq hs ha hn hr)
  exact congrArg (· - siteCost s.card)
    (Finset.sum_congr rfl fun i hi => pe_eq_shiftedReward q s.card (hd i hi))

end ConwaySloane.Paper285
end
end
