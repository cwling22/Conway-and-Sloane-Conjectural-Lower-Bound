module

public import ThreeIntrinsic
public import ThreeLift
public import ThreeTest

/-!
# Weighted averages on one dual face

The squared distance is scaled by L². The Euclidean measures and the
simplex volumes are computed before scaling, since their product scales
by L³ and the fundamental volume scales by the same factor.
-/

@[expose] public section
noncomputable section

open MeasureTheory

namespace ConwaySloane.Three.VF

variable {M : UnitMotif} {k : ℕ}

def factor (F : VF M k) : ℝ := F.vol / (Nat.choose 3 k : ℝ)

def level (F : VF M k) (L : ℝ) (x : Vec) : ℝ := L^2 * (F.rad + ‖x - F.o‖^2)

def avg (F : VF M k) (L : ℝ) (g : ℝ → ℝ) : ℝ :=
  F.factor * ∫ x, g (F.level L x) ∂F.weight

def sVal (F : VF M k) {L : ℝ} (hL : 0 < L) : ℝ := faceS (F.simplex hL).B

def testAvg (F : VF M k) {L : ℝ} (hL : 0 < L) (g : ℝ → ℝ → ℝ → ℝ) : ℝ :=
  F.avg L (g (F.sVal hL) (L^2 * F.rad))

end ConwaySloane.Three.VF
end
end
