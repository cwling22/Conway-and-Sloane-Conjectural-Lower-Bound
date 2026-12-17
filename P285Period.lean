module

public import P285Lattice
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Group.Integral

/-!
# Periodization and unfolding over the three-dimensional torus

Continuity of the periodized Schwartz function descends along the quotient
map. The half-open cubes indexed by the coordinatewise ceiling partition
the whole space, giving an integral identity for every integrable function.
-/

@[expose] public section
noncomputable section

open MeasureTheory
open scoped SchwartzMap

namespace ConwaySloane.Paper285

abbrev Coord := Fin 3 → ℝ

def toTorus : Coord → UnitAddTorus (Fin 3) := fun x i => (x i : UnitAddCircle)

theorem lattice_add (m n : CubicIndex) : lattice (m+n) = lattice m + lattice n := by
  ext i
  simp [lattice]

theorem toTorus_shift (x : Coord) (n : CubicIndex) :
    toTorus (x + (lattice n).ofLp) = toTorus x := by
  funext i
  have he : (((n i : ℤ) : ℝ) : UnitAddCircle) = 0 :=
    (AddCircle.coe_eq_zero_iff 1).mpr ⟨n i, by simp⟩
  change ((↑(x i + (n i : ℝ))) : UnitAddCircle) = _
  rw [AddCircle.coe_add, he, add_zero]
  rfl

theorem periodization_on_torus (g : 𝓢(E, ℂ)) :
    ∃ G : C(UnitAddTorus (Fin 3), ℂ), ∀ x : Coord,
      G (toTorus x) = ∑' n, g (WithLp.toLp 2 x + lattice n) := by
  have hc : Continuous toTorus :=
    continuous_pi fun i => QuotientAddGroup.continuous_mk.comp (continuous_apply i)
  let q : C(Coord, UnitAddTorus (Fin 3)) := ⟨toTorus, hc⟩
  have hs : ∀ i : Fin 3, Function.Surjective (fun t : ℝ => (t : UnitAddCircle)) :=
    fun _ => QuotientAddGroup.mk_surjective
  have ho : IsOpenMap toTorus := IsOpenMap.piMap
    (fun _ => QuotientAddGroup.isOpenMap_coe) (Filter.Eventually.of_forall hs)
  have hq : Topology.IsQuotientMap q := ho.isQuotientMap hc (Function.Surjective.piMap hs)
  let p : C(Coord, ℂ) := ⟨fun x => ∑' n, g (WithLp.toLp 2 x + lattice n),
    (continuous_periodization g).comp (PiLp.continuous_toLp 2 _)⟩
  have hp : Function.FactorsThrough p q := by
    intro x y he
    have hex (i : Fin 3) : ∃ n : ℤ, (n : ℝ) = x i - y i := by
      have hh : ((↑(x i - y i)) : UnitAddCircle) = 0 := by
        rw [AddCircle.coe_sub, sub_eq_zero]
        exact congrFun he i
      simpa using (AddCircle.coe_eq_zero_iff 1).mp hh
    choose m hm using hex
    have hxy : (WithLp.toLp 2 x : E) = WithLp.toLp 2 y + lattice m := by
      ext i
      simp [lattice, hm]
    change ∑' n, g (WithLp.toLp 2 x + lattice n) = ∑' n, g (WithLp.toLp 2 y + lattice n)
    rw [hxy]
    exact (tsum_congr fun n => congrArg g
      ((add_assoc _ _ _).trans (congrArg (WithLp.toLp 2 y + ·) (lattice_add m n).symm))).trans
      ((Equiv.addLeft m).tsum_eq (fun n => g (WithLp.toLp 2 y + lattice n)))
  exact ⟨hq.lift p hp, fun x => DFunLike.congr_fun (hq.lift_comp p hp) x⟩

def tile : Set Coord := {x | ∀ i, x i ∈ Set.Ioc (-1 : ℝ) 0}

theorem integral_periodization (g : Coord → ℂ) (hg : Integrable g) :
    (∫ x in tile, ∑' n, g (x + (lattice n).ofLp)) = ∫ x, g x := by
  let piece (n : CubicIndex) := (fun x => x - (lattice n).ofLp) ⁻¹' tile
  have hm (n) : MeasurableSet (piece n) :=
    (MeasurableSet.univ_pi' fun _ => measurableSet_Ioc).preimage (measurable_id.sub measurable_const)
  have he (n) (x : Coord) : x ∈ piece n ↔ (fun i => ⌈x i⌉) = n := by
    rw [funext_iff]
    refine forall_congr' fun i => ?_
    change x i - (n i : ℝ) ∈ Set.Ioc (-1:ℝ) 0 ↔ ⌈x i⌉ = n i
    rw [Set.mem_Ioc, Int.ceil_eq_iff, sub_nonpos]
    constructor <;> rintro ⟨h, h'⟩ <;> exact ⟨by linarith, h'⟩
  have hd : Pairwise (Function.onFun Disjoint piece) := by
    intro n m hnm
    exact Set.disjoint_left.mpr fun x hx hy => hnm (((he _ _).mp hx).symm.trans ((he _ _).mp hy))
  have hu : ⋃ n, piece n = Set.univ := by
    ext x
    simp [he]
  have hi (n) (f : Coord → ℝ) :
      (∫ x in tile, f (x + (lattice n).ofLp)) = ∫ x in piece n, f x := by
    rw [← (measurePreserving_add_right volume (lattice n).ofLp).setIntegral_preimage_emb
      (MeasurableEquiv.addRight _).measurableEmbedding f]
    simp [piece, Set.preimage_preimage]
  have hj (n) : IntegrableOn (fun x => g (x + (lattice n).ofLp)) tile :=
    (((measurePreserving_add_right volume (lattice n).ofLp).integrable_comp hg.aestronglyMeasurable).mpr hg).integrableOn
  have hk := (hasSum_integral_iUnion hm hd hg.norm.integrableOn).summable
  rw [← integral_tsum_of_summable_integral_norm hj (hk.congr fun n => (hi n (‖g ·‖)).symm)]
  have hs := hasSum_integral_iUnion hm hd hg.integrableOn
  rw [hu, setIntegral_univ] at hs
  rw [← hs.tsum_eq]
  refine tsum_congr fun n => ?_
  rw [← (measurePreserving_add_right volume (lattice n).ofLp).setIntegral_preimage_emb
    (MeasurableEquiv.addRight _).measurableEmbedding g]
  simp [piece, Set.preimage_preimage]

end ConwaySloane.Paper285
end
end
