module

public import DimensionThree
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Tactic.FinCases

/-!
# Generic finite configurations in three dimensions

The determinant for each tuple of five distinct labels and fixed integer
translations is analytic and nonzero somewhere. Countable intersection
then allows all translation tuples at once.
-/

@[expose] public section

noncomputable section

open scoped Topology
open Filter

namespace ConwaySloane.Three

/-- Homogeneous row of the lifted point. -/
def liftRow (p : Point 3) : Fin 5 → ℝ := ![1, p 0, p 1, p 2, ∑ j, p j ^ 2]

def liftDet (v : Fin 5 → Point 3) : ℝ :=
  (Matrix.of fun i => liftRow (v i)).det

/-- Integer translations may differ independently between labels. -/
def Generic {ι : Type} (u : ι → Point 3) : Prop :=
  ∀ (a : Fin 5 → ι), Function.Injective a → ∀ k : Fin 5 → Fin 3 → ℤ,
    liftDet (fun i j => u (a i) j + (k i j : ℝ)) ≠ 0


theorem liftDet_eq_zero_of_equidistant (v : Fin 5 → Point 3) (z : Point 3) (r : ℝ)
    (h : ∀ i, sqDist (v i) z = r) : liftDet v = 0 := by
  unfold liftDet
  let w : Fin 5 → ℝ := ![(∑ j, z j ^ 2) - r, -2*z 0, -2*z 1, -2*z 2, 1]
  refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨w, ?_, ?_⟩
  · intro h0
    have h4 := congrFun h0 4
    norm_num [w] at h4
  · funext i
    have hi := h i
    norm_num [w, liftRow, Matrix.mulVec, dotProduct, sqDist, Fin.sum_univ_succ] at hi ⊢
    linarith

theorem Generic.not_cospherical {ι : Type} {u : ι → Point 3} (hg : Generic u)
    (a : Fin 5 → ι) (ha : Function.Injective a) (k : Fin 5 → Fin 3 → ℤ)
    (z : Point 3) (r : ℝ) :
    ¬ ∀ i, sqDist (fun j => u (a i) j + (k i j : ℝ)) z = r :=
  fun h => hg a ha k (liftDet_eq_zero_of_equidistant _ z r h)

private def witness : Fin 5 → Point 3 :=
  ![![0,0,0], ![1,0,0], ![0,1,0], ![0,0,1], ![-1,0,0]]

private theorem witness_det : liftDet witness ≠ 0 := by
  intro h
  unfold liftDet at h
  obtain ⟨v,hv,he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  apply hv
  have h0 := congrFun he 0
  have h1 := congrFun he 1
  have h2 := congrFun he 2
  have h3 := congrFun he 3
  have h4 := congrFun he 4
  norm_num [witness, liftRow, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at h0 h1 h2 h3 h4
  funext j
  fin_cases j <;> norm_num <;> linarith

variable {ι : Type}

private def test (a : Fin 5 → ι) (k : Fin 5 → Fin 3 → ℤ) (u : ι → Point 3) :=
  liftDet (fun i j => u (a i) j + (k i j : ℝ))

private theorem test_exists {a : Fin 5 → ι} (ha : Function.Injective a)
    (k : Fin 5 → Fin 3 → ℤ) : ∃ u, test a k u ≠ 0 := by
  let b : Fin 5 → Point 3 := fun i j => witness i j - (k i j : ℝ)
  refine ⟨Function.extend a b 0, ?_⟩
  simp only [test, ha.extend_apply, b, sub_add_cancel]
  exact witness_det

variable [Fintype ι]

private theorem test_analytic (a : Fin 5 → ι) (k : Fin 5 → Fin 3 → ℤ) :
    AnalyticOnNhd ℝ (test a k) Set.univ := by
  intro u _
  have hc (i : Fin 5) (j : Fin 3) :
      AnalyticAt ℝ (fun v : ι → Point 3 => v (a i) j + (k i j : ℝ)) u := by
    let L : (ι → Point 3) →L[ℝ] Point 3 := ContinuousLinearMap.proj (a i)
    let J : Point 3 →L[ℝ] ℝ := ContinuousLinearMap.proj j
    exact ((J.comp L).analyticAt u).fun_add analyticAt_const
  have hr (i j : Fin 5) :
      AnalyticAt ℝ (fun v : ι → Point 3 => liftRow (fun s => v (a i) s + (k i s : ℝ)) j) u := by
    fin_cases j
    · exact analyticAt_const
    · exact hc i 0
    · exact hc i 1
    · exact hc i 2
    · exact Finset.analyticAt_fun_sum Finset.univ fun j _ => (hc i j).fun_pow 2
  unfold test liftDet
  simp only [Matrix.det_apply', Matrix.of_apply]
  refine Finset.analyticAt_fun_sum _ fun σ _ => AnalyticAt.fun_mul analyticAt_const ?_
  exact Finset.analyticAt_fun_prod _ fun j _ => hr (σ j) j

private theorem test_dense {a : Fin 5 → ι} (ha : Function.Injective a)
    (k : Fin 5 → Fin 3 → ℤ) : Dense {u | test a k u ≠ 0} := by
  refine dense_iff_inter_open.mpr ?_
  rintro U hU ⟨u,hu⟩
  by_contra hn
  have he : test a k =ᶠ[𝓝 u] (fun _ => 0) := by
    filter_upwards [hU.mem_nhds hu] with v hv
    by_contra hv'
    exact hn ⟨v, hv, hv'⟩
  have hall := (test_analytic a k).eq_of_eventuallyEq (fun _ _ => analyticAt_const) he
  obtain ⟨v,hv⟩ := test_exists ha k
  exact hv (congrFun hall v)

/-- Generic configurations can be found arbitrarily close to any finite input. -/
theorem dense_generic (ι : Type) [Fintype ι] : Dense {u : ι → Point 3 | Generic u} := by
  classical
  let S (a : {a : Fin 5 → ι // Function.Injective a}) (k : Fin 5 → Fin 3 → ℤ) :=
    {u | test a.val k u ≠ 0}
  have h : Dense (⋂ p : {a : Fin 5 → ι // Function.Injective a} × (Fin 5 → Fin 3 → ℤ),
      S p.1 p.2) := by
    refine dense_iInter_of_isOpen ?_ ?_
    · intro p
      have hc := continuousOn_univ.mp (test_analytic p.1.val p.2).continuousOn
      exact isOpen_ne_fun hc continuous_const
    · exact fun p => test_dense p.1.property p.2
  apply h.mono
  intro u hu a ha k
  exact Set.mem_iInter.mp hu (⟨a,ha⟩,k)

end ConwaySloane.Three

end

end
