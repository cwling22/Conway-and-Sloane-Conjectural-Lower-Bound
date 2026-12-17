module

public import ThreeCells
public import ThreeEmpty
public import Mathlib.LinearAlgebra.AffineSpace.Independent

/-!
# Vertices incident to periodic Voronoi faces

Maximize the squared norm on a nonempty common face. If an affine
functional vanishes at all sites incident to this maximizer, the linear
part gives a direction of motion preserving every active bisector.
All inactive comparisons remain strict for small displacements. The
maximality of the squared norm forces this direction to be zero.
Consequently at least four sites are incident, and under the empty-sphere
hypothesis there are exactly four, affinely independent.
-/

@[expose] public section
noncomputable section

open Finset Filter
open scoped Topology

namespace ConwaySloane.Three

variable {M : UnitMotif} {p q : M.Index} {x : Point 3}

/-- There are at most four incident sites when no empty sphere carries five. -/
theorem incident_card_le (hs : Simplicial M) (V : Finset M.Index)
    (hx : ∀ q ∈ V, x ∈ cell M q) : V.card ≤ 4 := by
  by_contra! h
  have hc : Fintype.card (Fin 5) ≤ Fintype.card ↥V := by
    rw [Fintype.card_fin, Fintype.card_coe]
    omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  exact hs x (fun i => (e i).val) (Subtype.val_injective.comp e.injective)
    (fun i => hx _ (e i).property)

private theorem local_motion {d : Point 3} {c : ℝ} (hp : x ∈ cell M p)
    (hd : ∀ q, x ∈ cell M q → (∑ i, M.site q i * d i) = c) :
    ∀ᶠ t : ℝ in 𝓝 0, x + t • d ∈ cell M p := by
  simp only [mem_cell_iff_near]
  refine (eventually_all_finset _).mpr fun q _ => ?_
  by_cases hq : x ∈ cell M q
  · have hzero : (∑ i, 2 * (M.site q i - M.site p i) * d i) = 0 := by
      calc
        _ = 2 * ((∑ i, M.site q i * d i) - ∑ i, M.site p i * d i) := by
          rw [← sum_sub_distrib, mul_sum]
          exact sum_congr rfl fun _ _ => by ring
        _ = 0 := by rw [hd q hq, hd p hp, sub_self, mul_zero]
    refine Eventually.of_forall fun t => (sqDist_le_iff_halfspace _ _ _).mpr ?_
    have he : (∑ i, 2 * (M.site q i - M.site p i) * (x + t • d) i) =
        (∑ i, 2 * (M.site q i - M.site p i) * x i) +
        t * (∑ i, 2 * (M.site q i - M.site p i) * d i) := by
      rw [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun _ _ => by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [he, hzero, mul_zero, add_zero]
    exact (sqDist_le_iff_halfspace _ _ _).mp (mem_cell_iff.mp hp q)
  · have hl : sqDist x (M.site p) < sqDist x (M.site q) := by
      refine lt_of_le_of_ne (mem_cell_iff.mp hp q) fun he => hq ?_
      exact he.symm.trans hp
    have hc (r : M.Index) : Continuous (fun t : ℝ => sqDist (x + t • d) (M.site r)) := by
      unfold sqDist
      apply continuous_finsetSum
      intro i _
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      fun_prop
    have ho := isOpen_lt (hc p) (hc q)
    exact (ho.eventually_mem (x := 0) (by simpa using hl)).mono fun _ ht => le_of_lt ht

private theorem motion_eq_zero (B : Finset M.Index) (hx : ∀ p ∈ B, x ∈ cell M p)
    (hm : ∀ z : Point 3, (∀ p ∈ B, z ∈ cell M p) → sqDist z 0 ≤ sqDist x 0)
    {d : Point 3} {c : ℝ} (hd : ∀ q, x ∈ cell M q → (∑ i, M.site q i * d i) = c) :
    d = 0 := by
  have h : ∀ᶠ t : ℝ in 𝓝 0, sqDist (x + t • d) 0 ≤ sqDist x 0 :=
    ((eventually_all_finset B).mpr fun p hp => local_motion (hx p hp) hd).mono fun _ ht => hm _ ht
  have hn : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by
    simpa [ContinuousAt] using continuous_neg.continuousAt (x := (0 : ℝ))
  have hh := (h.and (hn.eventually h)).filter_mono (nhdsWithin_le_nhds (s := Set.Ioi 0))
  obtain ⟨t, ⟨ht, ht'⟩, ht0⟩ := (hh.and (eventually_mem_nhdsWithin)).exists
  have he : sqDist (x + t • d) 0 + sqDist (x + (-t) • d) 0 =
      2 * sqDist x 0 + 2 * t ^ 2 * sqDist d 0 := by
    simp only [sqDist, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sub_zero,
      mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  have hz : sqDist d 0 = 0 := by
    have htpos : 0 < t := ht0
    by_contra hne
    have hdpos := lt_of_le_of_ne (sqDist_nonneg d 0) (Ne.symm hne)
    have hpos : 0 < 2 * t ^ 2 * sqDist d 0 := by positivity
    linarith
  ext i
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp
    ((sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hz i (mem_univ _)))

/-- Evaluation of an affine functional at the incident sites. -/
private def evalSites (M : UnitMotif) (V : Finset M.Index) :
    (Point 3 × ℝ) →ₗ[ℝ] (↥V → ℝ) where
  toFun w q := (∑ i, M.site q i * w.1 i) + w.2
  map_add' u v := by
    funext q
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, sum_add_distrib]
    ring
  map_smul' t u := by
    funext q
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      mul_add, mul_sum]
    congr 1
    exact sum_congr rfl fun _ _ => by ring

private theorem evalSites_injective (B V : Finset M.Index) (hB : B.Nonempty)
    (hx : ∀ p ∈ B, x ∈ cell M p)
    (hm : ∀ z : Point 3, (∀ p ∈ B, z ∈ cell M p) → sqDist z 0 ≤ sqDist x 0)
    (hV : ∀ p, p ∈ V ↔ x ∈ cell M p) :
    Function.Injective (evalSites M V) := by
  intro u v huv
  have he (q : M.Index) (hq : x ∈ cell M q) :
      (∑ i, M.site q i * u.1 i) + u.2 = (∑ i, M.site q i * v.1 i) + v.2 :=
    congrFun huv ⟨q, (hV q).mpr hq⟩
  have hd : ∀ q, x ∈ cell M q → (∑ i, M.site q i * (u.1 - v.1) i) = v.2 - u.2 := by
    intro q hq
    simp only [Pi.sub_apply, mul_sub, sum_sub_distrib]
    linarith only [he q hq]
  have h₁ := sub_eq_zero.mp (motion_eq_zero B hx hm hd)
  obtain ⟨p, hp⟩ := hB
  have h₂ := he p (hx p hp)
  rw [h₁] at h₂
  exact Prod.ext h₁ (add_left_cancel h₂)

private theorem independent_of_evalSites (V : Finset M.Index)
    (hs : Function.Surjective (evalSites M V)) :
    AffineIndependent ℝ (fun p : ↥V => M.site p) := by
  rw [affineIndependent_iff]
  intro s w hw hz e he
  obtain ⟨u, hu⟩ := hs (fun q => if q = e then 1 else 0)
  have hc (i : Fin 3) : (∑ q ∈ s, w q * M.site q i) = 0 := by
    have h := congrArg (LinearMap.proj i : Point 3 →ₗ[ℝ] ℝ) hz
    rw [map_sum, map_zero] at h
    simpa only [map_smul, LinearMap.proj_apply, smul_eq_mul] using h
  calc
    w e = ∑ q ∈ s, w q * evalSites M V u q := by rw [hu]; simp [he]
    _ = (∑ i, (∑ q ∈ s, w q * M.site q i) * u.1 i) + (∑ q ∈ s, w q) * u.2 := by
      change ∑ q ∈ s, w q * ((∑ i, M.site q i * u.1 i) + u.2) = _
      simp only [mul_add, sum_add_distrib, mul_sum, sum_mul, mul_assoc]
      rw [sum_comm]
    _ = 0 := by simp [hc, hw]

/-- Every nonempty common face of finitely many cells contains a vertex
with exactly four incident sites. Their affine independence follows from
the extremality of the point chosen in the face. -/
theorem exists_four_incident_independent (hs : Simplicial M)
    (B : Finset M.Index) (hB : B.Nonempty) (hf : ∃ x, ∀ p ∈ B, x ∈ cell M p) :
    ∃ x, ∃ V : Finset M.Index, B ⊆ V ∧ V.card = 4 ∧
      (∀ p, p ∈ V ↔ x ∈ cell M p) ∧ AffineIndependent ℝ (fun p : ↥V => M.site p) := by
  classical
  obtain ⟨p, hp⟩ := hB
  let F := ⋂ q ∈ B, cell M q
  have hc : IsCompact F := (cell_compact M p).of_isClosed_subset
    (isClosed_iInter fun q => isClosed_iInter fun _ => cell_closed M q)
    (fun _ hz => Set.mem_iInter₂.mp hz p hp)
  have hn : F.Nonempty := by
    obtain ⟨z, hz⟩ := hf
    exact ⟨z, Set.mem_iInter₂.mpr hz⟩
  have hcont : Continuous (fun z : Point 3 => sqDist z 0) :=
    continuous_finsetSum _ fun i _ => ((continuous_apply i).sub continuous_const).pow 2
  obtain ⟨x, hxf, hmax⟩ := hc.exists_isMaxOn hn hcont.continuousOn
  have hx : ∀ q ∈ B, x ∈ cell M q := Set.mem_iInter₂.mp hxf
  let V := (nearSites M p).filter (fun q => x ∈ cell M q)
  have hv (q) : q ∈ V ↔ x ∈ cell M q :=
    ⟨fun h => (mem_filter.mp h).2, fun h =>
      mem_filter.mpr ⟨near_of_box_of_mem_cell (cell_coord_bound (hx p hp)) h, h⟩⟩
  have hinj := evalSites_injective B V ⟨p, hp⟩ hx (fun z hz => hmax (Set.mem_iInter₂.mpr hz)) hv
  have hlo := LinearMap.finrank_le_finrank_of_injective hinj
  have hhi := incident_card_le hs V (fun q hq => (hv q).mp hq)
  simp only [Module.finrank_prod, Point, Module.finrank_pi, Module.finrank_self,
    Fintype.card_fin, Fintype.card_coe] at hlo
  have h4 : V.card = 4 := le_antisymm hhi hlo
  refine ⟨x, V, fun q hq => (hv q).mpr (hx q hq), h4, hv, independent_of_evalSites V ?_⟩
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank _).mp hinj
  simp [Point, Module.finrank_prod, h4]

theorem exists_four_incident (hs : Simplicial M)
    (B : Finset M.Index) (hB : B.Nonempty) (hf : ∃ x, ∀ p ∈ B, x ∈ cell M p) :
    ∃ x, ∃ V : Finset M.Index, B ⊆ V ∧ V.card = 4 ∧ ∀ p, p ∈ V ↔ x ∈ cell M p := by
  obtain ⟨x, V, h₁, h₂, h₃, _⟩ := exists_four_incident_independent hs B hB hf
  exact ⟨x, V, h₁, h₂, h₃⟩

/-- All the sites defining a nonempty common face are affinely independent. -/
theorem incident_affineIndependent (hs : Simplicial M)
    (B : Finset M.Index) (hB : B.Nonempty) (hf : ∃ x, ∀ p ∈ B, x ∈ cell M p) :
    AffineIndependent ℝ (fun p : ↥B => M.site p) := by
  obtain ⟨_, V, hsub, _, _, ha⟩ := exists_four_incident_independent hs B hB hf
  let e : ↥B ↪ ↥V := ⟨fun q => ⟨q.val, hsub q.property⟩,
    fun _ _ he => Subtype.ext (congrArg (Subtype.val : ↥V → M.Index) he)⟩
  exact ha.comp_embedding e

end ConwaySloane.Three
end
end
