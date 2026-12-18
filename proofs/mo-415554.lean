import OMAStatements.S_mo_415554
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.LocallyConstant.Basic

open OMA.S_mo_415554
open Filter Topology

namespace OMA.P_mo_415554

theorem dim_le {X : Type} [TopologicalSpace X] (A : OpenChartAtlas X)
    (i j : A.ι) (x : X) (hi : x ∈ (A.chart i).source) (hj : x ∈ (A.chart j).source) :
    (A.chart i).dim ≤ (A.chart j).dim := by
  let e : (A.chart i).source → (Fin (A.chart i).dim → ℝ) :=
    fun y => ((A.chart i).toHomeomorph y).val
  have he : IsOpenMap e :=
    (A.isOpen_target i).isOpenMap_subtype_val.comp (A.chart i).toHomeomorph.isOpenMap
  let U : Set (A.chart i).source := {y | y.val ∈ (A.chart j).source}
  have hU : IsOpen U := (A.chart j).isOpen_source.preimage continuous_subtype_val
  obtain ⟨F, hF⟩ := A.diff_transition i j
  obtain ⟨G, hG⟩ := A.diff_transition j i
  have hlocal : id =ᶠ[𝓝 (e ⟨x, hi⟩)] G ∘ F := by
    have hmem : e '' U ∈ 𝓝 (e ⟨x, hi⟩) :=
      (he U hU).mem_nhds ⟨⟨x, hi⟩, hj, rfl⟩
    filter_upwards [hmem] with z hz
    rcases hz with ⟨⟨y, hyi⟩, hyj, rfl⟩
    change y ∈ (A.chart j).source at hyj
    change ((A.chart i).toHomeomorph ⟨y, hyi⟩).val =
      G (F ((A.chart i).toHomeomorph ⟨y, hyi⟩).val)
    rw [(hF x hi hj).2 y hyi hyj, (hG x hj hi).2 y hyj hyi]
  have hpoint : F (e ⟨x, hi⟩) = ((A.chart j).toHomeomorph ⟨x, hj⟩).val :=
    (hF x hi hj).2 x hi hj
  have hf : DifferentiableAt ℝ F (e ⟨x, hi⟩) := (hF x hi hj).1
  have hg : DifferentiableAt ℝ G (F (e ⟨x, hi⟩)) := by
    rw [hpoint]
    exact (hG x hj hi).1
  have hcomp := hg.hasFDerivAt.comp (e ⟨x, hi⟩) hf.hasFDerivAt
  have hder := (hcomp.congr_of_eventuallyEq hlocal).unique (hasFDerivAt_id (e ⟨x, hi⟩))
  have hleft : Function.LeftInverse (fderiv ℝ G (F (e ⟨x, hi⟩)))
      (fderiv ℝ F (e ⟨x, hi⟩)) := by
    intro v
    exact DFunLike.congr_fun hder v
  simpa only [Module.finrank_fin_fun] using
    LinearMap.finrank_le_finrank_of_injective
      (f := (fderiv ℝ F (e ⟨x, hi⟩)).toLinearMap) hleft.injective

end OMA.P_mo_415554

theorem OMA.solution : type_of% @OMA.S_mo_415554.main := by
  constructor
  · intro n S
    let c : MultufoldChart S :=
      ⟨n, Set.univ, isOpen_univ, S, Homeomorph.Set.univ S⟩
    refine ⟨⟨Unit, fun _ => c, fun _ => ⟨(), Set.mem_univ _⟩, ?_⟩⟩
    intro i j
    refine ⟨Set.univ, Set.univ, id, isOpen_univ, isOpen_univ, contDiffOn_id, ?_⟩
    intro x hi hj
    exact ⟨Set.mem_univ _, rfl, Set.mem_univ _⟩
  · intro X inst A
    have heq (i j : A.ι) (x : X) (hi : x ∈ (A.chart i).source)
        (hj : x ∈ (A.chart j).source) : (A.chart i).dim = (A.chart j).dim :=
      Nat.le_antisymm (OMA.P_mo_415554.dim_le A i j x hi hj)
        (OMA.P_mo_415554.dim_le A j i x hj hi)
    refine ⟨heq, ?_⟩
    intro connected i j hi hj
    let index (x : X) : A.ι := (A.covers x).choose
    have hm (x : X) : x ∈ (A.chart (index x)).source := (A.covers x).choose_spec
    let dim (x : X) : ℕ := (A.chart (index x)).dim
    have hd : IsLocallyConstant dim := by
      apply (IsLocallyConstant.iff_exists_open dim).2
      intro x
      refine ⟨(A.chart (index x)).source, (A.chart (index x)).isOpen_source, hm x, ?_⟩
      intro y hy
      exact heq (index y) (index x) y (hm y) hy
    obtain ⟨x, hx⟩ := hi
    obtain ⟨y, hy⟩ := hj
    exact (heq i (index x) x hx (hm x)).trans
      ((hd.apply_eq_of_preconnectedSpace x y).trans (heq (index y) j y (hm y) hy))
