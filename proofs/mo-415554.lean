import OMAStatements.S_mo_415554
import Mathlib

-- Problem: mo-415554
-- Upstream: https://mathoverflow.net/questions/415554
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open Topology


namespace OMA.Aux_mo_415554
open OMA.S_mo_415554

theorem dim_le {X : Type} [TopologicalSpace X] (A : OpenChartAtlas X)
    (i j : A.ι) (x : X) (hi : x ∈ (A.chart i).source) (hj : x ∈ (A.chart j).source) :
    (A.chart i).dim ≤ (A.chart j).dim := by
  obtain ⟨F, hF⟩ := A.diff_transition i j
  obtain ⟨G, hG⟩ := A.diff_transition j i
  obtain ⟨df, ef⟩ := hF x hi hj
  obtain ⟨dg, eg⟩ := hG x hj hi
  let e := (A.chart i).toHomeomorph
  let p := (e ⟨x, hi⟩).val
  have inv : G ∘ F =ᶠ[𝓝 p] id := by
    let U : Set (A.chart i).source := Subtype.val ⁻¹' (A.chart j).source
    have hu : IsOpen U := (A.chart j).isOpen_source.preimage continuous_subtype_val
    have ho := (A.isOpen_target i).isOpenMap_subtype_val _ (e.isOpenMap U hu)
    have hp : p ∈ Subtype.val '' (e '' U) :=
      ⟨_, ⟨⟨x, hi⟩, hj, rfl⟩, rfl⟩
    filter_upwards [ho.mem_nhds hp] with z hz
    obtain ⟨_, ⟨⟨y, hy⟩, hyj, rfl⟩, rfl⟩ := hz
    exact (congrArg G (ef y hy hyj)).trans (eg y hyj hy)
  have dg' : DifferentiableAt ℝ G (F p) := by
    unfold p e
    rw [ef x hi hj]
    exact dg
  have he := (dg'.hasFDerivAt.comp p df.hasFDerivAt).unique
    ((hasFDerivAt_id (𝕜 := ℝ) p).congr_of_eventuallyEq inv)
  have hl : Function.LeftInverse (fderiv ℝ G (F p)) (fderiv ℝ F p) :=
    fun v => DFunLike.congr_fun he v
  simpa only [Module.finrank_pi, Fintype.card_fin] using
    LinearMap.finrank_le_finrank_of_injective (f := (fderiv ℝ F p).toLinearMap) hl.injective

end OMA.Aux_mo_415554

theorem OMA.solution : type_of% @OMA.S_mo_415554.main := by
  constructor
  · intro n S
    let c : OMA.S_mo_415554.MultufoldChart S :=
      ⟨n, Set.univ, isOpen_univ, S, Homeomorph.Set.univ S⟩
    refine ⟨⟨Unit, fun _ => c, fun _ => ⟨(), Set.mem_univ _⟩, ?_⟩⟩
    intro i j
    exact ⟨Set.univ, Set.univ, id, isOpen_univ, isOpen_univ, contDiff_id.contDiffOn,
      fun _ _ _ => ⟨Set.mem_univ _, rfl, Set.mem_univ _⟩⟩
  intro X _ A
  have eqdim (i j : A.ι) (x : X) (hi : x ∈ (A.chart i).source)
      (hj : x ∈ (A.chart j).source) : (A.chart i).dim = (A.chart j).dim :=
    le_antisymm (OMA.Aux_mo_415554.dim_le A i j x hi hj)
      (OMA.Aux_mo_415554.dim_le A j i x hj hi)
  refine ⟨eqdim, ?_⟩
  intro _ i j hi hj
  obtain ⟨x, hx⟩ := hi
  obtain ⟨y, hy⟩ := hj
  choose k hk using A.covers
  let d := fun z => (A.chart (k z)).dim
  have hd : IsLocallyConstant d := by
    apply (IsLocallyConstant.iff_eventually_eq d).mpr
    intro z
    filter_upwards [(A.chart (k z)).isOpen_source.mem_nhds (hk z)] with w hw
    exact eqdim (k w) (k z) w (hk w) hw
  exact (eqdim i (k x) x hx (hk x)).trans
    ((hd.apply_eq_of_preconnectedSpace x y).trans (eqdim (k y) j y (hk y) hy))
