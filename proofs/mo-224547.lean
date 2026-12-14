import OMAStatements.S_mo_224547
import Mathlib

-- Problem: mo-224547
-- Upstream: https://mathoverflow.net/questions/224547
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open scoped Manifold ContDiff


namespace OMA.Aux_mo_224547
open OMA.S_mo_224547 Topology

noncomputable def proj : ℂ →+ Torus :=
  ((QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))).comp Complex.reAddGroupHom).prod
    ((QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))).comp Complex.imAddGroupHom)

theorem localProj : IsLocalHomeomorph proj := by
  let q := ((↑) : ℝ → AddCircle (1 : ℝ))
  have h : IsLocalHomeomorph (Prod.map q q) := by
    intro x
    obtain ⟨e, he, eq⟩ := AddCircle.isLocalHomeomorph_coe (1 : ℝ) x.1
    obtain ⟨d, hd, dq⟩ := AddCircle.isLocalHomeomorph_coe (1 : ℝ) x.2
    exact ⟨e.prod d, ⟨he, hd⟩, congrArg₂ Prod.map eq dq⟩
  exact h.comp Complex.equivRealProdCLM.toHomeomorph.isLocalHomeomorph

theorem onto : Function.Surjective proj := by
  have h := (AddCircle.isAddQuotientCoveringMap_coe (1 : ℝ)).toIsQuotientMap.surjective
  rintro ⟨a,b⟩
  obtain ⟨x,rfl⟩ := h a
  obtain ⟨y,rfl⟩ := h b
  exact ⟨⟨x,y⟩, rfl⟩

noncomputable abbrev charts : ChartedSpace ℂ Torus where
  atlas := {e | ⇑e.symm = proj}
  chartAt x := localProj.localInverseAt (onto x).choose
  mem_chart_source x := by
    have h := localProj.apply_self_mem_localInverseAt_source (x := (onto x).choose)
    rw [(onto x).choose_spec] at h
    exact h
  chart_mem_atlas x := localProj.localInverseAt_symm _

theorem liftDiff (e : OpenPartialHomeomorph Torus ℂ) (he : ⇑e.symm = proj)
    (f : ℂ → ℂ) (hf : ContDiff ℂ ω f) (z : ℂ) (hz : proj (f z) ∈ e.source) :
    ContDiffAt ℂ ω (fun w => e (proj (f w))) z := by
  let c := e (proj (f z)) - f z
  have hc : proj c = 0 := by
    have h := e.left_inv hz
    rw [he] at h
    simp [c, h]
  have hm : f z + c ∈ e.target := by
    simpa [c] using e.map_source hz
  apply (hf.add (contDiff_const (c := c))).contDiffAt.congr_of_eventuallyEq
  filter_upwards [((hf.continuous.add continuous_const).continuousAt
    (e.open_target.mem_nhds hm))] with w hw
  change e (proj (f w)) = f w + c
  change f w + c ∈ e.target at hw
  have hh := e.right_inv hw
  rw [he, map_add, hc, add_zero] at hh
  exact hh

theorem analytic : letI := charts
                   IsManifold 𝓘(ℂ) ω Torus ∧ ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω doubling := by
  let _ := charts
  have ha (e : OpenPartialHomeomorph Torus ℂ) (h : e ∈ atlas ℂ Torus) :
      ⇑e.symm = proj := h
  constructor
  · apply isManifold_of_contDiffOn
    intro e d he hd z hz
    have hm : e.symm z ∈ d.source := hz.1.2
    rw [ha e he] at hm
    change ContDiffWithinAt ℂ ω (fun w => d (e.symm w)) _ z
    rw [ha e he]
    exact (liftDiff d (ha d hd) id contDiff_id z hm).contDiffWithinAt
  · intro x
    apply contMDiffAt_iff.mpr
    refine ⟨(continuous_id.nsmul 2).continuousAt, ?_⟩
    let e := chartAt ℂ x
    let d := chartAt ℂ (doubling x)
    have he := ha e (chart_mem_atlas ℂ x)
    have hd := ha d (chart_mem_atlas ℂ (doubling x))
    have hx : proj (e x) = x := by rw [← he]; exact e.left_inv (mem_chart_source ℂ x)
    change ContDiffWithinAt ℂ ω (fun w => d (doubling (e.symm w))) _ (e x)
    rw [he]
    have h (w : ℂ) : doubling (proj w) = proj (w + w) := by
      change 2 • proj w = _
      rw [two_nsmul, map_add]
    simp_rw [h]
    apply (liftDiff d hd (fun w => w + w) (contDiff_id.add contDiff_id) (e x) _).contDiffWithinAt
    rw [← h, hx]
    exact mem_chart_source ℂ _

theorem fin : (doubling.ker : Set Torus).Finite := by
  have h := AddCircle.finite_torsion (1 : ℝ) (n := 2) (by decide)
  exact (h.prod h).subset fun x hx => ⟨congrArg Prod.fst (show doubling x = 0 from hx),
    congrArg Prod.snd (show doubling x = 0 from hx)⟩

theorem cover : IsAddQuotientCoveringMap doubling doubling.ker := by
  have hc : Continuous doubling := continuous_id.nsmul 2
  have h := (AddCircle.isAddQuotientCoveringMap_nsmul_of_ne_zero (1 : ℝ) 2).toIsQuotientMap.surjective
  have hs : Function.Surjective doubling := by
    rintro ⟨x,y⟩
    obtain ⟨a,rfl⟩ := h x
    obtain ⟨b,rfl⟩ := h y
    exact ⟨(a,b),rfl⟩
  exact (hc.isClosedMap.isQuotientMap hc hs).isAddQuotientCoveringMap_of_isDiscrete_ker_addMonoidHom fin.isDiscrete

theorem noSection : ¬ ∃ t : Torus → Torus, Continuous t ∧ Function.RightInverse t doubling := by
  rintro ⟨t, ht, hr⟩
  have eq : t ∘ doubling = id := by
    apply cover.isCoveringMap.eq_of_comp_eq (ht.comp cover.toIsQuotientMap.continuous)
      continuous_id _ (t 0)
    · exact congrArg t (hr 0)
    · exact funext fun x => hr (doubling x)
  let a : AddCircle (1 : ℝ) := ↑((1 : ℝ) / ↑(2 : ℕ))
  have ha : addOrderOf a = 2 := AddCircle.addOrderOf_period_div (by decide)
  have hz : doubling (a,0) = 0 := by
    have h := addOrderOf_nsmul_eq_zero a
    rw [ha] at h
    exact Prod.ext h (smul_zero 2)
  have hh : (a, (0 : AddCircle (1 : ℝ))) = (0 : Torus) :=
    Function.LeftInverse.injective (show Function.LeftInverse t doubling from
      fun x => congrFun eq x) (hz.trans (map_zero doubling).symm)
  have h : a = 0 := congrArg Prod.fst hh
  simp [h] at ha

end OMA.Aux_mo_224547

open OMA.S_mo_224547 OMA.Aux_mo_224547

theorem OMA.solution : type_of% @OMA.S_mo_224547.main := by
  let _ : LieRing ZeroLieSpace := LieRing.ofAssociativeRing
  let _ : LieAlgebra ℂ ZeroLieSpace := LieAlgebra.ofAssociativeAlgebra
  let _ := charts
  refine ⟨charts, analytic.1, inferInstance, analytic.2, cover, fin.to_subtype, ?_, ?_, noSection⟩
  · have hs : Subsingleton (LieIdeal ℂ ZeroLieSpace) := by
      constructor
      intro I J
      ext x
      rw [Subsingleton.elim x 0]
      exact iff_of_true I.zero_mem J.zero_mem
    constructor
    · exact Subsingleton.elim _ _
    · intro I _
      exact disjoint_iff.mpr (Subsingleton.elim _ _)
    · intro I hi
      exact (hi.1 (Subsingleton.elim _ _)).elim
  · obtain ⟨a, ha⟩ := LieAlgebra.exists_isRegular ℂ ZeroLieSpace
    exact ⟨fun _ => a, contMDiff_const, fun _ => ha⟩
