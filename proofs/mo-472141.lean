import OMAStatements.S_mo_472141

open Topology Set TopologicalSpace OMA.S_mo_472141

theorem OMA.solution : type_of% @OMA.S_mo_472141.main := by
  letI : TopologicalSpace (B →ₐ[ℂ] ℂ) := pointwise B
  letI : TopologicalSpace (F →ₐ[ℂ] ℂ) := pointwise F
  intro e hn
  have h : Continuous restrictChar := continuous_induced_rng.mpr (continuous_pi fun f =>
    (continuous_apply (f : B)).comp continuous_induced_dom)
  refine ⟨h, ?_⟩
  by_contra! hsur
  let g := restrictChar ∘ e
  have hc : Continuous g := h.comp e.continuous
  have hd : DenseRange g := ((show Function.Surjective restrictChar from hsur).comp e.surjective).denseRange
  exact hn ((hd.comp denseRange_stoneCechUnit hc).separableSpace (hc.comp continuous_stoneCechUnit))
