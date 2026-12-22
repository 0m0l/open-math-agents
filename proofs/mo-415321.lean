import OMAStatements.S_mo_415321
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_415321.main := by
  intro G _ _ _ Γ hΓ c a ha
  have h := (Subgroup.isQuotientCoveringMap Γ hΓ).isCoveringMap
  obtain ⟨e, he, hef⟩ := h.isLocalHomeomorph a
  have heq {x : G} (_ : x ∈ e.source) : e x = QuotientGroup.mk x := congrFun hef.symm x
  let d := e.symm.trans c
  refine ⟨d, e.source ∩ c.source, e.open_source.inter c.open_source, ⟨he, ha⟩, Set.inter_subset_right, ?_, ?_, ?_⟩
  · ext y
    constructor
    · intro hy
      exact ⟨e.symm y, ⟨e.map_target hy.1, hy.2⟩, (heq (e.map_target hy.1)).symm.trans (e.right_inv hy.1)⟩
    · rintro ⟨x, ⟨hx, hc⟩, rfl⟩
      rw [← heq hx]
      exact ⟨e.map_source hx, by change e.symm (e x) ∈ c.source; rwa [e.left_inv hx]⟩
  · ext z
    constructor
    · intro hz
      exact ⟨c.symm z, ⟨hz.2, c.map_target hz.1⟩, c.right_inv hz.1⟩
    · rintro ⟨x, ⟨hx, hc⟩, rfl⟩
      exact ⟨c.map_source hc, by change c.symm (c x) ∈ e.source; rwa [c.left_inv hc]⟩
  · intro x hx
    change c (e.symm _) = c x
    rw [← heq hx.1, e.left_inv hx.1]
