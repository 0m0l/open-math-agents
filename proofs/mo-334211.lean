import OMAStatements.S_mo_334211
import Mathlib
-- Credit: @pankajarm

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_334211.main) := by
  intro h
  have hp := h unitInterval ∅ {0} isClosed_empty isClosed_singleton (Set.empty_subset _)
  have hc := hp.isClosedMap.isClosed_range
  let g : unitInterval → ↥((∅ : Set unitInterval)ᶜ) := fun x => ⟨x, by simp⟩
  have hg : Continuous g := by fun_prop
  have h2 := hc.preimage hg
  have h3 : g ⁻¹' Set.range (fun x : ↥(({0} : Set unitInterval)ᶜ) =>
      (⟨x.1, fun hx => x.2 ((Set.empty_subset _) hx)⟩ : ↥((∅ : Set unitInterval)ᶜ))) = {0}ᶜ := by
    ext x
    constructor
    · rintro ⟨y, hy⟩
      have : y.1 = x := congrArg Subtype.val hy
      rw [← this]; exact y.2
    · intro hx
      exact ⟨⟨x, hx⟩, rfl⟩
  rw [h3] at h2
  have hcl : IsClopen ({0} : Set unitInterval) := ⟨isClosed_singleton, isClosed_compl_iff.1 h2⟩
  rcases isClopen_iff.1 hcl with h4 | h4
  · simp at h4
  · have : (1 : unitInterval) ∈ ({0} : Set unitInterval) := h4 ▸ Set.mem_univ _
    simp at this
