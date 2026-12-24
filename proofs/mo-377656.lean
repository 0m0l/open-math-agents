import OMAStatements.S_mo_377656
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_377656.main := by
  intro X U κ hU
  refine ⟨?_, ?_⟩
  · intro A B hA hB
    unfold OMA.S_mo_377656.Positive at *
    rw [Ultrafilter.compl_notMem_iff] at *
    exact Filter.inter_mem hA hB
  · classical
    by_cases h : ∃ a : X, {a} ∈ U
    · exact Or.inl h
    · right
      intro A hA
      by_contra hc
      push_neg at hc
      have h1 : ∀ a : A, ({(a : X)}ᶜ : Set X) ∈ U := fun a =>
        Ultrafilter.compl_mem_iff_notMem.2 (fun ha => h ⟨a, ha⟩)
      have h2 := hU A (fun a => ({(a : X)}ᶜ : Set X)) hc h1
      have h3 := Filter.inter_mem hA h2
      obtain ⟨x, hx, hx'⟩ := Ultrafilter.nonempty_of_mem h3
      exact (Set.mem_iInter.1 hx' ⟨x, hx⟩) rfl
