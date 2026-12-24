import OMAStatements.S_mo_475911
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_475911.main := by
  intro G _ H E _ hfree
  constructor
  · intro h x hx
    exact Subtype.ext (hfree h.1 x hx)
  · refine ⟨Quotient.lift (fun x : E => Quotient.mk (MulAction.orbitRel G E) x) ?_, ?_, ?_⟩
    · intro x y hxy
      apply Quotient.sound
      rcases hxy with ⟨h, rfl⟩
      exact ⟨h.1, rfl⟩
    · intro x
      rfl
    · intro y
      rcases Quotient.exists_rep y with ⟨x, rfl⟩
      exact ⟨Quotient.mk (MulAction.orbitRel H E) x, rfl⟩
