import OMAStatements.S_mo_294723
import Mathlib

/-! Finite simultaneous witnesses come from the choose principle on a finite
index type, and an epsilon operator satisfying the witness rule produces the
witness function directly: evaluate it at each predicate, using the instance
of nonemptiness coming from the existential hypothesis. -/

theorem OMA.solution : type_of% @OMA.S_mo_294723.main := by
  refine ⟨?_, ?_⟩
  · intro n A P h
    choose f hf using h
    exact ⟨fun i => f i, hf⟩
  · intro ε hε ι A P h
    have hne : ∀ i : ι, Nonempty (A i) := by
      intro i
      obtain ⟨x, hx⟩ := h i
      exact ⟨x⟩
    exact ⟨fun i => ε (A i) (hne i) (P i), fun i => hε (A i) (hne i) (P i) (h i)⟩
