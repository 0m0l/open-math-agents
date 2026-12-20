import OMAStatements.S_mo_225408
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_225408.main := by
  intro R A B _ _ _ _ _ _ _ _ _ f
  constructor
  · intro hf S hS ⟨g, hg⟩
    have hr : Set.range f ⊆ (S : Set B) := by
      rintro y ⟨x, rfl⟩
      have he := congrArg (fun k => k x) hg
      exact he ▸ (g x).property
    apply top_unique
    intro x hx
    exact (closure_minimal hr hS) (hf x)
  · intro h
    let S := f.range.topologicalClosure
    have he : S = ⊤ := h S (Subalgebra.isClosed_topologicalClosure _) ⟨
      f.codRestrict S (fun x => Subalgebra.le_topologicalClosure _ ⟨x, rfl⟩), by ext; rfl⟩
    intro x
    have hx : x ∈ S := by rw [he]; trivial
    exact hx
