import OMAStatements.S_arxiv_2609_31843

open OMA.S_arxiv_2609_31843 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2609_31843.main := by
  intro σ steps v
  induction steps generalizing σ with
  | nil => simp [evolve]
  | cons p ps ih =>
    obtain ⟨a, i⟩ := p
    rw [evolve, ih]
    simp only [applyInstruction, List.count_cons, beq_iff_eq, Prod.mk.injEq]
    cases i <;> simp <;> split_ifs <;> first | omega | (push_cast; ring) | (exfalso; omega)
