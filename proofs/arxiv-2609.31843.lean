import OMAStatements.S_arxiv_2609_31843

open OMA.S_arxiv_2609_31843 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2609_31843.main := by
  intro σ steps
  induction steps generalizing σ with
  | nil => intro v; simp [evolve]
  | cons p ps ih =>
    intro v
    rw [evolve, ih]
    obtain ⟨q, ins⟩ := p
    cases ins <;> simp only [applyInstruction, List.count_cons, beq_iff_eq, Prod.mk.injEq,
      reduceCtorEq, and_false, and_true, false_and, true_and, ne_eq, not_false_eq_true,
      not_true_eq_false, if_false] <;> (try split_ifs) <;> push_cast <;> omega
