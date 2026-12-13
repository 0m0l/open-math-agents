import OMAStatements.S_arxiv_2503_13692

-- Two inclusions via le_antisymm: a projection family r is r i = proj (α i), so it is a minor of f;
-- conversely the identity family flip id recovers f itself (by eta).
theorem OMA.solution : type_of% @OMA.S_arxiv_2503_13692.main := fun M h =>
  le_antisymm (fun n f hf k r hr => by choose α hα using hr; exact funext hα ▸ h n k f hf α)
    fun n f H => H n (flip id) (⟨·, rfl⟩)
