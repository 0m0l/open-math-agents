import OMAStatements.S_arxiv_1905_07554

theorem OMA.solution : type_of% @OMA.S_arxiv_1905_07554.main := by
  intro L _ _ G _ hG h0 n
  induction n with
  | zero =>
    intro xs hl hx y hy
    match xs, hl with
    | [x], _ =>
      simp only [List.foldr_cons, List.foldr_nil]
      exact h0 x (hx x (by simp)) y hy
  | succ n ih =>
    intro xs hl hx y hy
    rcases List.eq_nil_or_concat xs with h | ⟨L', b, rfl⟩
    · subst h; simp at hl
    · rw [List.concat_eq_append, List.foldr_append]
      simp only [List.foldr_cons, List.foldr_nil]
      apply ih
      · simpa [List.concat_eq_append] using hl
      · intro x hx'; exact hx x (by simp [List.concat_eq_append, hx'])
      · have := hG 0 (n+1) (Or.inr (by omega)) b (hx b (by simp [List.concat_eq_append])) y hy
        simpa using this
